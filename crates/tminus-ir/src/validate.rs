use std::collections::HashSet;
use std::ops::Deref;

use crate::IrError;
use crate::ir::{CalleeKind, LabelId, Op, Operand, Program, Stmt, TrapKind, Type, TypeId, VERSION};

/// A [`Program`] that passed [`Program::check`] during parsing or validation.
///
/// Dereferences to [`Program`] for read-only access; call [`CheckedProgram::into_inner`] if you
/// need to mutate the IR and re-validate it.
#[derive(Debug)]
pub struct CheckedProgram(Program);

impl CheckedProgram {
    /// Unwraps the underlying [`Program`] for mutation. Re-validate with [`Program::validate`]
    /// before passing back to VC generation.
    pub fn into_inner(self) -> Program {
        self.0
    }
}

impl Deref for CheckedProgram {
    type Target = Program;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

/// Parses and validates a lowered program JSON payload.
///
/// A stale IR version is reported as [`IrError::UnsupportedVersion`] before any schema mismatch
/// it would otherwise trigger.
pub fn parse_program(raw: &[u8]) -> Result<CheckedProgram, IrError> {
    #[derive(serde::Deserialize)]
    struct Header {
        version: u32,
    }
    if let Ok(h) = serde_json::from_slice::<Header>(raw)
        && h.version != VERSION
    {
        return Err(IrError::UnsupportedVersion(h.version));
    }
    let program: Program =
        serde_json::from_slice(raw).map_err(|e| IrError::InvalidIr(format!("parse: {e}")))?;
    validate(program)
}

// A retained nonzero field proves a struct has storage, but projection may
// have removed other fields. An empty projection alone proves nothing.
fn known_zero_size(program: &Program, id: TypeId) -> Result<Option<bool>, IrError> {
    let mut pending = vec![id];
    let mut seen = HashSet::new();
    let mut size = Some(true);
    while let Some(id) = pending.pop() {
        if !seen.insert(id) {
            size = None;
            continue;
        }
        match program.underlying(id)? {
            Type::Array { len: 0, .. } => {}
            Type::Array { elem, .. } => pending.push(*elem),
            Type::Struct { fields } => {
                size = None;
                pending.extend(fields.iter().map(|f| f.ty));
            }
            Type::External { .. } => size = None,
            _ => return Ok(Some(false)),
        }
    }
    Ok(size)
}

/// Checks semantic invariants at the IR boundary and returns a [`CheckedProgram`].
pub(crate) fn validate(program: Program) -> Result<CheckedProgram, IrError> {
    check(&program)?;
    Ok(CheckedProgram(program))
}

/// Checks semantic invariants on a borrowed [`Program`] without taking ownership.
pub(crate) fn check(program: &Program) -> Result<(), IrError> {
    if program.version != VERSION {
        return Err(IrError::UnsupportedVersion(program.version));
    }
    for (i, g) in program.globals.iter().enumerate() {
        if g.ty.index() >= program.types.len() {
            return invalid_ir!("globals[{i}]: invalid type {}", g.ty.0);
        }
    }
    for (i, ty) in program.types.iter().enumerate() {
        match ty {
            Type::Pointer { elem, zero_size } => {
                if let Some(expected) = known_zero_size(program, *elem)?
                    && *zero_size != expected
                {
                    return invalid_ir!(
                        "types[{i}].zero_size: expected {expected} for pointee type {}",
                        elem.0
                    );
                }
            }
            Type::Interface {
                implementors,
                methods,
                method_count,
                ..
            } => {
                for (j, m) in methods.iter().enumerate() {
                    if m.index >= *method_count {
                        return invalid_ir!(
                            "types[{i}].methods[{j}]: invalid method index {}",
                            m.index
                        );
                    }
                }
                for (j, id) in implementors.iter().enumerate() {
                    let Some(cand) = program.types.get(id.index()) else {
                        return invalid_ir!("types[{i}].implementors[{j}]: invalid type {}", id.0);
                    };
                    let cand = match cand {
                        Type::Named { underlying, .. } => program.types.get(underlying.index()),
                        ty => Some(ty),
                    };
                    if matches!(
                        cand,
                        None | Some(Type::Named { .. } | Type::Interface { .. })
                    ) {
                        return invalid_ir!(
                            "types[{i}].implementors[{j}]: type {} must be concrete",
                            id.0
                        );
                    }
                }
            }
            Type::Named { underlying, .. }
                if matches!(
                    program.types.get(underlying.index()),
                    None | Some(Type::Named { .. })
                ) =>
            {
                return invalid_ir!("types[{i}]: invalid underlying type");
            }
            _ => {}
        }
    }
    for (i, spec) in program.specs.iter().enumerate() {
        if program.func(spec.harness).is_err() {
            return invalid_ir!("specs[{i}].harness: FuncId {} out of range", spec.harness.0);
        }
        for id in spec.contracts.keys() {
            if program.contract_targets.get(id.index()).is_none() {
                return invalid_ir!("specs[{i}].contracts[{}]: invalid contract target", id.0);
            }
        }
    }
    for (i, func) in program.funcs.iter().enumerate() {
        if let Some(id) = func.contract
            && program.contract_targets.get(id.index()) != Some(&func.name)
        {
            return invalid_ir!("funcs[{i}]: invalid contract target {}", id.0);
        }
        let mut blocks = vec![&func.body];
        while let Some(block) = blocks.pop() {
            for stmt in block {
                match stmt {
                    Stmt::If { then, els, .. } => blocks.extend([then, els]),
                    Stmt::Unwind { body, .. } => blocks.push(body),
                    Stmt::Loop {
                        head, body, post, ..
                    } => blocks.extend([head, body, post]),
                    Stmt::Trap {
                        origin,
                        trap: TrapKind::Unsupported,
                        cond,
                        reason,
                    } => {
                        let literal_true = matches!(cond, Operand::Const { ty, bool: true, int: None, string_hex } if string_hex.is_empty() && matches!(program.underlying(*ty)?, Type::Bool));
                        if !literal_true
                            || reason.as_deref().unwrap_or("").is_empty()
                            || !origin.span.is_some_and(|s| {
                                program
                                    .files
                                    .get(s.file.index())
                                    .is_some_and(|f| !f.path.is_empty())
                                    && s.start <= s.end
                                    && s.line > 0
                                    && s.col > 0
                            })
                        {
                            return invalid_ir!(
                                "funcs[{i}] stmt {}: unsupported trap requires literal true, a reason and a source position",
                                origin.stmt.0
                            );
                        }
                    }
                    Stmt::Trap {
                        reason: Some(_), ..
                    } => return invalid_ir!("only unsupported traps may have a reason"),
                    Stmt::Eval {
                        origin,
                        op: op @ (Op::TypeIs | Op::TypeAssert),
                        ty,
                        args,
                        ..
                    } => {
                        let err = |msg: &str| {
                            IrError::InvalidIr(format!(
                                "funcs[{i}] stmt {}: {op:?}: {msg}",
                                origin.stmt.0
                            ))
                        };
                        let [arg] = args.as_slice() else {
                            return Err(err("expected one interface operand"));
                        };
                        let src = match arg {
                            Operand::Const { ty, .. } => *ty,
                            Operand::Value { id } => func
                                .value_ty(*id)
                                .map_err(|_| err("invalid operand value"))?,
                        };
                        let Type::Interface {
                            open, implementors, ..
                        } = program
                            .underlying(src)
                            .map_err(|_| err("invalid operand type"))?
                        else {
                            return Err(err("expected interface operand"));
                        };
                        if !open && !implementors.contains(ty) {
                            return Err(err(&format!(
                                "type {} outside implementors of interface {}",
                                ty.0, src.0
                            )));
                        }
                    }
                    Stmt::Call { origin, callee, .. } => {
                        if let Some(id) = callee.contract
                            && (!matches!(callee.kind, CalleeKind::Extern | CalleeKind::Iface)
                                || program.contract_targets.get(id.index()) != Some(&callee.name))
                        {
                            return invalid_ir!(
                                "funcs[{i}] stmt {}: invalid contract target {}",
                                origin.stmt.0,
                                id.0
                            );
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    Ok(())
}

/// Pure control-flow exit summary of an IR block.
#[derive(Clone, Default)]
struct BlockExit {
    live: bool,
    broke: bool,
    jumps: HashSet<LabelId>,
}

fn union_jumps<const N: usize>(sets: [HashSet<LabelId>; N]) -> HashSet<LabelId> {
    sets.into_iter().flatten().collect()
}

/// Conservative static check for whether control can reach the end of `body`
/// without a return or terminal trap. Keep in sync with `ircheck`.
pub fn falls_through(body: &[Stmt]) -> bool {
    let exit = eval_block_exit(body, HashSet::new());
    exit.live || !exit.jumps.is_empty()
}

fn eval_block_exit(block: &[Stmt], pending: HashSet<LabelId>) -> BlockExit {
    let init = BlockExit {
        live: true,
        broke: false,
        jumps: pending,
    };
    block.iter().fold(init, |mut flow, stmt| match stmt {
        Stmt::Label { target, .. } => {
            let resumed = flow.jumps.remove(target);
            BlockExit {
                live: flow.live || resumed,
                ..flow
            }
        }
        _ if !flow.live => flow,
        Stmt::Jump { target, .. } => {
            flow.jumps.insert(*target);
            BlockExit {
                live: false,
                ..flow
            }
        }
        Stmt::Return { .. }
        | Stmt::Continue { .. }
        | Stmt::Trap {
            trap: TrapKind::Unsupported,
            ..
        }
        | Stmt::Trap {
            trap: TrapKind::Panic,
            cond: Operand::Const { bool: true, .. },
            ..
        } => BlockExit {
            live: false,
            ..flow
        },
        Stmt::Break { .. } => BlockExit {
            live: false,
            broke: true,
            ..flow
        },
        Stmt::Unwind { body, .. } => {
            let inner = eval_block_exit(body, flow.jumps);
            BlockExit {
                live: inner.live,
                broke: flow.broke || inner.broke,
                jumps: inner.jumps,
            }
        }
        Stmt::If { then, els, .. } => {
            let yes = eval_block_exit(then, HashSet::new());
            let no = eval_block_exit(els, HashSet::new());
            BlockExit {
                live: yes.live || no.live,
                broke: flow.broke || yes.broke || no.broke,
                jumps: union_jumps([flow.jumps, yes.jumps, no.jumps]),
            }
        }
        Stmt::Loop {
            head,
            cond,
            body,
            post,
            ..
        } => {
            let h = eval_block_exit(head, HashSet::new());
            let b = eval_block_exit(body, h.jumps);
            let p = eval_block_exit(post, b.jumps);
            let exits = h.broke || b.broke || p.broke;
            let infinite = matches!(cond, Operand::Const { bool: true, .. });
            BlockExit {
                live: exits || !infinite,
                broke: flow.broke,
                jumps: union_jumps([flow.jumps, p.jumps]),
            }
        }
        _ => flow,
    })
}
