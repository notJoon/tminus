use crate::VcError;
use crate::ir::{CalleeKind, Op, Operand, Program, Stmt, Type, TypeId, VERSION};

/// Parses and validates a lowered program. A stale IR version is named before any
/// schema error it would otherwise cause.
pub fn parse_program(raw: &[u8]) -> Result<Program, VcError> {
    #[derive(serde::Deserialize)]
    struct Header {
        version: u32,
    }
    if let Ok(h) = serde_json::from_slice::<Header>(raw)
        && h.version != VERSION
    {
        return Err(VcError::UnsupportedVersion(h.version));
    }
    let program: Program =
        serde_json::from_slice(raw).map_err(|e| VcError::InvalidIr(format!("parse: {e}")))?;
    validate(&program)?;
    Ok(program)
}

// A retained nonzero field proves a struct has storage, but projection may
// have removed other fields. An empty projection alone proves nothing.
fn known_zero_size(program: &Program, id: TypeId) -> Result<Option<bool>, VcError> {
    let mut pending = vec![id];
    let mut seen = std::collections::HashSet::new();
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

/// Checks semantic invariants at the CheckedProgram file boundary.
pub fn validate(program: &Program) -> Result<(), VcError> {
    if program.version != VERSION {
        return Err(VcError::UnsupportedVersion(program.version));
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
                    let Some(cand) = program.types.get(id.0 as usize) else {
                        return invalid_ir!("types[{i}].implementors[{j}]: invalid type {}", id.0);
                    };
                    let cand = match cand {
                        Type::Named { underlying, .. } => program.types.get(underlying.0 as usize),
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
                    program.types.get(underlying.0 as usize),
                    None | Some(Type::Named { .. })
                ) =>
            {
                return invalid_ir!("types[{i}]: invalid underlying type");
            }
            _ => {}
        }
    }
    for (i, spec) in program.specs.iter().enumerate() {
        for id in spec.contracts.keys() {
            if program.contract_targets.get(id.0 as usize).is_none() {
                return invalid_ir!("specs[{i}].contracts[{}]: invalid contract target", id.0);
            }
        }
    }
    for (i, func) in program.funcs.iter().enumerate() {
        if let Some(id) = func.contract
            && program.contract_targets.get(id.0 as usize) != Some(&func.name)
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
                    Stmt::Eval {
                        origin,
                        op: op @ (Op::TypeIs | Op::TypeAssert),
                        ty,
                        args,
                        ..
                    } => {
                        let err = |msg: &str| {
                            VcError::InvalidIr(format!(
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
                                || program.contract_targets.get(id.0 as usize)
                                    != Some(&callee.name))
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
