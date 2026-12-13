use crate::VcError;
use crate::ir::{Op, Operand, Program, Stmt, Type};

/// Parses and validates a lowered program. A stale IR version is named before any
/// schema error it would otherwise cause.
pub fn parse_program(raw: &[u8]) -> Result<Program, VcError> {
    #[derive(serde::Deserialize)]
    struct Header {
        version: u32,
    }
    if let Ok(header) = serde_json::from_slice::<Header>(raw)
        && header.version != crate::ir::VERSION
    {
        return Err(VcError::UnsupportedVersion(header.version));
    }
    let program: Program =
        serde_json::from_slice(raw).map_err(|e| VcError::InvalidIr(format!("parse: {e}")))?;
    validate(&program)?;
    Ok(program)
}

/// Checks semantic invariants at the CheckedProgram file boundary.
pub fn validate(program: &Program) -> Result<(), VcError> {
    if program.version != crate::ir::VERSION {
        return Err(VcError::UnsupportedVersion(program.version));
    }
    for (i, ty) in program.types.iter().enumerate() {
        match ty {
            Type::Interface {
                implementors,
                methods,
                method_count,
                ..
            } => {
                for (j, method) in methods.iter().enumerate() {
                    if method.index >= *method_count {
                        return Err(VcError::InvalidIr(format!(
                            "types[{i}].methods[{j}]: invalid method index {}",
                            method.index
                        )));
                    }
                }
                for (j, id) in implementors.iter().enumerate() {
                    let Some(candidate) = program.types.get(id.0 as usize) else {
                        return Err(VcError::InvalidIr(format!(
                            "types[{i}].implementors[{j}]: invalid type {}",
                            id.0
                        )));
                    };
                    let candidate = match candidate {
                        Type::Named { underlying, .. } => program.types.get(underlying.0 as usize),
                        ty => Some(ty),
                    };
                    if matches!(
                        candidate,
                        None | Some(Type::Named { .. } | Type::Interface { .. })
                    ) {
                        return Err(VcError::InvalidIr(format!(
                            "types[{i}].implementors[{j}]: type {} must be concrete",
                            id.0
                        )));
                    }
                }
            }
            Type::Named { underlying, .. }
                if matches!(
                    program.types.get(underlying.0 as usize),
                    None | Some(Type::Named { .. })
                ) =>
            {
                return Err(VcError::InvalidIr(format!(
                    "types[{i}]: invalid underlying type"
                )));
            }
            _ => {}
        }
    }
    for (i, spec) in program.specs.iter().enumerate() {
        for id in spec.contracts.keys() {
            if program.contract_targets.get(id.0 as usize).is_none() {
                return Err(VcError::InvalidIr(format!(
                    "specs[{i}].contracts[{}]: invalid contract target",
                    id.0
                )));
            }
        }
    }
    for (i, func) in program.funcs.iter().enumerate() {
        if let Some(id) = func.contract
            && program.contract_targets.get(id.0 as usize) != Some(&func.name)
        {
            return Err(VcError::InvalidIr(format!(
                "funcs[{i}]: invalid contract target {}",
                id.0
            )));
        }
        let mut blocks = vec![&func.body];
        while let Some(block) = blocks.pop() {
            for stmt in block {
                match stmt {
                    Stmt::If { then, els, .. } => blocks.extend([then, els]),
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
                        let invalid = |reason: &str| {
                            VcError::InvalidIr(format!(
                                "funcs[{i}] stmt {}: {op:?}: {reason}",
                                origin.stmt.0
                            ))
                        };
                        let [arg] = args.as_slice() else {
                            return Err(invalid("expected one interface operand"));
                        };
                        let source = match arg {
                            Operand::Const { ty, .. } => *ty,
                            Operand::Value { id } => *func
                                .values
                                .get(id.0 as usize)
                                .ok_or_else(|| invalid("invalid operand value"))?,
                        };
                        let Type::Interface {
                            open, implementors, ..
                        } = crate::exec::underlying(program, source)
                            .map_err(|_| invalid("invalid operand type"))?
                        else {
                            return Err(invalid("expected interface operand"));
                        };
                        if !open && !implementors.contains(ty) {
                            return Err(invalid(&format!(
                                "type {} outside implementors of interface {}",
                                ty.0, source.0
                            )));
                        }
                    }
                    Stmt::Call { origin, callee, .. } => {
                        if let Some(id) = callee.contract
                            && (!matches!(
                                callee.kind,
                                crate::ir::CalleeKind::Extern | crate::ir::CalleeKind::Iface
                            ) || program.contract_targets.get(id.0 as usize)
                                != Some(&callee.name))
                        {
                            return Err(VcError::InvalidIr(format!(
                                "funcs[{i}] stmt {}: invalid contract target {}",
                                origin.stmt.0, id.0
                            )));
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    Ok(())
}
