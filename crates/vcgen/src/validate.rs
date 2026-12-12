use crate::VcError;
use crate::ir::{Program, Stmt, Type};

/// Checks semantic invariants at the CheckedProgram file boundary.
pub fn validate(program: &Program) -> Result<(), VcError> {
    if program.version != crate::ir::VERSION {
        return Err(VcError::UnsupportedVersion(program.version));
    }
    for (i, ty) in program.types.iter().enumerate() {
        match ty {
            Type::Interface { implementors, .. } => {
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
