import Lean

/-! Build-time inspection only: this command does not prove mathematics. -/

open Lean Elab Command

/-- Reject missing declarations, non-theorems, and every transitive axiom
outside the explicit standard allowlist. Print the actual elaborated type. -/
elab "#audit_theorem " id:ident : command => do
  let names ← liftCoreM <| realizeGlobalConstWithInfos id
  for name in names do
    let info ← getConstInfo name
    match info with
    | .thmInfo _ => pure ()
    | _ => throwError "{name} is not a theorem"
    let axioms ← collectAxioms name
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Forbidden transitive axiom {ax} in {name}"
    logInfo m!"CHECKED THEOREM {name}\nTYPE {info.type}\nAXIOMS {axioms}"
