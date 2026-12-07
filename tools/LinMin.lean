open Lean Elab Tactic Meta in
/-- `linarith_min k`: `linarith` with a greedily minimized `only` list, logged as `LINONLY k [...]`
(or `LINONLY k FAIL` when a needed hypothesis has no usable name). -/
elab "linarith_min " k:num : tactic => withMainContext do
  let g ← getMainGoal
  let mut hs : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← isProp (← instantiateMVars d.type) then hs := hs.push d.toExpr
  let run (l : List Expr) : TacticM Bool := do
    let st ← saveState
    try Mathlib.Tactic.Linarith.linarith true l {} g; st.restore; pure true
    catch _ => st.restore; pure false
  unless ← run hs.toList do throwError "linarith_min: fails on the whole context"
  let mut keep := hs.toList
  for h in hs do
    let cand := keep.erase h
    if ← run cand then keep := cand
  let lctx ← getLCtx
  let mut names : Array Name := #[]
  let mut ok := true
  for e in keep do
    let n := (lctx.get! e.fvarId!).userName
    match lctx.findFromUserName? n with
    | some d => if d.fvarId != e.fvarId! || n.hasMacroScopes then ok := false
    | none => ok := false
    names := names.push n
  if ok then logInfo m!"LINONLY {k.getNat} {names.toList}" else logInfo m!"LINONLY {k.getNat} FAIL"
  Mathlib.Tactic.Linarith.linarith true keep {} g
  replaceMainGoal []
