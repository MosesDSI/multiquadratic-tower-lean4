import Lean
import MultiquadraticTower.Core
import MultiquadraticTower.QRat
import MultiquadraticTower.OrderedSetoidField
import MultiquadraticTower.QExt
import MultiquadraticTower.MultiQuad
import MultiquadraticTower.TowerObstruction

/-!
  AuditClosure.lean — Full transitive dependency closure audit across all 6 target modules:
  1. Walks the complete transitive dependency graph (types + values) starting from every
     constant defined in the 6 MultiquadraticTower modules, descending into Lean core Init.
  2. Lists every external module actually referenced in the transitive closure (verifying
     strict Init-only imports: zero Mathlib, zero Std, zero Lean meta leaks).
  3. Checks every constant in the full transitive closure (both target + Init) for any
     prohibited NatOps (Nat.sub, Nat.div, Nat.mod, Nat.pred, HSub, HDiv, HMod, Sub, Div, Mod)
     and for any axiom declarations.
  Run: `lake env lean AuditClosure.lean`
-/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let targetMods : Array Name := #[
    `MultiquadraticTower.Core,
    `MultiquadraticTower.QRat,
    `MultiquadraticTower.OrderedSetoidField,
    `MultiquadraticTower.QExt,
    `MultiquadraticTower.MultiQuad,
    `MultiquadraticTower.TowerObstruction
  ]
  let isTargetMod (m : Name) : Bool := targetMods.contains m
  let prohibitedNatOps : Array Name := #[
    `Nat.sub, `Nat.div, `Nat.mod, `Nat.pred,
    `HSub, `HSub.hSub, `Sub, `Sub.sub,
    `HDiv, `HDiv.hDiv, `Div, `Div.div,
    `HMod, `HMod.hMod, `Mod, `Mod.mod
  ]
  -- Seed BFS with every constant defined in the 6 target modules
  let mut visited : NameSet := {}
  let mut queue : Array Name := #[]
  let mut targetCount := 0
  for (name, _) in env.constants.toList do
    match env.getModuleIdxFor? name with
    | some idx =>
      if isTargetMod env.header.moduleNames[idx.toNat]! then
        targetCount := targetCount + 1
        if !visited.contains name then
          visited := visited.insert name
          queue := queue.push name
    | none => pure ()
  -- Full transitive BFS over types and values (including into Init)
  let mut head := 0
  let mut extMods : NameSet := {}
  let mut extConsts : Array Name := #[]
  let mut axiomHits : Array Name := #[]
  let mut natOpHits : Array (Name × Name) := #[]
  while head < queue.size do
    let cur := queue[head]!
    head := head + 1
    match env.getModuleIdxFor? cur with
    | some idx =>
      let modName := env.header.moduleNames[idx.toNat]!
      if !isTargetMod modName then
        extMods := extMods.insert modName
        extConsts := extConsts.push cur
    | none => pure ()
    if prohibitedNatOps.contains cur then
      natOpHits := natOpHits.push (cur, cur)
    match env.find? cur with
    | none => pure ()
    | some cinfo =>
      if let .axiomInfo _ := cinfo then
        axiomHits := axiomHits.push cur
      let mut refs : Array Name := cinfo.type.getUsedConstants
      let valOpt : Option Expr := match cinfo with
        | .defnInfo v => some v.value
        | .thmInfo v => some v.value
        | .opaqueInfo v => some v.value
        | _ => none
      if let some val := valOpt then
        refs := refs ++ val.getUsedConstants
      for r in refs do
        if prohibitedNatOps.contains r then
          natOpHits := natOpHits.push (cur, r)
        if !visited.contains r then
          visited := visited.insert r
          queue := queue.push r
  let sortedExtMods := extMods.toList.toArray.qsort (fun a b => a.toString < b.toString)
  let sortedExtConsts := extConsts.qsort (fun a b => a.toString < b.toString)
  IO.println s!"TARGET_CONSTANTS: {targetCount}"
  IO.println s!"TRANSITIVE_CLOSURE_TOTAL: {visited.size}"
  IO.println s!"EXTERNAL_CONSTANTS_COUNT: {sortedExtConsts.size}"
  IO.println s!"EXTERNAL_MODULES_COUNT: {sortedExtMods.size}"
  for m in sortedExtMods do
    IO.println s!"  EXT_MOD: {m}"
  IO.println s!"TRANSITIVE_AXIOM_HITS: {axiomHits.size}"
  for a in axiomHits do
    IO.println s!"  AXIOM_HIT: {a}"
  IO.println s!"TRANSITIVE_NATOP_HITS: {natOpHits.size}"
  for (src, op) in natOpHits do
    IO.println s!"  NATOP_HIT: {src} -> {op}"
  IO.println "EXTERNAL_CONSTANTS_LIST:"
  for c in sortedExtConsts do
    IO.println s!"  EXT_CONST: {c}"
