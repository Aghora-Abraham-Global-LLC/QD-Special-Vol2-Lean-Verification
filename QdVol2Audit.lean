import Lean

open Lean

def isQdVol2Decl (n : Name) : Bool :=
  match n.components with
  | `QdVol2Core :: _ =>
    let s := n.toString
    !(n.isInternalDetail) &&
    !(s.endsWith ".mk.inj") &&
    !(s.endsWith ".mk.injEq") &&
    !(s.endsWith ".mk.sizeOf_spec")
  | _ => false

def main (args : List String) : IO UInt32 := do
  let outPath := args.headD "generated/proof-manifest.json"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `QdVol2Core }] {} (trustLevel := 1024)
  let ctx : Core.Context := { fileName := "<qd-vol2-audit>", fileMap := default }
  let st : Core.State := { env := env }

  let mut entries : Array (String × Json) := #[]
  let mut sorryCount : Nat := 0
  let mut kernelOnlyCount : Nat := 0
  let mut satCertCount : Nat := 0
  let mut thmCount : Nat := 0

  for (name, cinfo) in env.constants.toList do
    if isQdVol2Decl name then
      if let ConstantInfo.thmInfo _ := cinfo then
        thmCount := thmCount + 1
        let (axioms, _) ← Core.CoreM.toIO (Lean.collectAxioms name) ctx st
        let axiomStrs : Array String := axioms.map (·.toString)
        let hasSorry : Bool := axiomStrs.contains "sorryAx"
        let usesSatCert : Bool :=
          axiomStrs.contains "Lean.ofReduceBool" || axiomStrs.contains "Lean.trustCompiler"
        if hasSorry then sorryCount := sorryCount + 1
        else if usesSatCert then satCertCount := satCertCount + 1
        else kernelOnlyCount := kernelOnlyCount + 1
        let tier :=
          if hasSorry then "SORRY_FAIL"
          else if usesSatCert then "SAT_LRAT_CERT"
          else "KERNEL_ONLY"
        entries := entries.push (name.toString, Json.mkObj [
          ("name", Json.str name.toString),
          ("tier", Json.str tier),
          ("axioms", Json.arr (axiomStrs.map Json.str)),
          ("sorryFree", Json.bool (!hasSorry))
        ])

  let sortedRecords := (entries.qsort (fun a b => a.1 < b.1)).map (·.2)
  let manifest := Json.mkObj [
    ("directorate", Json.str "Purist Lean Proof Foundry"),
    ("documentCode", Json.str "QD-SPECIAL-VOL-II-ALL-GENUS-QES-DOUBLE-DOUBLE-2026"),
    ("preprintDoi", Json.str "10.5281/zenodo.24681509"),
    ("companionSoftwareDoi", Json.str "10.5281/zenodo.24768834"),
    ("leanVersion", Json.str Lean.versionString),
    ("module", Json.str "QdVol2Core"),
    ("theoremCount", Json.num thmCount),
    ("kernelOnlyCount", Json.num kernelOnlyCount),
    ("satCertCount", Json.num satCertCount),
    ("sorryCount", Json.num sorryCount),
    ("status", Json.str (if sorryCount == 0 && satCertCount == 0 && thmCount > 0 then "GREEN" else "FAILED")),
    ("theorems", Json.arr sortedRecords)
  ]

  IO.FS.createDirAll "generated"
  IO.FS.writeFile outPath (manifest.pretty ++ "\n")
  IO.println s!"[QdVol2Audit] Theorems: {thmCount} | KernelOnly: {kernelOnlyCount} | SatCert: {satCertCount} | Sorry: {sorryCount} | Wrote: {outPath}"
  return if sorryCount == 0 && satCertCount == 0 && thmCount > 0 then 0 else 1
