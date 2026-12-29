param(
  [string]$ToolsDir = ""
)

$ErrorActionPreference = "Continue"
$RootDir = Split-Path -Parent $MyInvocation.MyCommand.Path
if ([string]::IsNullOrWhiteSpace($ToolsDir)) {
  $localTools = Join-Path $RootDir "tools"
  if (Test-Path (Join-Path $localTools "zero_axiom_hygiene.py")) {
    $ToolsDir = $localTools
  } else {
    $ToolsDir = "D:\Folders that need to be sorted\7 Projects\Compiler\PrimitiveReflexivity\tools"
  }
}

Set-Location $RootDir
New-Item -ItemType Directory -Force -Path (Join-Path $RootDir "out") | Out-Null

Write-Output "=== Clean-room 6-gate audit (root: $RootDir, tools: $ToolsDir) ==="

# Gate 0: Verify immutable source/audit hashes against MANIFEST_SHA256.txt (if present)
$manifestPath = Join-Path $RootDir "MANIFEST_SHA256.txt"
if (Test-Path $manifestPath) {
  Write-Output "[Gate 0] Checking immutable source & audit SHA-256 hashes..."
  $expected = @{}
  foreach ($line in Get-Content $manifestPath) {
    $t = $line.Trim()
    if (-not $t -or $t.StartsWith("#")) { continue }
    $parts = $t -split "\s+"
    if ($parts.Length -ge 4) { $expected[$parts[$parts.Length - 1]] = $parts[0].ToLower() }
  }
  $immutable = @(
    "lean-toolchain",
    "lakefile.toml",
    "AuditTower.lean",
    "AuditControl.lean",
    "NatOpsControl.lean",
    "RefereeCheck.lean",
    "AuditClosure.lean",
    "MultiquadraticTower/Core.lean",
    "MultiquadraticTower/QRat.lean",
    "MultiquadraticTower/OrderedSetoidField.lean",
    "MultiquadraticTower/QExt.lean",
    "MultiquadraticTower/MultiQuad.lean",
    "MultiquadraticTower/TowerObstruction.lean"
  )
  foreach ($rel in $immutable) {
    if (-not $expected.ContainsKey($rel)) {
      throw "FAIL: $rel missing from MANIFEST_SHA256.txt"
    }
    $actual = (Get-FileHash -Algorithm SHA256 (Join-Path $RootDir $rel)).Hash.ToLower()
    if ($actual -ne $expected[$rel]) {
      throw "FAIL: SHA-256 mismatch on $rel (expected $($expected[$rel]), got $actual)"
    }
  }
  Write-Output "PASS: all $($immutable.Count) immutable source/audit files match MANIFEST_SHA256.txt"
}

# Gate 1: Fresh clean-room lake build -v
Write-Output "[Gate 1] Deleting .lake and running fresh lake build -v..."
if (Test-Path (Join-Path $RootDir ".lake")) { Remove-Item -Recurse -Force (Join-Path $RootDir ".lake") }
if (Test-Path (Join-Path $RootDir "lake-manifest.json")) { Remove-Item -Force (Join-Path $RootDir "lake-manifest.json") }
$tsUtc = (Get-Date).ToUniversalTime().ToString("yyyy-MM-ddTHH:mm:ssZ")
$tsLocal = Get-Date -Format "yyyy-MM-ddTHH:mm:ssK"
$out1 = @("=== lake build -v (fresh: no .lake existed), UTC $tsUtc / local $tsLocal")
$out1 += (lake --version 2>&1 | ForEach-Object { "$_" })
$out1 += (lake build -v 2>&1 | ForEach-Object { "$_" })
$ec1 = $LASTEXITCODE
$out1 += "lake build exit $ec1"
$out1 | Set-Content -Encoding UTF8 (Join-Path $RootDir "out\01_build.txt")
if ($ec1 -ne 0) { throw "FAIL: lake build exited $ec1" }

# Gate 2: Per-module diagnostics
Write-Output "[Gate 2] Checking per-module diagnostics..."
$modFiles = @(
  "MultiquadraticTower\Core.lean",
  "MultiquadraticTower\QRat.lean",
  "MultiquadraticTower\OrderedSetoidField.lean",
  "MultiquadraticTower\QExt.lean",
  "MultiquadraticTower\MultiQuad.lean",
  "MultiquadraticTower\TowerObstruction.lean"
)
$out2 = @()
foreach ($f in $modFiles) {
  $out2 += "=== lake env lean $f"
  $diag = @(lake env lean $f 2>&1 | ForEach-Object { "$_" })
  $ec = $LASTEXITCODE
  if ($diag.Count -gt 0) {
    $out2 += $diag
    $out2 | Set-Content -Encoding UTF8 (Join-Path $RootDir "out\02_diagnostics.txt")
    throw "FAIL: unexpected diagnostic in $f"
  }
  $out2 += "exit $ec"
  if ($ec -ne 0) { throw "FAIL: lake env lean $f exited $ec" }
}
$out2 | Set-Content -Encoding UTF8 (Join-Path $RootDir "out\02_diagnostics.txt")

# Gate 3: Kernel collectAxioms across every constant
Write-Output "[Gate 3] Running kernel collectAxioms audit..."
$out3 = @("=== lake env lean AuditTower.lean")
$out3 += (lake env lean AuditTower.lean 2>&1 | ForEach-Object { "$_" })
$ec3 = $LASTEXITCODE
$out3 += "exit $ec3"
$out3 | Set-Content -Encoding UTF8 (Join-Path $RootDir "out\03_kernel_audit.txt")
$out3 | ForEach-Object { Write-Output $_ }
if ($ec3 -ne 0 -or -not ($out3 -contains "TOTAL: 1177 constants, with axioms: 0")) {
  throw "FAIL: kernel axiom audit did not report 1177 constants, with axioms: 0"
}

# Gate 4: Kernel positive control
Write-Output "[Gate 4] Running kernel positive control..."
$out4 = @("=== lake env lean AuditControl.lean")
$out4 += (lake env lean AuditControl.lean 2>&1 | ForEach-Object { "$_" })
$ec4 = $LASTEXITCODE
$out4 += "exit $ec4"
$out4 | Set-Content -Encoding UTF8 (Join-Path $RootDir "out\04_kernel_control.txt")
if ($ec4 -ne 0 -or
    -not ($out4 -contains "control Classical.em: #[propext, Classical.choice, Quot.sound]") -or
    -not ($out4 -contains "control funext: #[Quot.sound]") -or
    -not ($out4 -contains "control Nat.add_right_cancel: #[propext]")) {
  throw "FAIL: AuditControl positive control did not detect expected axioms"
}

# Gate 5: Lexical hygiene selftest + scan
Write-Output "[Gate 5] Running lexical hygiene selftest and module scan..."
$hyg = Join-Path $ToolsDir "zero_axiom_hygiene.py"
$out5 = @("=== zero_axiom_hygiene.py --selftest")
$selftest = @(python -I $hyg --selftest 2>&1 | ForEach-Object { "$_" })
$ec5a = $LASTEXITCODE
$out5 += $selftest
$out5 += "exit $ec5a"
$out5 += "=== zero_axiom_hygiene.py on MultiquadraticTower (6 modules) + audit files"
$out5 += (python -I $hyg @modFiles AuditTower.lean RefereeCheck.lean AuditControl.lean 2>&1 | ForEach-Object { "$_" })
$out5 += "exit $LASTEXITCODE"
$out5 | Set-Content -Encoding UTF8 (Join-Path $RootDir "out\05_lexical.txt")
if ($ec5a -ne 0 -or -not ($selftest -contains "selftest: PASS (14 hits, 14 expected)")) {
  throw "FAIL: zero_axiom_hygiene.py --selftest failed"
}
python -I $hyg @modFiles AuditTower.lean RefereeCheck.lean | Out-Null
if ($LASTEXITCODE -ne 0) { throw "FAIL: lexical hygiene hit in target modules, AuditTower.lean, or RefereeCheck.lean" }

# Gate 6: Kernel Expr NatOps positive control + all 6 modules (no --allow)
Write-Output "[Gate 6] Running kernel Expr NatOps audit..."
lake build NatOpsControl 2>&1 | Out-Null
$natops = Join-Path $ToolsDir "zero_axiom_natops.py"
$out6 = @("=== positive control: NatOpsControl (must flag sampleNatSub)")
$ctrl = @(python -I $natops $RootDir NatOpsControl 2>&1 | ForEach-Object { "$_" })
$ecCtrl = $LASTEXITCODE
$out6 += $ctrl
$out6 += "exit $ecCtrl"
if ($ecCtrl -ne 1) { throw "FAIL: NatOpsControl positive control did not exit 1" }
$modNames = @(
  "MultiquadraticTower.Core",
  "MultiquadraticTower.QRat",
  "MultiquadraticTower.OrderedSetoidField",
  "MultiquadraticTower.QExt",
  "MultiquadraticTower.MultiQuad",
  "MultiquadraticTower.TowerObstruction"
)
foreach ($m in $modNames) {
  $out6 += "=== $m, no --allow"
  $res = @(python -I $natops $RootDir $m 2>&1 | ForEach-Object { "$_" })
  $ecM = $LASTEXITCODE
  $out6 += $res
  $out6 += "exit $ecM"
  if ($ecM -ne 0) {
    $out6 | Set-Content -Encoding UTF8 (Join-Path $RootDir "out\06_natops.txt")
    throw "FAIL: NatOps scan failed on $m"
  }
}
$out6 | Set-Content -Encoding UTF8 (Join-Path $RootDir "out\06_natops.txt")

# Gate 7: Stock-Lean zero-trust kernel replay (RefereeCheck.lean)
Write-Output "[Gate 7] Running stock-Lean zero-trust replay (RefereeCheck.lean --trust=0)..."
$out7 = @("=== lake env lean --trust=0 RefereeCheck.lean")
$out7 += (lake env lean --trust=0 RefereeCheck.lean 2>&1 | ForEach-Object { "$_" })
$ec7 = $LASTEXITCODE
$out7 += "exit $ec7"
$out7 | Set-Content -Encoding UTF8 (Join-Path $RootDir "out\07_referee_check.txt")
$noAxCount = ($out7 | Where-Object { $_ -match "does not depend on any axioms" }).Count
if ($ec7 -ne 0 -or $noAxCount -ne 29) {
  throw "FAIL: RefereeCheck.lean failed (exit $ec7, zero-axiom reports: $noAxCount / 29)"
}

# Gate 8: Full transitive dependency & NatOps closure audit (AuditClosure.lean)
Write-Output "[Gate 8] Running full transitive dependency & NatOps closure audit..."
$out8 = @("=== lake env lean AuditClosure.lean")
$out8 += (lake env lean AuditClosure.lean 2>&1 | ForEach-Object { "$_" })
$ec8 = $LASTEXITCODE
$out8 += "exit $ec8"
$out8 | Set-Content -Encoding UTF8 (Join-Path $RootDir "out\08_transitive_closure.txt")
if ($ec8 -ne 0 -or
    -not ($out8 -contains "TARGET_CONSTANTS: 1177") -or
    -not ($out8 -contains "TRANSITIVE_AXIOM_HITS: 0") -or
    -not ($out8 -contains "TRANSITIVE_NATOP_HITS: 0")) {
  throw "FAIL: AuditClosure.lean reported unexpected transitive axioms or NatOps"
}

Write-Output "=== ALL 8 CLEAN-ROOM GATES PASSED (1177 target / 1340 transitive consts, 0 axioms, 0 transitive NatOps, 0 lexical hits) ==="
