param([string]$LeanBin)

# Build from a fresh copy of only the source and configuration. Keep the temporary
# Lake tree available for inspection and the new transcript in the repository build directory.
$previousPath = $env:PATH
$previousLeanPath = $env:LEAN_PATH
$staging = Join-Path ([IO.Path]::GetTempPath()) ('math-study-lean-' + [guid]::NewGuid().ToString('N'))
$replayRoot = Join-Path (Split-Path -Parent $PSScriptRoot) '.build'
[void][IO.Directory]::CreateDirectory($replayRoot)
$log = Join-Path $replayRoot 'clean-build.log'
$utf8 = [Text.UTF8Encoding]::new($false)
$inputs = @(Get-ChildItem -LiteralPath $PSScriptRoot -File -Filter '*.lean' | Sort-Object Name)
$inputs += @('lakefile.toml', 'lake-manifest.json', 'lean-toolchain') | ForEach-Object {
    Get-Item -LiteralPath (Join-Path $PSScriptRoot $_)
}
[void][IO.Directory]::CreateDirectory($staging)
foreach ($inputFile in $inputs) {
    Copy-Item -LiteralPath $inputFile.FullName -Destination $staging -ErrorAction Stop
}

Push-Location -LiteralPath $staging
try {
    if ($LeanBin) { $env:PATH = $LeanBin + [IO.Path]::PathSeparator + $env:PATH }
    $env:LEAN_PATH = $null
    $lean = (Get-Command lean -CommandType Application -ErrorAction Stop).Source
    $lake = (Get-Command lake -CommandType Application -ErrorAction Stop).Source
    $leanVersion = (& $lean --version | Out-String).Trim()
    $lakeVersion = (& $lake --version | Out-String).Trim()
    $lines = [Collections.Generic.List[string]]::new()
    $lines.Add($leanVersion)
    $lines.Add($lakeVersion)
    $lines.Add("Fresh source-only build directory: $staging")
    foreach ($inputFile in $inputs) {
        $hash = (Get-FileHash -Algorithm SHA256 -LiteralPath (Join-Path $staging $inputFile.Name)).Hash.ToLowerInvariant()
        $lines.Add("$hash  $($inputFile.Name)")
    }
    $versionTag = (Get-Content -Raw -LiteralPath 'lean-toolchain').Trim().Split(':')[-1].TrimStart('v')
    if (-not $leanVersion.Contains("version $versionTag,")) { throw "Expected Lean $versionTag, got $leanVersion" }
    $started = [DateTimeOffset]::Now
    $lines.Add("Started: $($started.ToString('o'))")
    $lines.Add('Command: lake -v build')
    $messages = @(& $lake -v build 2>&1 | ForEach-Object { $_.ToString() })
    $code = $LASTEXITCODE
    foreach ($message in $messages) { $lines.Add($message) }
    $lines.Add('Elapsed seconds: ' + [math]::Round(([DateTimeOffset]::Now - $started).TotalSeconds, 3))
    $lines.Add("Exit code: $code")
    [IO.File]::WriteAllLines($log, $lines, $utf8)
    if ($code -ne 0) {
        $messages | Select-Object -Last 20
        throw "Lake returned exit code $code. See $log."
    }
    Write-Output "Fresh build passed. Transcript: $log"
} finally {
    $env:PATH = $previousPath
    $env:LEAN_PATH = $previousLeanPath
    Pop-Location
}
