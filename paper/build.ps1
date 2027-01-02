param(
    [ValidateSet("chrome", "tectonic")]
    [string]$Engine = "chrome",
    [string]$Tectonic = "tectonic"
)

$ErrorActionPreference = "Stop"
$root = Split-Path -Parent $MyInvocation.MyCommand.Path

if ($Engine -eq "tectonic") {
    & $Tectonic --keep-logs --reruns 3 -o $root (Join-Path $root "main.tex")
    if ($LASTEXITCODE -ne 0) {
        throw "Tectonic compilation failed with exit code $LASTEXITCODE"
    }
    Write-Host "Built main.pdf via Tectonic."
    exit 0
}

# Default: Headless Chrome + KaTeX rendering of planar_girth7_L21_paper.html -> planar_girth7_L21_paper.pdf
$chrome = "C:\Program Files\Google\Chrome\Application\chrome.exe"
if (-not (Test-Path -LiteralPath $chrome)) {
    throw "Chrome executable not found at $chrome. Pass -Engine tectonic if Tectonic is installed."
}

$htmlPath = Join-Path $root "planar_girth7_L21_paper.html"
$htmlUrl  = "file:///" + ($htmlPath -replace '\\', '/')
$pdfTmp   = Join-Path $root "planar_girth7_L21_paper.tmp.pdf"
$pdfOut   = Join-Path $root "planar_girth7_L21_paper.pdf"
$udir     = Join-Path $env:TEMP ("chrome-p002-pdf-" + [guid]::NewGuid().ToString("N"))
$errLog   = Join-Path $env:TEMP "chrome_p002_pdf_err.log"

if (Test-Path -LiteralPath $pdfTmp) { Remove-Item -LiteralPath $pdfTmp -Force }

Start-Process -FilePath $chrome -ArgumentList @(
    "--headless=new",
    "--disable-gpu",
    "--no-sandbox",
    "--no-pdf-header-footer",
    "--user-data-dir=$udir",
    "--virtual-time-budget=15000",
    "--print-to-pdf=$pdfTmp",
    $htmlUrl
) -Wait -PassThru -RedirectStandardError $errLog | Out-Null

Remove-Item -LiteralPath $udir -Recurse -Force -ErrorAction SilentlyContinue
if (-not (Test-Path -LiteralPath $pdfTmp)) {
    throw "Chrome failed to produce PDF at $pdfTmp"
}

$metaScript = @"
import os, pymupdf
tmp = r'$pdfTmp'
out = r'$pdfOut'
doc = pymupdf.open(tmp)
doc.set_metadata({
    'title': 'L(2,1)-Labeling of Subcubic Planar Graphs with Girth at Least 7: A Self-Contained Proof and Lean 4 Formalization',
    'author': 'Zhipeng Li',
    'subject': 'Self-contained analytical proof and pure Lean 4.37.1 Core/Std formalization (spec v1.2.0)',
    'keywords': 'L(2,1)-labeling, subcubic planar graphs, girth 7, discharging, list extension, fixed-key uniqueness, Lean 4, combinatorial maps',
})
doc.save(out, garbage=3, deflate=True)
doc.close()
os.remove(tmp)
print(f'Built {out} ({os.path.getsize(out):,} bytes)')
"@
$metaScript | & python -I -B -
if ($LASTEXITCODE -ne 0) { throw "Metadata post-processing failed" }
