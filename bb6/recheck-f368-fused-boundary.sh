#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
for file in F368RawFourTrigger F368TwoSweep F368ThinGate F368WideGate F368RightEnd F368RightLanguage F368LeftProvenance F368TailPhase F368HomogeneousSeam F368DigitGrammar F368SeparatorReset F368SeparatorResidue F368FusedBoundary F368FusedExcludedRay F368FusedFlatRank F368FlatWord F368FlatFamily F368FlatLower F368FirstExit F368ShortestRich F368NearSeam F368CleanSeam F368BirthRepair F368ReverseSweep F368FiniteProduct F368FatalProductCertificate F368PrunedProduct F368PaddingSound F368AllowedClosure F368BufferedStep F368BufferedFrame F368BufferedEpisode F368BufferedWire F368SymbolicOuter F368SymbolicPath F368PhysicalPath F368CanonicalPath F368BufferedTable F368CodeWords F368AuthenticAllowed F368ShortRayCertificate F368ShortOrigin F368PumpedSeamCertificate F368PumpedSeam F368RibbonTransfer F368CleanBP F368CleanSeamShield F368CleanBirthGuard F368CleanCounterexample F368ExtendedFatalSupport F368ExtendedFatalCertificate F368ExtendedFatal F368ExtendedFatalConsequences F368SeparatorConnector F368ConnectorOriginCertificate F368ConnectorOrigin F368PairedConnectorCertificate F368PairedConnectorOrigin; do
  cp "$here/$file.lean" .
  LEAN_PATH="$tmp" "${LEAN:-lean}" -o "$file.olean" "$file.lean"
done
node "$here/f368-fused-boundary-audit.cjs"
F368_BOTH=1 node "$here/f368-regular-quotient.cjs" 8,12,24 0,1 50000 35
F368_TAGGED=1 F368_BOTH=1 node "$here/f368-regular-quotient.cjs" 8,12,24 0,1 50000 35
node "$here/f368-regular-ancestry.cjs" 25000 16 Q-ray
node "$here/f368-regular-ancestry.cjs" 25000 16 cut-8
node "$here/f368-regular-ancestry.cjs" 25000 16 cut-10-lineage

F368_PREFAST=1 F368_TAGGED=1 node "$here/f368-regular-ancestry.cjs" 50000 16 cut-24-lineage
F368_PREFAST=1 F368_TAGGED=1 node "$here/f368-regular-ancestry.cjs" 50000 16 cut-8-open-left
F368_BOTH=1 node "$here/f368-rich-quotient.cjs" 8,12,24,32 post 50000 24
node "$here/f368-success-preimage.cjs" 3,5 0,5 35000 10

F368_PREFAST=1 F368_TAGGED=1 node "$here/f368-regular-ancestry.cjs" 50000 16 rich-

node "$here/f368-flat-family-audit.cjs"
F368_PREFAST=1 F368_TAGGED=1 F368_LONG_FLAT=1 node "$here/f368-regular-ancestry.cjs" 50000 16 rich-
F368_BOTH=1 F368_LONG_FLAT=1 node "$here/f368-rich-quotient.cjs" 8,12,24 post 50000 24

F368_BOTH=1 F368_QUALIFIED=1 node "$here/f368-rich-quotient.cjs" 8,12,24,32 post 50000 24

node "$here/f368-first-exit-audit.cjs"
node "$here/f368-first-birth.cjs" 40000 6
node "$here/f368-first-birth.cjs" 60000 24 post

node "$here/f368-birth-repair-audit.cjs" | tee "$tmp/birth-audit.json"
cmp "$here/f368-birth-repair-audit.json" "$tmp/birth-audit.json"
node "$here/f368-repair-quotient.cjs" 80000 6 audit
node "$here/f368-fatal-family-certificate.cjs" | tee "$tmp/fatal-audit.json"
cmp "$here/f368-fatal-family-certificate-audit.json" "$tmp/fatal-audit.json"
node "$here/f368-fatal-product-graph.cjs"
node "$here/f368-generate-fatal-product-lean.cjs" > "$tmp/F368FatalProductCertificate.generated.lean"
cmp "$here/F368FatalProductCertificate.lean" "$tmp/F368FatalProductCertificate.generated.lean"
node "$here/f368-generate-buffered-table.cjs" > "$tmp/F368BufferedTable.generated.lean"
cmp "$here/F368BufferedTable.lean" "$tmp/F368BufferedTable.generated.lean"
node "$here/f368-generate-allowed-closure.cjs" > "$tmp/F368AllowedClosure.generated.lean"
cmp "$here/F368AllowedClosure.lean" "$tmp/F368AllowedClosure.generated.lean"
node "$here/f368-authentic-allowed-audit.cjs" | tee "$tmp/authentic-allowed-audit.json"
cmp "$here/f368-authentic-allowed-audit.json" "$tmp/authentic-allowed-audit.json"
node "$here/f368-generate-short-ray.cjs" > "$tmp/F368ShortRayCertificate.generated.lean"
cmp "$here/F368ShortRayCertificate.lean" "$tmp/F368ShortRayCertificate.generated.lean"
node "$here/f368-generate-pumped-seam.cjs" > "$tmp/F368PumpedSeamCertificate.generated.lean"
cmp "$here/F368PumpedSeamCertificate.lean" "$tmp/F368PumpedSeamCertificate.generated.lean"
node "$here/f368-ribbon-ancestry-audit.cjs" | tee "$tmp/ribbon-ancestry-audit.json"
cmp "$here/f368-ribbon-ancestry-audit.json" "$tmp/ribbon-ancestry-audit.json"
node "$here/f368-clean-first-birth-audit.cjs" | tee "$tmp/clean-first-birth-audit.json"
cmp "$here/f368-clean-first-birth-audit.json" "$tmp/clean-first-birth-audit.json"

node "$here/f368-generate-extended-fatal.cjs" > "$tmp/F368ExtendedFatalCertificate.generated.lean"
cmp "$here/F368ExtendedFatalCertificate.lean" "$tmp/F368ExtendedFatalCertificate.generated.lean"
node "$here/f368-extended-fatal-audit.cjs" | tee "$tmp/extended-fatal-audit.json"
cmp "$here/f368-extended-fatal-audit.json" "$tmp/extended-fatal-audit.json"
node "$here/f368-separator-j6-model.cjs" | tee "$tmp/separator-j6-model.json"
cmp "$here/f368-separator-j6-model.json" "$tmp/separator-j6-model.json"

node "$here/f368-generate-connector-origin.cjs" > "$tmp/F368ConnectorOriginCertificate.generated.lean"
cmp "$here/F368ConnectorOriginCertificate.lean" "$tmp/F368ConnectorOriginCertificate.generated.lean"
node "$here/f368-generate-paired-connector.cjs" > "$tmp/F368PairedConnectorCertificate.generated.lean"
cmp "$here/F368PairedConnectorCertificate.lean" "$tmp/F368PairedConnectorCertificate.generated.lean"
node "$here/f368-separator-connector-audit.cjs" | tee "$tmp/separator-connector-audit.json"
cmp "$here/f368-separator-connector-audit.json" "$tmp/separator-connector-audit.json"
node "$here/f368-connector-origin-audit.cjs" | tee "$tmp/connector-origin-audit.json"
cmp "$here/f368-connector-origin-audit.json" "$tmp/connector-origin-audit.json"
