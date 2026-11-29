#!/usr/bin/env bash
# Rebuild the entry target if necessary and audit the actual theorem constants.
set -euo pipefail
cd "$(dirname "$0")"
lake build StrongMaximal.EndpointUpperTheorem
audit="$(mktemp)"
trap 'rm -f "$audit"' EXIT
lake env lean --stdin >"$audit" <<'LEAN'
import StrongMaximal.EndpointUpperTheorem
#print axioms StrongMaximalEndpoint.R44_endpoint_upper_at_every_larger_coefficient
#print axioms StrongMaximalEndpoint.R44_actual_endpoint_upper_limsup
#print axioms StrongMaximalEndpoint.endpointConst_log_coefficient_upper
LEAN
cat "$audit"
for thm in R44_endpoint_upper_at_every_larger_coefficient R44_actual_endpoint_upper_limsup endpointConst_log_coefficient_upper; do
  tr '\n' ' ' <"$audit" |
    grep -Fq "'StrongMaximalEndpoint.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]"
done
echo "Verified original strong maximal endpoint upper bound and limsup."
