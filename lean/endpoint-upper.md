# Lean verification of the strong maximal endpoint upper bound

The Lean development proves the upper half of Theorem 1.1 for the least
endpoint constant of the original, uncentered strong maximal operator over
axis-parallel rectangles. This is not merely a result for a fixed policy or
a conditional comparison.

- [`R44_endpoint_upper_at_every_larger_coefficient`](StrongMaximal/ChangedActionR44EndpointUpper.lean):
  for each coefficient $C>(3+\mu)/12$, the exponential upper bound
  with exponent $n\mu-\sqrt{\mu n}z_n+C\log n$ holds for all sufficiently
  large dimensions, both for the original endpoint constant and for the
  predictable history model.
- [`R44_actual_endpoint_upper_limsup`](StrongMaximal/ChangedActionR44EndpointLimsup.lean):
  the corresponding normalized limsup is at most `(3 + μ) / 12` in both cases.
  The centering uses the positive root in the paper, not its leading
  approximation; see [`paperZ_spec`](GaussianPaperCentering.lean).

The public-facing declaration [`endpointConst_log_coefficient_upper`](StrongMaximal/EndpointUpperTheorem.lean)
uses the original `Eexp`, `dOf`, and `cHi` definitions. It identifies both
formal definitions of the positive centering root by uniqueness.

The development uses the original Orlicz budget and the comparison from the
original operator to the history model. The statements do not prove the
lower half of the paper's two-sided bound, equality between the operator and
the model, or attainment of the displayed upper coefficient.

## Reproduce

From a fresh checkout, with Elan installed:

```sh
cd lean
lake exe cache get
./verify-endpoint-upper.sh
```

The project pins Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The script builds the entry
declarations and checks that they depend only on `propext`,
`Classical.choice`, and `Quot.sound` (no `sorryAx` or project axioms).
