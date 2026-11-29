import Lake
open Lake DSL

/-- Formalisation of the endpoint-constant bounds of the v1 manuscript.

`mathlib` is pinned to the same revision used by the sibling archived project. -/
package «strong-maximal-endpoint»

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib StrongMaximal where
  roots := #[`StrongMaximal,
    `ActualDensityFourier,
    `ActualEdgeworthCDF,
    `ActualIncrementLog,
    `AffineDensity,
    `BernoulliLogCubic,
    `EdgeworthReference,
    `FixedCDFApply,
    `FixedCDFCentralIntegral,
    `FixedCDFRate,
    `FixedCDFWholeFrequency,
    `FixedCentralNumeric,
    `FixedContinuousDensity,
    `FixedEdgeworthCentral,
    `FixedFarStandardized,
    `FixedFourierCentralDecay,
    `FixedFourierFarTail,
    `FixedGammaBernoulli,
    `FixedProductFourier,
    `FixedProductLog,
    `FixedReferenceTail,
    `FixedTailBounds,
    `FourierCDFBound,
    `FourierPrimitive,
    `FourierPrimitiveCore,
    `GaussianCenteringAsymptotic,
    `GaussianCenteringLogBounds,
    `GaussianDerivativeSpectra,
    `GaussianMills,
    `GaussianMillsRatio,
    `GaussianMillsRoot,
    `GaussianPaperCentering,
    `GaussianShiftControl,
    `IncrementCharacteristic,
    `IncrementFourierDecay,
    `IncrementLogFourth,
    `PaperThresholdCDF]
