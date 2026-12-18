-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsChildren
public import TiltedIsing.Impl.RG.PhysicalDispersion
public import TiltedIsing.Impl.Transfer.FreeWeightsLiquid
public import TiltedIsing.External.Defs.MomentumSquare
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Tuning and equal-density source statements for coefficient-RG

These carriers restate `prop:fixed-zero-tuning` and `lem:pressure-equal-density`
from Proposition 5.40 [`prop:fixed-zero-tuning`]; Lemma 5.43 [`lem:pressure-equal-density`]. The matching output uses the actual
physical dressed dispersion and the free density dispersion; the pressure
carrier below uses the finite canonical normalization of the fixed RG
coefficients.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge
open MeasureTheory Filter Topology
open scoped BigOperators

noncomputable section

local instance coefficientRgPressureMatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-! ### The free data in the orientation convention

The canonical law, the densities `ρ.1 i` and `coefficientRgLiquidEdgeWeight` index the three
edge orientations `i = 0, 1, 2` with weights `(c, b, a)`, and `kasteleynSymbol w = a + b e^{ik₁} +
c e^{ik₂}` (§5.1 [`sec:fat-determinant`]) puts the weight of orientation `2` on the constant term. The free
weights of a density are proportional to `sin πρ_i` BY ORIENTATION (§5.5.3 [`sec:fixed-sector-limit`]: `ω_r ↔ (c, b, a)` for `r = 1, 2, 3`). The literal formulas of §5.5.3 [`sec:fixed-sector-limit`]
(`freeFermiMomentum`, `freeDispersion (freeWeights ρ)`, `densityLiquidWeights`) attach `ρ₀` to
the constant term; they are the same objects for the REVERSED density `(ρ₂, ρ₁, ρ₀)`. -/

/-- The density with its orientation order reversed, `(ρ₂, ρ₁, ρ₀)`. -/
def openDensitySimplexReverse (ρ : OpenDensitySimplex) : OpenDensitySimplex :=
  ⟨fun i => ρ.1 (Fin.rev i), fun i => ρ.2.1 (Fin.rev i), by
    have h : ∑ i : Fin 3, ρ.1 i = 1 := ρ.2.2
    calc ∑ i : Fin 3, ρ.1 (Fin.rev i) = ∑ i : Fin 3, ρ.1 i :=
          Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
      _ = 1 := h⟩

/-- **The orientation-consistent free liquid weights** of a density (§5.1 [`sec:fat-determinant`]; §5.5.3 [`sec:fixed-sector-limit`]): the max-normalized liquid weights whose edge of orientation `i` has
weight proportional to `sin πρ_i`, i.e. `(a, b, c) ∝ (sin πρ₂, sin πρ₁, sin πρ₀)`. -/
noncomputable def coefficientRgOrientedFreeWeights (ρ : OpenDensitySimplex) :
    LiquidHoneycombWeights :=
  densityLiquidWeights (openDensitySimplexReverse ρ)

/-- **The orientation-consistent Fermi momentum** `p(ρ) = (π(1 − ρ₀), −π(1 − ρ₁))` (§5.5.3 [`sec:fixed-sector-limit`]: the source's `ρ₃, ρ₂` are the densities of orientations `0, 1`). -/
noncomputable def coefficientRgOrientedFermiMomentum (ρ : OpenDensitySimplex) : ℝ × ℝ :=
  (Real.pi * (1 - ρ.1 0), -Real.pi * (1 - ρ.1 1))

/-- The edge of orientation `i` of the oriented free weights carries `sin πρ_i`, up to the
common max-normalization. -/
theorem coefficientRgOrientedFreeWeights_edge (ρ : OpenDensitySimplex) (i : Fin 3) :
    coefficientRgLiquidEdgeWeight (coefficientRgOrientedFreeWeights ρ) i =
      Real.sin (Real.pi * ρ.1 i) / densitySineMaximum (openDensitySimplexReverse ρ) := by
  fin_cases i <;>
    simp [coefficientRgLiquidEdgeWeight, coefficientRgOrientedFreeWeights, densityLiquidWeights,
      openDensitySimplexReverse, densitySineWeight]

/-- The oriented Fermi momentum is the literal one of the reversed density. -/
theorem coefficientRgOrientedFermiMomentum_eq (ρ : OpenDensitySimplex) :
    coefficientRgOrientedFermiMomentum ρ = freeFermiMomentum (openDensitySimplexReverse ρ) := by
  rfl

/-- **The zeros of the oriented free symbol are the oriented Fermi momenta** (§5.5.3 [`sec:fixed-sector-limit`] in the orientation convention): the two triangle roots of
`coefficientRgOrientedFreeWeights ρ` are `±p(ρ)`. -/
theorem coefficientRgOrientedFreeWeights_roots (ρ : OpenDensitySimplex) :
    liquidRootPlus (coefficientRgOrientedFreeWeights ρ) = coefficientRgOrientedFermiMomentum ρ ∧
      liquidRootMinus (coefficientRgOrientedFreeWeights ρ) =
        -coefficientRgOrientedFermiMomentum ρ := by
  rw [coefficientRgOrientedFermiMomentum_eq]
  exact densityLiquid_roots _

/-- The oriented free symbol vanishes on the momentum square exactly at `±p(ρ)`. -/
theorem coefficientRgOrientedFreeSymbol_zero_iff (ρ : OpenDensitySimplex) (k : ℝ × ℝ)
    (hk : k ∈ momentumSquare) :
    kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k = 0 ↔
      k = coefficientRgOrientedFermiMomentum ρ ∨ k = -coefficientRgOrientedFermiMomentum ρ := by
  rw [kasteleynSymbol_zero_iff_liquidRoots _ k hk, (coefficientRgOrientedFreeWeights_roots ρ).1,
    (coefficientRgOrientedFreeWeights_roots ρ).2]

/-- **The `C^3` deviation of the dressed dispersion from the free symbol** at order `j` and
momentum `k` (eq. (5.52) [`eq:fixed-zero-tuning`]): the norm of the `j`-th derivative of `D − μ̄(ρ)`, with
`μ̄(ρ) = kasteleynSymbol (coefficientRgOrientedFreeWeights ρ)` the free symbol in the
orientation convention and in the max-normalization of `D` (the dressed dispersion is built
on `kasteleynSymbol` of max-normalized weights; the source's `μ_{ω̄}` with `ω̄₁ = 1` differs
from it by a positive factor bounded above and below on compact density sets). The `C³`
bound is stated pointwise in `j ≤ 3` and `k`, so no supremum default enters. -/
noncomputable def CoefficientRgDressedDispersionC3Deviation
    (P : PhysicalDispersionSetup) (ρ : OpenDensitySimplex) (j : ℕ) (k : ℝ × ℝ) : ℝ :=
  ‖iteratedFDeriv ℝ j
    (fun q => physicalDressedDispersion P q -
      kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) q) k‖

/-- Gauge-invariant logarithmic coordinates for positive liquid weights,
corresponding to `u=(log ω₂,log ω₃)` after setting `ω₁=1`, Lemma 5.43 [`lem:pressure-equal-density`]. -/
noncomputable def coefficientRgLogLiquidCoordinates
    (w : LiquidHoneycombWeights) : ℝ × ℝ :=
  (Real.log (w.b / w.a), Real.log (w.c / w.a))

/-- The finite canonical partition sum from the fixed RG completion and
positive liquid edge weights, before taking its logarithm, Lemma 5.43 [`lem:pressure-equal-density`]. -/
noncomputable def coefficientRgCanonicalPartitionSum
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (T : RGTorusShape)
    (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) : ℝ :=
  ∑ M : RGTorusPerfectEdgeMatching T,
    (coefficientRgCanonicalWeight F hβ hξ T hT w M).toReal

/-- Number of black vertices, the normalization volume `V_N` of the
finite canonical partition (Lemma 5.43 [`lem:pressure-equal-density`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]).
Each coordinate site has exactly one black vertex. -/
@[expose] noncomputable def coefficientRgCanonicalVolume (T : RGTorusShape) : ℝ :=
  (Nat.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)

/-- The canonical log partition in the gauge `a = 1`. Dividing each edge
weight by `a` multiplies every perfect-matching weight by `a⁻ⱽ`, since
every black vertex contributes exactly one edge (Lemma 5.43 [`lem:pressure-equal-density`]).
The canonical probabilities therefore use the same max-normalized weight
representative as before the gauge change. -/
@[expose] noncomputable def coefficientRgCanonicalLogPartitionAGauge
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (T : RGTorusShape)
    (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) : ℝ :=
  Real.log (coefficientRgCanonicalPartitionSum F hβ hξ T hT w) -
    coefficientRgCanonicalVolume T * Real.log w.a

/-- A canonical pressure carrier on a compact convex neighborhood in log
weight coordinates. `partitionLog` is the logarithm of the actual positive
canonical partition sum for the fixed coefficient family; `law` is its
interacting local limit. The fields are exactly the pressure and gradient
objects asserted in Lemma 5.43 [`lem:pressure-equal-density`]. -/
structure CoefficientRgCanonicalPressureData
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    (U : Set (ℝ × ℝ)) where
  weights : (u : ℝ × ℝ) → u ∈ U → LiquidHoneycombWeights
  weights_coordinates : ∀ (u : ℝ × ℝ) (hu : u ∈ U),
    coefficientRgLogLiquidCoordinates (weights u hu) = u
  law : (u : ℝ × ℝ) → u ∈ U → StationaryErgodicLozengeLaw
  pressure : ℝ × ℝ → ℝ
  pressure_convex : ConvexOn ℝ U pressure
  pressure_contDiff : ContDiffOn ℝ 1 pressure U
  partitionLog : (T : RGTorusShape) → T ∈ F.tori →
    (u : ℝ × ℝ) → u ∈ U → ℝ
  pressure_error_constant : ℝ
  pressure_error_constant_nonneg : 0 ≤ pressure_error_constant
  pressure_asymptotic : ∀ (T : RGTorusShape) (hT : T ∈ F.tori)
      (u : ℝ × ℝ) (hu : u ∈ U),
    |partitionLog T hT u hu - coefficientRgCanonicalVolume T * pressure u| ≤
      pressure_error_constant
  partitionLog_eq_actual : ∀ (T : RGTorusShape) (hT : T ∈ F.tori)
      (u : ℝ × ℝ) (hu : u ∈ U),
    partitionLog T hT u hu =
      coefficientRgCanonicalLogPartitionAGauge F hβ hξ T hT (weights u hu)
  gradient_density : ∀ (u : ℝ × ℝ) (hu : u ∈ U),
    fderiv ℝ pressure u (1, 0) =
        lozengeOrientationDensity (law u hu) 1 ∧
      fderiv ℝ pressure u (0, 1) =
        lozengeOrientationDensity (law u hu) 0
  canonical_limit : ∀ (u : ℝ × ℝ) (hu : u ∈ U),
    CoefficientRgCanonicalInfiniteVolumeLaw F hβ hξ (weights u hu) (law u hu)

/-- The canonical pressure chart at one active temperature, coefficient
parameter and liquid weight (Lemma 5.43 [`lem:pressure-equal-density`]). -/
def ChartAt (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (w₀ : LiquidHoneycombWeights) : Prop :=
  ∃ U : Set (ℝ × ℝ), Convex ℝ U ∧ IsCompact U ∧
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧
      coefficientRgLogLiquidCoordinates w₀ ∈ V ∧ V ⊆ U ∧
    ∃ data : CoefficientRgCanonicalPressureData F hβ hξ U,
      ∀ (u v : ℝ × ℝ) (hu : u ∈ U) (hv : v ∈ U),
        (∀ i : Fin 3,
          lozengeOrientationDensity (data.law u hu) i =
            lozengeOrientationDensity (data.law v hv) i) →
        data.law u hu = data.law v hv

/-- The canonical pressure chart on a neighborhood domain, eventually
in inverse temperature for each compact set of weights. -/
def PressureNearScoped : Prop :=
  ∀ F : TemperatureIndexedFamily (ℝ × ℝ), NearDomain F →
    ∀ W : CoefficientRgCompactLiquidWeightSet, ∀ᶠ β : ℝ in atTop,
    ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : ℝ × ℝ)
      (hξ : ξ ∈ (F.slice β).parameterRange),
    ∀ w ∈ W.weights, ChartAt (F.slice β) hβ hξ w

end
end TiltedIsing.Impl.RG

end
