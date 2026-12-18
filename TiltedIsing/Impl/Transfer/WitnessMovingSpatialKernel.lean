-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingSpatialCovariance
public import TiltedIsing.Impl.Transfer.WitnessEqualDegree
import Mathlib.Tactic

/-! # The matched normalized witness kernel and its colour balance -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge Dimers RG
open scoped Classical BigOperators FirstSourceGaussianBanach

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The marked Gaussian quotient with the matched fast covariance.
The input words use the original weights, exterior profile and balance
radius. The Gaussian functional uses the covariance at the moving
cutoff (Proposition 5.46 [`prop:witness-first-integration`]). -/
def witnessMovingSpatialKernel {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) : Algebra d :=
  let C := witnessMovingPhysicalSiteCovariance T F z y
  let Z := witnessSpatialInteraction D β ξ hT cut y c out
  Ring.inverse (externalCovarianceFunctional C (NormedSpace.exp Z)) *
    externalCovarianceFunctional C
      (witnessSpatialInsertion D marked β hβ ξ hξ T hT x s hs cut y c out * NormedSpace.exp Z)

/-- The matched spatial kernel with the generator weight removed. -/
def witnessMovingUnitSpatialKernel {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) : Algebra d :=
  ExteriorAlgebra.map (gaussianDiagonalScale fun _ : Fin (2 * d) => (c : ℂ)⁻¹)
    (witnessMovingSpatialKernel D marked β hβ ξ hξ T hT x s hs F z cut y c out)

set_option backward.isDefEq.respectTransparency false in
/-- The matched quotient is invariant under every nonzero colour rescaling. -/
theorem witnessMovingSpatialKernel_colourInvariant {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (t : ℂ) (ht : t ≠ 0) :
    ExteriorAlgebra.map (gaussianDiagonalScale (torusOutColourWeights out t))
        (witnessMovingSpatialKernel D marked β hβ ξ hξ T hT x s hs F z cut y c out) =
      witnessMovingSpatialKernel D marked β hβ ξ hξ T hT x s hs F z cut y c out := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let C := witnessMovingPhysicalSiteCovariance T F z y
  let Z := witnessSpatialInteraction D β ξ hT cut y c out
  let XB := witnessSpatialInsertion D marked β hβ ξ hξ T hT x s hs cut y c out
  let Φ := ExteriorAlgebra.map (torusTotalColourMap n out t)
  let Ψ := ExteriorAlgebra.map (gaussianDiagonalScale (torusOutColourWeights out t))
  have hZ : Φ Z = Z := by
    dsimp only [Φ, Z]
    unfold witnessSpatialInteraction
    rw [map_sum]
    exact Finset.sum_congr rfl (fun p _ =>
      torusPhysicalSiteInput_colourInvariant cut y _ _ out t ht _ _)
  have hXB : Φ XB = XB := by
    dsimp only [Φ, XB]
    unfold witnessSpatialInsertion
    rw [map_sum]
    exact Finset.sum_congr rfl (fun P _ =>
      torusPhysicalSiteInput_colourInvariant cut y _ _ out t ht _ _)
  have hexp : Φ (NormedSpace.exp Z) = NormedSpace.exp Z := by
    have h := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) Φ
      Φ.toLinearMap.continuous_of_finiteDimensional Z (by
        simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using
          (edist_lt_top Z 0))
    rw [h, hZ]
  have hA : Ψ (externalCovarianceFunctional C (NormedSpace.exp Z)) =
      externalCovarianceFunctional C (NormedSpace.exp Z) := by
    rw [← torusExternalCovarianceFunctional_colourMap C out t ht]
    exact congrArg _ hexp
  have hB : Ψ (externalCovarianceFunctional C (XB * NormedSpace.exp Z)) =
      externalCovarianceFunctional C (XB * NormedSpace.exp Z) := by
    rw [← torusExternalCovarianceFunctional_colourMap C out t ht]
    change externalCovarianceFunctional C (Φ (XB * NormedSpace.exp Z)) = _
    rw [map_mul, hXB, hexp]
  change Ψ (Ring.inverse (externalCovarianceFunctional C (NormedSpace.exp Z)) *
      externalCovarianceFunctional C (XB * NormedSpace.exp Z)) = _
  rw [map_mul, witness_map_ringInverse_of_fixed Ψ hA, hB]
  rfl

/-- The unit-weight kernel `K₁` is fixed by the external colour scaling, for every `t ≠ 0`. -/
theorem witnessMovingUnitSpatialKernel_colourInvariant {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (t : ℂ) (ht : t ≠ 0) :
    ExteriorAlgebra.map (gaussianDiagonalScale (torusOutColourWeights out t))
        (witnessMovingUnitSpatialKernel D marked β hβ ξ hξ T hT x s hs F z cut y c out) =
      witnessMovingUnitSpatialKernel D marked β hβ ξ hξ T hT x s hs F z cut y c out := by
  unfold witnessMovingUnitSpatialKernel
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, gaussianDiagonalScale_comm,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
    witnessMovingSpatialKernel_colourInvariant D marked β hβ ξ hξ T hT x s hs F z cut y c out t ht]

/-- Equal black and white degrees for the matched spatial representative,
using the charge-two map (Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessMovingUnitSpatialKernel_colourBalanced {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    SpatialKernelColourBalanced out
      (witnessMovingUnitSpatialKernel D marked β hβ ξ hξ T hT x s hs F z cut y c out) :=
  spatialKernelColourBalanced_of_fixed out _
    (witnessMovingUnitSpatialKernel_colourInvariant D marked β hβ ξ hξ T hT x s hs F z cut y c out 2
      two_ne_zero)

end

end TiltedIsing.Impl.Transfer

end
