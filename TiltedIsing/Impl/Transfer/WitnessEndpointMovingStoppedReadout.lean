-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingStoppedPolynomial
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
public import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Tactic

/-! # Exact four-field readout of the moving witness insertion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

/-- On the actual moving cutoff, the pencil obtained by inserting the
normalized witness is affine before the remaining four fields are integrated.
The coefficient is a stopped polynomial in the same frame and with the same
normalization as the zero-source polynomial (Lemma 5.47 [`lem:one-insertion-rg`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem lastModeMovingStoppedPolynomial_affine
    (T : RGTorusShape) (y : Fin 3 → ℂ) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) {m : ℕ}
    (h : Fintype.card (FirstStepConvolutionSlow
      (witnessMovingModeCutoff T y (sourceFastSetup F z))) = m + 2)
    (e : GeneratorSpace (m + 2) ≃ₗ[ℂ] GeneratorSpace (m + 2))
    (X Q : WitnessMovingRetainedAlgebra T y F z) (t : ℂ) :
    lastModeMovingStoppedPolynomial T y F z h e (X * (1 + t • Q)) =
      lastModeMovingStoppedPolynomial T y F z h e X +
        t • lastModeMovingStoppedPolynomial T y F z h e (X * Q) := by
  simp only [lastModeMovingStoppedPolynomial, mul_add, mul_one, mul_smul_comm, add_mul,
    smul_mul_assoc, map_add, map_smul, smul_add, smul_smul]
  rw [mul_comm t]

set_option backward.isDefEq.respectTransparency false in
/-- For the actual witness from the normalized moving first integration,
the coefficient of the stopped pencil integrates to the prescribed
unnormalized witness insertion. The identity retains the two selected
modes until after extracting the coefficient (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessMovingStoppedReadout_berezin_of_plateau_and_unit
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy : IsUnitTwist y) (c : ℝ) (hc : c ≠ 0)
    (hw : (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights) {d m : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup F z) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1)
    (hunit : IsUnit (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T F z y)
      (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out))))
    (h : Fintype.card (FirstStepConvolutionSlow
      (witnessMovingModeCutoff T y (sourceFastSetup F z))) = m + 2)
    (e : GeneratorSpace (m + 2) ≃ₗ[ℂ] GeneratorSpace (m + 2)) :
    let Q := ExteriorAlgebra.map (witnessSpatialOutputToEmbedding y (1 / Real.sqrt cut.cutoff.d.1)
          (Real.sqrt cut.cutoff.d.1) (witnessMovingRetainedEmbedding T y (sourceFastSetup F z)) out)
        (witnessMovingUnitSpatialKernel D marked β hβ ξ hξ T hT x s hs F z cut y c out)
    let X := witnessMovingIntegration T y F z
      (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT cut.cutoff.weights y (fun _ => 0)))
    let W := lastModeMovingStoppedPolynomial T y F z h e (X * Q)
    (∀ t : ℂ, lastModeMovingStoppedPolynomial T y F z h e (X * (1 + t • Q)) =
      lastModeMovingStoppedPolynomial T y F z h e X + t • W) ∧
    berezin 2 W = witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs cut.cutoff.weights y := by
  intro Q X W
  refine ⟨lastModeMovingStoppedPolynomial_affine T y F z h e X Q, ?_⟩
  rw [show W = lastModeMovingStoppedPolynomial T y F z h e (X * Q) from rfl,
    lastModeMovingStoppedPolynomial_berezin]
  exact witnessMovingUnnormalizedInsertion_eq_witnessBerezin_of_plateau_and_unit D marked
    β hβ ξ hξ T hT x s hs F z cut y hy c hc hw out hplateau hunit

end TiltedIsing.Impl.Transfer
