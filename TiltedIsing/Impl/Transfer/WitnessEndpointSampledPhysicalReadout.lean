-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointMovingStoppedReadout
public import TiltedIsing.Impl.Transfer.OneInsertionRgLastMode
import TiltedIsing.Impl.RG.BulkFirstStepDualGaussian
import Mathlib.Tactic

/-! # The marked coefficient in the normalized physical frame -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Use the
zero-source polynomial normalization on the whole marked pencil. The
coefficient at one mark is read with the same prefactor and action that
normalize the zero-source polynomial. The identity holds also when the
twisted Berezin integral at zero vanishes. -/
theorem witnessMovingUnnormalizedInsertion_eq_of_sampledPencil
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar) {m : ℕ}
    (h : Fintype.card (FirstStepConvolutionSlow
      (witnessMovingModeCutoff T y (sourceFastSetup F z))) = m + 2)
    (e : GeneratorSpace (m + 2) ≃ₗ[ℂ] GeneratorSpace (m + 2))
    (Q : WitnessMovingRetainedAlgebra T y F z)
    (factor vacuum a P : ℂ) (U R H : Algebra 2) (bare : Fin 2 → ℂ) :
    let X := witnessMovingIntegration T y F z
      (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y (fun _ => 0)))
    let stop := lastModeMovingStoppedPolynomial T y F z h e
    let K := IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare))
    (∀ mark : ℂ, stop (X * (1 + mark • Q)) =
      factor • ((vacuum • (U * (1 + mark • (a • 1 + R)))) * K)) →
    (factor * vacuum) • (U * K) = P • NormedSpace.exp H →
    stop X = P • NormedSpace.exp H ∧
      witnessMovingUnnormalizedInsertion D β ξ T hT w y F z Q =
        P * berezin 2 (NormedSpace.exp H * (algebraMap ℂ (Algebra 2) a + R)) := by
  intro X stop K hPencil hZero
  have hcomm (Y : Algebra 2) : Commute K Y := by
    change Commute (IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare))) Y
    rw [← firstBulkNormedExp_eq_nilpotentExp _ ⟨_, bilinearForm_pow_eq_zero _⟩]
    exact (bilinearForm_commute (Matrix.diagonal bare) Y).exp_left
  have hMarked (mark : ℂ) :
      stop (X * (1 + mark • Q)) = P • (NormedSpace.exp H * (1 + mark • (a • 1 + R))) := by
    rw [hPencil, smul_mul_assoc, smul_smul, mul_assoc, (hcomm _).eq.symm,
      ← mul_assoc, ← smul_mul_assoc, hZero, smul_mul_assoc]
  have h₀ : stop X = P • NormedSpace.exp H := by
    simpa only [zero_smul, add_zero, mul_one] using hMarked 0
  refine ⟨h₀, ?_⟩
  have h₁ := hMarked 1
  rw [show stop (X * (1 + (1 : ℂ) • Q)) = stop X + (1 : ℂ) • stop (X * Q) from
    lastModeMovingStoppedPolynomial_affine T y F z h e X Q 1] at h₁
  simp only [one_smul, mul_add, mul_one, smul_add] at h₁
  rw [← h₀] at h₁
  have hQ : stop (X * Q) = P • (NormedSpace.exp H * (a • 1 + R)) := by
    simpa only [mul_add, smul_add] using add_left_cancel h₁
  change witnessMovingRetainedReadout T y F z (X * Q) = _
  rw [← lastModeMovingStoppedPolynomial_berezin T y F z h e]
  change berezin 2 (stop (X * Q)) = _
  rw [hQ, map_smul, smul_eq_mul, Algebra.algebraMap_eq_smul_one]

end TiltedIsing.Impl.Transfer
