-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFInputMass
public import TiltedIsing.Impl.RG.JetKernelOneStepAbstractDifferential
import Mathlib.Tactic

/-! # Complete degree summation and the marked quotient response -/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- A summable bound on the selected masses controls the norm of the
sum in the output chart. -/
theorem finiteVolumeBBFCanonicalChart_sum_le_of_majorant
    {I F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    (out : I → F) (selectedMass majorant : I → ℝ)
    (hout : ∀ i, ‖out i‖ ≤ selectedMass i)
    (hcount : ∀ i, selectedMass i ≤ majorant i) (hmajor : Summable majorant) :
    Summable selectedMass ∧ Summable out ∧
      ‖∑' i, out i‖ ≤ (∑' i, selectedMass i) ∧
      (∑' i, selectedMass i) ≤ ∑' i, majorant i := by
  have hselected := hmajor.of_nonneg_of_le (fun i => (norm_nonneg _).trans (hout i)) hcount
  have habs := hselected.of_nonneg_of_le (fun _ => norm_nonneg _) hout
  exact ⟨hselected, habs.of_norm, (norm_tsum_le_tsum_norm habs).trans
    (habs.tsum_le_tsum hout hselected), hselected.tsum_le_tsum hcount hmajor⟩

/-- For an assembled homogeneous chart, the Fréchet differential is
exactly the sum of replacements of one incoming chart. The same
multilinear majorant bounds each replacement with no change to the
unmarked inputs. -/
theorem finiteVolumeBBFCanonicalChart_marked_response_of_envelope
    (Γ : AddSubgroup (ℤ × ℤ)) {r : ℕ} {ι : Type*} [Fintype ι]
    (selected : ι → ContinuousMultilinearMap ℂ
      (fun _ : Fin (r + 2) => FiniteVolumeJetChart Γ) (FiniteVolumeJetChart Γ))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ u, (∑ i, ‖selected i u‖) ≤ C * ∏ j, ‖u j‖)
    (x e : FiniteVolumeJetChart Γ) :
    let M := ∑ i, selected i
    let D := jetKernelOneStepDiagonalDerivative M x
    HasFDerivAt (fun y => finiteVolumeBBFCanonicalChart Γ (fun i => selected i (fun _ => y)))
      D x ∧
      D e = ∑ j, finiteVolumeBBFCanonicalChart Γ
        (fun i => selected i (Function.update (fun _ => x) j e)) ∧
      ‖D e‖ ≤ ((r + 2 : ℕ) * C * ‖x‖ ^ (r + 1)) * ‖e‖ := by
  intro M D
  have hM : ‖M‖ ≤ C := by
    apply ContinuousMultilinearMap.opNorm_le_bound hC
    intro u
    simpa only [M, sum_apply] using
      (norm_sum_le Finset.univ (fun i => selected i u)).trans (hbound u)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [M, sum_apply, finiteVolumeBBFCanonicalChart] using
      jetKernelOneStep_hasFDerivAt_diagonal M x
  · rw [jetKernelOneStepDiagonalDerivative_apply]
    simp only [M, sum_apply, finiteVolumeBBFCanonicalChart]
  · refine (D.le_opNorm e).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (jetKernelOneStepDiagonalDerivative_norm_le M x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _))
        (by positivity))

end TiltedIsing.Impl.RG
