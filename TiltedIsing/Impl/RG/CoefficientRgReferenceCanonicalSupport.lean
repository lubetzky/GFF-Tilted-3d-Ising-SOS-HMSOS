-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceMomentumSum
public import TiltedIsing.Impl.RG.CoefficientRgReferenceMomentumTrim
public import TiltedIsing.Impl.RG.JetKernelTreeJointMoments
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # Exact support of the canonical reference shell series -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Every actual canonical color datum preserves exact momentum
support in the reference shell. Its mask uses the original complete
word, with the canonical occurrence casts kept in the same order. -/
theorem JetKernel.oneStepColorContraction_reference_exactMomentumSupport
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (K : Fin r → JetKernel D.shell.p)
    {κ ρ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ s c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hK : ∀ v, (K v).FiniteAt κ ρ s)
    (hExact : ∀ v, (K v).ExactMomentumSupport (jetEnlargedSamplingRadius D j)) :
    (JetKernel.oneStepColorContraction
      (sourceRGShellPairing D (criticalComplexShells D z true j)) r d K).ExactMomentumSupport
      (jetEnlargedSamplingRadius D j) := by
  classical
  let : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  let g := sourceRGShellPairing D (criticalComplexShells D z true j)
  let mask (v : Fin r) (b : Fin (d.degree v + 2) → Fin 4) : Prop :=
    ∀ i, (b i).val % 2 = 0 ↔ d.color v i = true
  have hmask :
      (fun (v : Fin r) (c : Fin (d.family.words v).length → JetLeg) =>
        mask v (fun i => (c (Fin.cast (d.length v).symm i)).1)) = d.mask := by
    funext v c
    apply propext
    exact (finCongr (d.length v).symm).forall_congr_left
  have hsupp {e : ℕ} (A : GaussianOccurrenceFamily (Fin r) (d.pairs + d.pairs + e))
      (he : 2 ≤ e) (ht : ∀ v, (A.words v).length = d.degree v + 2) :
      (JetKernel.oneStepMaskedContraction g A he (fun v => (ht v).symm ▸ d.even v)
        (fun v c => mask v (fun i => (c (Fin.cast (ht v).symm i)).1)) K).ExactMomentumSupport
          (jetEnlargedSamplingRadius D j) := by
    obtain ⟨n, rfl⟩ : ∃ n, e = n + 2 := ⟨e - 2, by omega⟩
    exact JetKernel.oneStepMaskedContraction_exactMomentumSupport_of_shellControl D z j hz A
      (fun v => (ht v).symm ▸ d.even v) d.degree ht K mask S hκ hρ hK hExact
  unfold JetKernel.oneStepColorContraction
  rw [← hmask]
  exact hsupp d.family d.nonconstant d.length

/-- Scalar weights, including the branching factorial, preserve the
support set of the complete signed symbol. -/
theorem JetKernel.ExactMomentumSupport.smul
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {R : ℝ}
    (hK : K.ExactMomentumSupport R) (a : ℂ) :
    (K.smul a).ExactMomentumSupport R := by
  intro n α q hq hne
  apply hK n α q hq
  intro hz
  exact hne (by rw [K.symbol_smul, hz, mul_zero])

/-- The norm majorant of a signed kernel family controls all its
pinned rows jointly in the family index and the retained positions. -/
theorem JetKernel.ExactMomentumSupport.tsum_of_sum_normAt_lt_top
    {I : Type*} {p : Fin 2 → ℝ × ℝ} {R κ ρ s : ℝ} (K : I → JetKernel p)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : ∀ i, (K i).ExactMomentumSupport R)
    (hnorm : (∑' i, (K i).normAt κ ρ s) < ⊤) :
    (JetKernel.tsum K).ExactMomentumSupport R := by
  apply JetKernel.ExactMomentumSupport.tsum_of_pinnedSummable K hK
  intro n a
  cases n with
  | zero =>
    have hz (i : I) (x : RGAnchoredPositionTuple 0) : (K i).value 1 a x.val = 0 :=
      (K i).support 1 a (by simp) x.val
    simp only [hz, norm_zero, summable_zero]
  | succ n =>
    apply (jetKernelTree_joint_weighted_summable K κ ρ s hρ hs hnorm n a).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro ix
    exact le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _)))

end TiltedIsing.Impl.RG
