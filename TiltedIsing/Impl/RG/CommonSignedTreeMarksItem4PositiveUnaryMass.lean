-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PlainRestrictedBirth

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PlainBirthSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PreparedUnary
import Mathlib.Tactic

/-! # The actual positive-shell unary birth on the split input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The unary covariance birth on either chart pays one ordinary
activity. Its restriction to the initial tag pays the tagged activity.
For the sine chart the quadratic local addresses remain in the
enumeration and give zero in the unary contraction. -/
theorem KernelChart.item4_positiveUnaryBirth_activity_of_joined (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p),
      @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
      ∀ {g dg : JetKernelOneStepPairingData D.p} {b c₁ cΓ η : ℝ}, 1 ≤ b → 0 < η →
      let s := infraredScale D.shell (j + 1)
      let ζ := 1 + KernelChart.z H
      JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
      JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ) →
      ‖ζ - 1‖ ≤ 1 / 96 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1 →
      ∀ (z : ℂ) (x m : ℝ), 0 ≤ x → 0 ≤ m →
      let U := D.item4UnaryInput H R
      let V := D.sineFreshSelfInput H R
      (∑' i, wickJoinedNormAt (U.term i) κ b s) ≤ ENNReal.ofReal x →
      (∑' i : {i : R.Ix // R.initialR i = true}, wickJoinedNormAt (R.term i.val) κ b s) ≤ ENNReal.ofReal m →
      let K := wickFreshSelfRoot g (rescalePairing dg z) s ζ V.term
      (∑' i, D.item4OutputActivity (j + 1) κ b (K i)) ≤ ENNReal.ofReal (C * (‖z‖ * η) * x) ∧
      (∑' i : {i : FreshSelfMarkIndex V.Ix // V.initialR i.2.1 = true},
        D.item4OutputActivity (j + 1) κ b (K i.val)) ≤ ENNReal.ofReal (C * (‖z‖ * η) * m) := by
  obtain ⟨cap, hcap, hOut⟩ := D.item4_outputActivity_sum_le_of_joinedPretrim
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨L, hL, hOut⟩ := hOut κ hκ hk
  have hJ : 0 < jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  let C := L * (1000 * jetKernelOneStepSelfConstant)
  refine ⟨C, by positivity, ?_⟩
  intro j H R hv g dg b c₁ cΓ η hb hη s ζ S T hz hG z x m hx hm U V hU hR K
  let sampler : JetSamplingKernel := D.sampler
  have hTag : (∑' i : {i : U.Ix // U.initialR i = true}, wickJoinedNormAt (U.term i.val) κ b s) ≤
      ENNReal.ofReal m := by
    let e : {i : R.Ix // R.initialR i = true} ≃ {i : U.Ix // U.initialR i = true} :=
      ⟨fun i => ⟨.inr (.inr (.inr i.val)), i.property⟩, by
          rintro ⟨i | i | i | i, hi⟩
          · exact Bool.noConfusion hi
          · exact Bool.noConfusion hi
          · exact Bool.noConfusion hi
          · exact ⟨i, hi⟩,
        fun i => by rcases i with ⟨i, hi⟩; rfl, by
          rintro ⟨i | i | i | i, hi⟩
          · exact Bool.noConfusion hi
          · exact Bool.noConfusion hi
          · exact Bool.noConfusion hi
          · rfl⟩
    exact (e.tsum_eq (fun i : {i : U.Ix // U.initialR i = true} =>
      wickJoinedNormAt (U.term i.val) κ b s)).symm.le.trans hR
  obtain ⟨hAll, hRestricted⟩ :=
    U.item4_unaryCovariance_pretrimMass_of_joined D.shell (j + 1) hκ.le (zero_lt_one.trans_le hb)
      S T hη ζ z hz hG x m hU hTag
  let τ := Real.sqrt ((5 / 4) * cΓ) / b
  have hτ : τ ≤ 1 := by
    have h := show 0 ≤ 1 / Real.sqrt (2 * ‖ζ‖) by positivity
    dsimp only [τ]
    linarith only [h, hG]
  have hBound (a : ℝ) (ha : 0 ≤ a) :
      (1000 * jetKernelOneStepSelfConstant * τ ^ 2) * (‖z‖ * η) * a ≤
        (1000 * jetKernelOneStepSelfConstant) * (‖z‖ * η) * a := by
    have hτ₀ : 0 ≤ τ := div_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hb)
    have h := mul_le_mul_of_nonneg_left (pow_le_one₀ hτ₀ hτ (n := 2))
      (show 0 ≤ 1000 * jetKernelOneStepSelfConstant by positivity)
    rw [mul_one] at h
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) ha
  have hEq (i : FreshSelfMarkIndex V.Ix) :
      K i = wickFreshSelfRoot g (rescalePairing dg z) s ζ U.term i :=
    D.item4_unaryBirth_eq_of_prepared H R g (rescalePairing dg z) i
  have hTransfer {I : Type} (Z : I → JetKernel D.p) (a : ℝ) (ha : 0 ≤ a)
      (h : (∑' i, (wickJoinedReweight (Z i) κ s).pretrimNorm κ b s) ≤
        ENNReal.ofReal ((1000 * jetKernelOneStepSelfConstant * τ ^ 2) * (‖z‖ * η) * a)) :
      (∑' i, D.item4OutputActivity (j + 1) κ b (Z i)) ≤ ENNReal.ofReal (C * (‖z‖ * η) * a) := by
    have ht := hOut b hb (j + 1) hv Z ((1000 * jetKernelOneStepSelfConstant) * (‖z‖ * η) * a)
      (by positivity) (h.trans (ENNReal.ofReal_le_ofReal (hBound a ha)))
    exact ht.trans_eq (congrArg ENNReal.ofReal (by dsimp only [C]; ring))
  refine ⟨hTransfer K x hx ?_, hTransfer (fun i : {i : FreshSelfMarkIndex V.Ix //
    V.initialR i.2.1 = true} => K i.val) m hm ?_⟩
  · simp_rw [hEq]
    exact hAll
  · simp_rw [hEq]
    exact hRestricted

end TiltedIsing.Impl.RG.Packet3
