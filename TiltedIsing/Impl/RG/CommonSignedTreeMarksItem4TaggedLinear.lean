-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveCarryEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainPairingPretrim

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation
import Mathlib.Tactic

/-! # Initial-tagged carry and unary rows at a moving primitive pairing -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private noncomputable def item4_taggedPreparedEquiv (D : KernelChart) {j : ℕ}
    (H : Hist (j + 1)) (R : KernelRoots D.p) :
    let U := D.rootInput H (R.insert (D.oldLocal H))
    {i : R.Ix // R.initialR i = true} ≃ {i : U.Ix // U.initialR i = true} := by
  intro U
  let f : {i : R.Ix // R.initialR i = true} → {i : U.Ix // U.initialR i = true} :=
    fun i => ⟨.inr (.inr (.inr i.val)), i.property⟩
  let inv : {i : U.Ix // U.initialR i = true} → {i : R.Ix // R.initialR i = true} := by
    rintro ⟨i | i | i | i, hi⟩
    · exact Bool.noConfusion hi
    · exact Bool.noConfusion hi
    · exact Bool.noConfusion hi
    · exact ⟨i, hi⟩
  refine ⟨f, inv, fun _ => rfl, ?_⟩
  rintro ⟨i | i | i | i, hi⟩
  · exact Bool.noConfusion hi
  · exact Bool.noConfusion hi
  · exact Bool.noConfusion hi
  · rfl

/-- On the actual initial-tagged carries the fixed trim retains the
irrelevant decay. Each tagged unary row uses that same inherited child,
with its normalization and the outgoing covariance in their own units. -/
theorem KernelChart.item4_taggedCarry_and_selfPretrim_of_pairing
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    {g : JetKernelOneStepPairingData D.p} {κ b c₁ cΓ m : ℝ}
    (hκ : 0 < κ) (hb : 0 < b) (_hm : 0 ≤ m)
    (hz : ‖KernelChart.z H‖ ≤ 1 / 96) (hI : ∀ i, (R.term i).IsIrrelevant)
    (hR : (∑' i : {i : R.Ix // R.initialR i = true},
      wickJoinedNormAt (R.term i.val) κ b (infraredScale D.shell (j + 1))) ≤ ENNReal.ofReal m)
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell (j + 1)) c₁ cΓ) :
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let ζ := 1 + KernelChart.z H
    1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
    let U := D.rootInput H (R.insert (D.oldLocal H))
    let O := U.contract (rescalePairing g ζ)
    let A := JetKernelOneStepCanonicalSelfIndex × U.Ix
    (∑' i : {i : U.Ix // U.initialR i = true},
      wickJoinedNormAt (D.rem (j + 2) (U.term i.val)) κ b t) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ)) * m) ∧
    (∑' i : {i : U.Ix // U.initialR i = true}, (U.term i.val).normAt κ b t) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ)) * m) ∧
    (∑' a : {a : A // O.initialR (.inr (.inl a)) = true},
      (wickJoinedReweight (O.term (.inr (.inl a.val))) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 * m) := by
  intro s t ζ hreserve U O A
  let I := {i : R.Ix // R.initialR i = true}
  let W (i : I) := wickJoinedNormAt (R.term i.val) κ b s
  have hfin (i : I) : W i < ⊤ := (ENNReal.le_tsum i).trans_lt (hR.trans_lt ENNReal.ofReal_lt_top)
  have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by simpa only [ζ, add_sub_cancel_left] using hz
  have hne : ζ ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, norm_one] at hζ
    norm_num at hζ
  let e := item4_taggedPreparedEquiv D H R
  have he (i : I) : U.term (e i).val = (R.term i.val).normalize ζ := by
    change U.term (.inr (.inr (.inr i.val))) = _
    rfl
  refine ⟨?_, ?_, ?_⟩
  · let c := (2 : ℝ) ^ (-(15 / 16 : ℝ))
    have hc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
    rw [← e.tsum_eq (fun i : {i : U.Ix // U.initialR i = true} =>
      wickJoinedNormAt (D.rem (j + 2) (U.term i.val)) κ b t)]
    rw [ENNReal.ofReal_mul hc]
    refine (ENNReal.tsum_le_tsum (g := fun i => ENNReal.ofReal c * W i) ?_).trans ?_
    · intro i
      rw [he]
      have h := (D.item4_inheritedCarry_bound_of_joined (j + 1) (R.term i.val) (hI i.val)
        ζ hζ κ b hκ hb (W i).toReal ENNReal.toReal_nonneg (ENNReal.ofReal_toReal (hfin i).ne).ge).2
      rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal (hfin i).ne] at h
      exact h
    · rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right hR _
  · let c := (2 : ℝ) ^ (-(15 / 16 : ℝ))
    have hc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
    rw [← e.tsum_eq (fun i : {i : U.Ix // U.initialR i = true} =>
      (U.term i.val).normAt κ b t)]
    rw [ENNReal.ofReal_mul hc]
    refine (ENNReal.tsum_le_tsum (g := fun i => ENNReal.ofReal c * W i) ?_).trans ?_
    · intro i
      rw [he]
      have h := (D.item4_inheritedCarry_bound_of_joined (j + 1) (R.term i.val) (hI i.val)
        ζ hζ κ b hκ hb (W i).toReal ENNReal.toReal_nonneg (ENNReal.ofReal_toReal (hfin i).ne).ge).1
      rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal (hfin i).ne] at h
      exact h
    · rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right hR _
  · let f : JetKernelOneStepCanonicalSelfIndex × I ≃
        {a : A // O.initialR (.inr (.inl a)) = true} :=
      { toFun := fun a => ⟨(a.1, (e a.2).val), (e a.2).property⟩
        invFun := fun a => (a.val.1, e.symm ⟨a.val.2, a.property⟩)
        left_inv := fun a => Prod.ext rfl (e.symm_apply_apply a.2)
        right_inv := fun a => Subtype.ext (Prod.ext rfl
          (congrArg Subtype.val (e.apply_symm_apply ⟨a.val.2, a.property⟩))) }
    let Q : KernelRoots D.p := ⟨I, fun i => R.term i.val, fun _ => true⟩
    have hterm (a : JetKernelOneStepCanonicalSelfIndex × I) :
        O.term (.inr (.inl (f a).val)) =
          (JetKernel.oneStepCanonicalSelf g a.1 (Q.term a.2)).normalize ζ := by
      change JetKernel.oneStepCanonicalSelf (rescalePairing g ζ) a.1 (U.term (e a.2).val) = _
      rw [he]
      exact Q.contract_fieldUnits g ζ hne (.inr (.inl a))
    rw [← f.tsum_eq (fun a : {a : A // O.initialR (.inr (.inl a)) = true} =>
      (wickJoinedReweight (O.term (.inr (.inl a.val))) κ s).pretrimNorm κ b s)]
    simp_rw [hterm]
    have h := Q.self_joinedPretrimMass_of_joined S hκ.le hb ζ hζ hreserve hfin
    have hC : 0 ≤ 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 := by
      have h₀ := jetKernelOneStep_le_self_constant 0
      norm_num at h₀
      positivity
    rw [ENNReal.ofReal_mul hC]
    exact h.trans (mul_le_mul_right hR _)

end TiltedIsing.Impl.RG.Packet3
