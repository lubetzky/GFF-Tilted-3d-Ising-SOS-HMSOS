-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCarry
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySineLocalBound

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySineLocalBound
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryInheritedStep
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointSupport
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksSuffixAmplitude
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryReadout
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTaylorCarry
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RatioBirthRequest
import Mathlib.Tactic

/-! # The changed ordinary local through the fixed sampler -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5OrdinaryTrimAddress

private theorem probeMass_mono_rows (D : KernelChart) (F : Item5JointWindow) (j : ℕ)
    {A B : Item5OrdinaryRow → ENNReal} (h : ∀ i, A i ≤ B i) (r : Item5OrdinaryRow) :
    probeMass D F j A r ≤ probeMass D F j B r := by
  simp only [probeMass_eq]
  refine add_le_add ?_ (Finset.sum_le_sum (fun i _ => mul_le_mul_right (h i) _))
  split_ifs
  · exact h r
  · rfl

private theorem probeMass_zero_rows (D : KernelChart) (F : Item5JointWindow) (j : ℕ)
    (r : Item5OrdinaryRow) : probeMass D F j (fun _ => 0) r = 0 := by
  simp [probeMass_eq]

end Item5OrdinaryTrimAddress

namespace Item5PrimitivePrefix

variable {D : KernelChart}

private theorem ordinaryLocalBirthMass_zero (X Y : Item5PrimitivePrefix D)
    (hx : (X.history 0).2 = 0) (hy : (Y.history 0).2 = 0)
    (keep : List (Option ℕ) → Prop) (r : Item5OrdinaryRow) :
    X.ordinaryLocalBirthMass Y 0 keep r = 0 := by
  let H : Hist 0 := fun i => X.history i.val
  let K : Hist 0 := fun i => Y.history i.val
  have h₁ := item5_prepared_local_ordinary_zero D H hx (X.source 0)
    (r.1 + 1) r.2.1 r.2.2.val
  have h₂ := item5_prepared_local_ordinary_zero D K hy (Y.source 0)
    (r.1 + 1) r.2.1 r.2.2.val
  change (if keep [] then
    ‖(Item5CenteredState.localState D).prepared K (Y.source 0) [] (r.1 + 1) r.2.1 r.2.2.val -
      (Item5CenteredState.localState D).prepared H (X.source 0) [] (r.1 + 1) r.2.1 r.2.2.val‖ₑ else 0) = 0
  rw [h₁, h₂, sub_self, enorm_zero, ite_self]

/-- The changed local has zero mass on the original Taylor trim, since
each of the two prescribed locals has support only on annihilated columns. -/
theorem ordinaryLocalBirthMass_taylor_probe_eq_zero (X Y : Item5PrimitivePrefix D)
    (hD : D.loc = .taylor) (hx : (X.history 0).2 = 0) (hy : (Y.history 0).2 = 0)
    (j : ℕ) (F : Item5Cutoff) (keep : List (Option ℕ) → Prop) (r : Item5OrdinaryRow) :
    Item5OrdinaryTrimAddress.probeMass D F.1 j (X.ordinaryLocalBirthMass Y j keep) r = 0 := by
  cases j with
  | zero =>
    simp only [show X.ordinaryLocalBirthMass Y 0 keep = fun _ => 0 from
      funext (X.ordinaryLocalBirthMass_zero Y hx hy keep),
      Item5OrdinaryTrimAddress.probeMass_zero_rows]
  | succ j =>
    let A := X.ordinaryLocalCarryMass (j + 1) (fun _ => True)
    let B := Y.ordinaryLocalCarryMass (j + 1) (fun _ => True)
    have h (i : Item5OrdinaryRow) : X.ordinaryLocalBirthMass Y (j + 1) keep i ≤ A i + B i := by
      unfold ordinaryLocalBirthMass
      split
      · dsimp only [A, B]
        simp only [ordinaryLocalCarryMass, Nat.succ_ne_zero, not_true_eq_false, or_self, ite_false]
        exact (enorm_sub_le (E := ℂ)).trans_eq (add_comm _ _)
      · exact zero_le
    apply le_antisymm _ zero_le
    refine (Item5OrdinaryTrimAddress.probeMass_mono_rows D F.1 (j + 1) h r).trans_eq ?_
    rw [ordinaryProbeMass_add,
      X.ordinaryLocalCarry_probeMass_taylor_eq_zero hD,
      Y.ordinaryLocalCarry_probeMass_taylor_eq_zero hD, add_zero]

private theorem scaledLocal_sub_norm_le {x y u v : ℂ} {a : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hix : ‖x⁻¹‖ ≤ 2) (hiy : ‖y⁻¹‖ ≤ 2)
    (hv : ‖v‖ ≤ 1) (huv : ‖u - v‖ ≤ a) (hxy : ‖x - y‖ ≤ a) :
    ‖x⁻¹ * u - y⁻¹ * v‖ ≤ 6 * a := by
  have hInv : ‖x⁻¹ - y⁻¹‖ ≤ 4 * a := by
    have h := item5_norm_invPower_sub_le hx hy (by norm_num : (0 : ℝ) ≤ 2) hix hiy 1
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_left hxy (by norm_num))
  have ha : 0 ≤ a := (norm_nonneg _).trans huv
  rw [show x⁻¹ * u - y⁻¹ * v = x⁻¹ * (u - v) + (x⁻¹ - y⁻¹) * v by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  linarith only [mul_le_mul hix huv (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    mul_le_mul hInv hv (norm_nonneg _) (by positivity : 0 ≤ 4 * a)]

/-- The difference of the prepared local sine columns costs the local
and ratio differences once. The finite sampler estimate is applied
at its native outgoing scale, and a rejected empty tag list costs zero. -/
theorem ordinaryLocalBirthMass_sine_probe_le_of_activity (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ b : ℝ, 1 ≤ b →
      ∃ C : ℝ, 0 < C ∧ ∀ (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff)
        (keep : List (Option ℕ) → Prop) (a : ℝ),
        0 ≤ a → (X.history 0).2 = 0 → (Y.history 0).2 = 0 →
        ‖(X.history j).2‖ ≤ 1 / 96 → ‖(Y.history j).2‖ ≤ 1 / 96 →
        ‖(X.history j).1‖ ≤ 1 →
        ‖(Y.history j).1 - (X.history j).1‖ ≤ a →
        ‖(Y.history j).2 - (X.history j).2‖ ≤ a →
        D.sampler.Valid D.shell (j + 1) →
        let t := infraredScale D.shell (j + 1)
        Item5OrdinaryRow.mass (Item5OrdinaryTrimAddress.probeMass D F.1 j
          (X.ordinaryLocalBirthMass Y j keep)) κ b t t ≤
          if keep [] then ENNReal.ofReal (C * a) else 0 := by
  classical
  obtain ⟨cap, hcap, h⟩ := Item5OrdinaryTrimAddress.sine_probeMass_le_of_local_support D hD
  refine ⟨cap, hcap, fun κ hκ hk b hb => ?_⟩
  let s := infraredScale D.shell 0
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨A, hA, hbound⟩ := h κ hκ hk s b hs hb
  obtain ⟨B, hB, hemb⟩ := D.sineEmbed_normAt_le_at_scale hD 0 κ b
  refine ⟨A * (6 * B), by positivity, ?_⟩
  intro X Y j F keep a ha hx₀ hy₀ hx hy hlocal hcd hzd hv t
  let v := X.ordinaryLocalBirthMass Y j keep
  have hzCase (h : v = fun _ => 0) :
      Item5OrdinaryRow.mass (Item5OrdinaryTrimAddress.probeMass D F.1 j v) κ b t t = 0 := by
    simp [h, Item5OrdinaryTrimAddress.probeMass_zero_rows, Item5OrdinaryRow.mass]
  by_cases hk' : keep []
  · rw [ite_eq_left hk']
    by_cases hj : j = 0
    · have hz (r : Item5OrdinaryRow) : v r = 0 := by
        change X.ordinaryLocalBirthMass Y j keep r = 0
        rw [hj]
        exact X.ordinaryLocalBirthMass_zero Y hx₀ hy₀ keep r
      exact (hzCase (funext hz)).le.trans zero_le
    have hsj : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
    have hs₀ : infraredScale D.shell j ≤ s := by
      simpa [s, infraredScale] using infraredScale_le_dStar D.shell j
    have htgap : t ≤ s / 2 := (infraredScale_succ D.shell j).le.trans (by linarith)
    let x := 1 + (X.history j).2
    let y := 1 + (Y.history j).2
    let c := (X.history j).1
    let d := (Y.history j).1
    let scaleRatio := infraredScale D.shell j / s
    let coeff (z : ℂ) (l : JetFlowLocalVector) : JetLocalCoefficients :=
      ⟨fun w => (scaleRatio : ℂ) * (z⁻¹ * l.1 w), fun w a => z⁻¹ * l.2.1 w a, l.2.2⟩
    let l := (coeff y d).add (jetFlowLocalDecode ((-1 : ℂ) • jetFlowLocalEncode (coeff x c)))
    have hprep (Z : Item5PrimitivePrefix D) :=
      sine_prepared_ordinaryLocal_eq_embed_zero hD Z j hj
    have he (Z : Item5PrimitivePrefix D) :
        (Item5CenteredState.localState D).prepared (fun i : Fin (j + 1) => Z.history i.val)
          (Z.source j) [] = (D.embed 0 (coeff (1 + (Z.history j).2) (Z.history j).1)).value :=
      hprep Z
    have hread : v = fun r => ‖r.read (D.embed 0 l)‖ₑ := by
      funext r
      unfold v ordinaryLocalBirthMass
      rw [ite_eq_left hk', he Y, he X]
      unfold l
      rw [D.item4_embed_add, embed_smul]
      simp only [Item5OrdinaryRow.read, JetKernel.add, JetKernel.smul, neg_one_mul, sub_eq_add_neg,
        coeff, x, y, c, d]
    have hix : ‖x⁻¹‖ ≤ 2 := sine_inverse_le_two _ hx
    have hiy : ‖y⁻¹‖ ≤ 2 := sine_inverse_le_two _ hy
    have hx' : x ≠ 0 := by
      have h := (Item5PrescribedExpansion.ratio_norm_bounds hx).1
      exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le h)
    have hy' : y ≠ 0 := by
      have h := (Item5PrescribedExpansion.ratio_norm_bounds hy).1
      exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le h)
    have hn (C : JetFlowLocalVector) (w : Fin 2) : ‖C.1 w‖ ≤ ‖C‖ :=
      (norm_le_pi_norm _ w).trans (norm_fst_le _)
    have hsl (C : JetFlowLocalVector) (w a : Fin 2) : ‖C.2.1 w a‖ ≤ ‖C‖ :=
      (norm_le_pi_norm _ a).trans ((norm_le_pi_norm _ w).trans
        ((norm_fst_le C.2).trans (norm_snd_le _)))
    have hq (C : JetFlowLocalVector) : ‖C.2.2‖ ≤ ‖C‖ :=
      (norm_snd_le C.2).trans (norm_snd_le _)
    have hdy : ‖y - x‖ ≤ a := by simpa only [y, x, add_sub_add_left_eq_sub] using hzd
    have hmag : (l.magnitude : ℝ) ≤ 6 * a := by
      apply l.magnitude_le_of_coefficients_le (6 * a) (by positivity)
      · intro w
        simp only [l, JetLocalCoefficients.add, jetFlowLocalDecode, jetFlowLocalEncode, Prod.smul_fst,
          Prod.smul_snd, Pi.smul_apply, smul_eq_mul, neg_one_mul, coeff]
        rw [← sub_eq_add_neg, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hsj.le hs.le)]
        have hdiff : ‖d.1 w - c.1 w‖ ≤ a := (hn (d - c) w).trans hcd
        have hl := scaledLocal_sub_norm_le hy' hx' hiy hix ((hn c w).trans hlocal) hdiff hdy
        exact (mul_le_mul_of_nonneg_right ((div_le_one hs).mpr hs₀) (norm_nonneg _)).trans
          (by simpa only [one_mul] using hl)
      · intro w i
        simp only [l, JetLocalCoefficients.add, jetFlowLocalDecode, jetFlowLocalEncode, Prod.smul_fst,
          Prod.smul_snd, Pi.smul_apply, smul_eq_mul, neg_one_mul, coeff]
        rw [← sub_eq_add_neg]
        have hdiff : ‖d.2.1 w i - c.2.1 w i‖ ≤ a := (hsl (d - c) w i).trans hcd
        exact scaledLocal_sub_norm_le hy' hx' hiy hix ((hsl c w i).trans hlocal) hdiff hdy
      · simp only [l, JetLocalCoefficients.add, jetFlowLocalDecode, jetFlowLocalEncode,
          Prod.smul_snd, smul_eq_mul, neg_one_mul, coeff]
        rw [← sub_eq_add_neg]
        exact ((hq (d - c)).trans hcd).trans (by linarith)
    have hmass : Item5OrdinaryRow.mass v κ b s s ≤ ENNReal.ofReal (6 * B * a) := by
      rw [hread, Item5OrdinaryRow.mass_read]
      apply (wickJoinedNormAt_le_normAt_of_degree_le_four _ κ b s hs.le ?_).trans
        ((hemb l).trans (ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hmag hB.le])))
      intro n hn a x
      by_contra hne
      rcases (sineEmbed_local_support D hD 0 l n a x hne).2 with hd | ⟨hd, _⟩ <;> omega
    have hsupport (i : Item5OrdinaryRow) (hi : v i ≠ 0) :
        ¬ jetIrrelevantWord i.2.1 ∧ (i.1 = 1 ∨ (i.1 = 3 ∧ ∀ a b, i.2.2.val a = i.2.2.val b)) := by
      have hne : (D.embed 0 l).value (i.1 + 1) i.2.1 i.2.2.val ≠ 0 := by
        intro hzero
        apply hi
        rw [hread]
        exact (congrArg (fun z : ℂ => ‖z‖ₑ) hzero).trans enorm_zero
      obtain ⟨hir, hd | ⟨hd, hx⟩⟩ := sineEmbed_local_support D hD 0 l _ _ _ hne
      · exact ⟨hir, Or.inl (by omega)⟩
      · exact ⟨hir, Or.inr ⟨by omega, hx⟩⟩
    refine (hbound j F.1 hv htgap v hsupport).trans ?_
    have hgap : t / s ≤ 1 := (div_le_one hs).mpr (by linarith)
    calc
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal (6 * B * a) := by
        have hnum : A * (t / s) ≤ A := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hgap hA.le
        exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hnum) _).trans (mul_le_mul_right hmass _)
      _ = _ := by rw [← ENNReal.ofReal_mul hA.le]; congr 1; ring
  · rw [ite_eq_right hk']
    exact le_of_eq (hzCase (funext fun r => by simp [v, ordinaryLocalBirthMass, hk']))

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
