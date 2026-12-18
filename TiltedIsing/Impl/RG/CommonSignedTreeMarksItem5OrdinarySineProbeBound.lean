-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySineColumnGap
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTaylorCarry

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTaylorCarry
import TiltedIsing.Impl.RG.JetKernelGeneralTrimSectors
import Mathlib.Tactic

/-! # Separate ordinary sine sampler columns at a fixed reference scale -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5OrdinaryRow

private theorem basis_support_of_pred (p : Fin 2 → ℝ × ℝ) (i : Item5OrdinaryRow)
    (P : {n : ℕ} → (Fin n → JetLeg) → Prop)
    (hperm : ∀ n (a : Fin n → JetLeg) (π : Equiv.Perm (Fin n)), P (a ∘ π) ↔ P a)
    (hi : P i.2.1) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) (ha : ¬ P a) :
    (i.basis p).value n a x = 0 := by
  classical
  apply JetKernel.ofRelative_support_pred p _ P hperm _ n a x ha
  intro k l z hl
  change (if (⟨k, (l, z)⟩ : Item5OrdinaryRow) = i then (1 : ℂ) else 0) = 0
  have hne : (⟨k, (l, z)⟩ : Item5OrdinaryRow) ≠ i := by
    intro h
    exact hl (Eq.mpr (congrArg (fun r : Item5OrdinaryRow => P r.2.1) h) hi)
  exact ite_eq_right hne

private theorem basis_retainIrrelevant_eq_zero_of_relevant
    (p : Fin 2 → ℝ × ℝ) (i : Item5OrdinaryRow) (hi : ¬ jetIrrelevantWord i.2.1) :
    (i.basis p).retainIrrelevant = JetKernel.zero p := by
  classical
  apply JetKernel.ext_value
  funext n a x
  by_cases ha : jetIrrelevantWord a
  · have h := i.basis_support_of_pred p (fun l => ¬ jetIrrelevantWord l)
      (fun _ l π => not_congr (jetIrrelevantWord_comp l π)) hi n a x (not_not_intro ha)
    simp only [JetKernel.retainIrrelevant, ha, ite_true, h, JetKernel.zero]
  · simp only [JetKernel.retainIrrelevant, ha, ite_false, JetKernel.zero]

private theorem basis_degree_support (p : Fin 2 → ℝ × ℝ) (i : Item5OrdinaryRow)
    (n : ℕ) (hn : n ≠ i.1 + 1) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    (i.basis p).value n a x = 0 :=
  i.basis_support_of_pred p (fun {d} _ => d = i.1 + 1) (fun _ _ _ => Iff.rfl) rfl n a x hn

private theorem basis_normAt_le_weight_of_low (p : Fin 2 → ℝ × ℝ) (i : Item5OrdinaryRow)
    (hd : 1 ≤ i.1) (hl : i.1 + 1 ≤ 4) (κ b s : ℝ) (hs : 0 ≤ s) :
    (i.basis p).normAt κ b s ≤ i.weight κ b s s := by
  classical
  obtain ⟨n, a, x⟩ := i
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hd).elim
  | succ n =>
    let i : Item5OrdinaryRow := ⟨n + 1, a, x⟩
    let f (k : ℕ) (l : Fin (k + 1) → JetLeg) (y : RGAnchoredPositionTuple k) : ℂ :=
      if (⟨k, (l, y)⟩ : Item5OrdinaryRow) = i then 1 else 0
    change (JetKernel.ofRelative p f).normAt κ b s ≤ i.weight κ b s s
    refine (JetKernel.ofRelative_normAt_le p f κ b s).trans ?_
    have hz (j : ℕ) (hj : j ≠ n) : jetRelativeMass f κ s (j + 1) = 0 := by
      have hf (l : Fin (j + 1 + 1) → JetLeg) (y : RGAnchoredPositionTuple (j + 1)) :
          f (j + 1) l y = 0 := ite_eq_right fun he => hj (Nat.succ.inj (congrArg Sigma.fst he))
      simp only [jetRelativeMass, hf, enorm_zero, zero_mul, tsum_zero]
    rw [tsum_eq_single n (fun j hj => by rw [hz j hj, mul_zero, mul_zero])]
    have hf : jetRelativeMass f κ s (n + 1) =
        ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s x.val) := by
      unfold jetRelativeMass
      rw [tsum_eq_single a]
      · rw [tsum_eq_single x]
        · simp [f, i]
        · intro y hy
          simp [f, i, hy]
      · intro l hl
        simp [f, i, hl]
    rw [hf]
    unfold weight
    rw [wickSpatialLength_sites_eq_of_degree_le_four hl s hs]
    simp only [jetPositionWeight, i, Nat.cast_add, Nat.cast_one, mul_assoc]
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]

private theorem sine_onsiteQuartic_correction_eq_zero (D : KernelChart) (hD : D.loc = .sine)
    (j : ℕ) (hv : D.sampler.Valid D.shell (j + 1)) (κ b : ℝ)
    (hκ : 0 < κ) (hb : 1 ≤ b) (i : Item5OrdinaryRow) (hd : i.1 = 3)
    (hi : ¬ jetIrrelevantWord i.2.1) (hx : ∀ a b, i.2.2.val a = i.2.2.val b) :
    i.correction D j = JetKernel.zero D.p := by
  let sampler : JetSamplingKernel := D.sampler
  let K := i.basis D.p
  let t := infraredScale D.shell (j + 1)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hK : K.FiniteAt κ b t :=
    (i.basis_normAt_le_weight_of_low D.p (by omega) (by omega) κ b t ht.le).trans_lt
      (i.weight_lt_top ..)
  have hir := i.basis_retainIrrelevant_eq_zero_of_relevant D.p hi
  have htrim : K.trim D.shell (j + 1) = JetKernel.zero D.p := by
    unfold JetKernel.trim
    rw [hir, JetKernel.ofRelative_eq_zero D.p _
      ((ordinaryBasis_isOnsite D.p i hx).trimRelativeCoefficients_eq_zero D.shell (j + 1))]
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.add, JetKernel.zero]
  have hslope : (K.localReadout t).slope = 0 := by
    funext w a
    have hz (q : ℝ) : K.symbol 1 (jetQuadraticLabels w) (fun _ => q • jetMomentumBasis a) = 0 := by
      have h (l : Fin 2 → JetLeg) (x : Fin 2 → Pt) : K.value 2 l x = 0 :=
        i.basis_degree_support D.p 2 (by omega) l x
      simp [JetKernel.symbol, h]
    change deriv (fun q : ℝ => K.symbol 1 (jetQuadraticLabels w)
      (fun _ => q • jetMomentumBasis a)) 0 = 0
    rw [funext hz, deriv_const]
  unfold correction
  rw [D.sineRem_eq_trim_sub_sineSlopes hD (j + 1) K hκ hb hK hv, htrim, hir, hslope]
  have hzero : (JetKernel.finSum (fun wa : Fin 2 × Fin 2 =>
      (sineSlope D.p wa.1 wa.2).smul ((0 : Fin 2 → Fin 2 → ℂ) wa.1 wa.2))) =
      JetKernel.zero D.p := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.finSum, JetKernel.smul, JetKernel.zero]
  rw [hzero, (show (JetKernel.zero D.p).IsIrrelevant from
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩).trim_eq]
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.smul, JetKernel.add, JetKernel.zero]

end Item5OrdinaryRow

open Item5OrdinaryRow in
/-- A local mass supported on relevant quadratics and onsite relevant
quartics is transported at a fixed reference scale through every
selected original sine sampler column. -/
theorem Item5OrdinaryTrimAddress.sine_probeMass_le_of_local_support
    (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ s b : ℝ, 0 < s → 1 ≤ b →
      ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (F : Item5JointWindow),
        D.sampler.Valid D.shell (j + 1) → infraredScale D.shell (j + 1) ≤ s / 2 →
        ∀ A : Item5OrdinaryRow → ENNReal,
          (∀ i, A i ≠ 0 → ¬ jetIrrelevantWord i.2.1 ∧
            (i.1 = 1 ∨ (i.1 = 3 ∧ ∀ a b, i.2.2.val a = i.2.2.val b))) →
          let t := infraredScale D.shell (j + 1)
          mass (Item5OrdinaryTrimAddress.probeMass D F j A) κ b t t ≤
            ENNReal.ofReal (C * (t / s)) * mass A κ b s s := by
  classical
  obtain ⟨cap, hcap, h⟩ := D.sineCorrection_quadratic_joinedNormAt_gap_le_of_support hD
  refine ⟨cap, hcap, fun κ hκ hc s b hs hb => ?_⟩
  obtain ⟨C, hC, h⟩ := h κ hκ hc s b hs hb
  refine ⟨C, hC, ?_⟩
  intro j F hv htgap A hA t
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have he (r : Item5OrdinaryRow) :
      Item5OrdinaryTrimAddress.probeMass D F j A r =
        ∑ i ∈ Item5OrdinaryRow.window F j, ‖r.read (i.correction D j)‖ₑ * A i := by
    rw [Item5OrdinaryTrimAddress.probeMass_eq]
    by_cases hr : jetIrrelevantWord r.2.1
    · have hzero : A r = 0 := by_contra fun hn => (hA r hn).1 hr
      rw [ite_eq_left hr, hzero, zero_add]
    · rw [ite_eq_right hr, zero_add]
  rw [funext he, mass_sum]
  simp_rw [mul_comm _ (A _), mass_mul, mass_read]
  calc
    _ ≤ ∑ i ∈ Item5OrdinaryRow.window F j, ENNReal.ofReal (C * (t / s)) *
        (if i.1 = 0 then 0 else i.weight κ b s s * A i) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hzero : A i = 0
        · simp [hzero]
        obtain ⟨hir, hq | ⟨hq, hsite⟩⟩ := hA i hzero
        · let K := i.basis D.p
          have hB (u : ℝ) (hu : 0 < u) : K.normAt κ b u ≤ i.weight κ b u u :=
            i.basis_normAt_le_weight_of_low D.p (by omega) (by omega) κ b u hu.le
          have hK (u : ℝ) (hu : 0 < u) : K.FiniteAt κ b u := (hB u hu).trans_lt (i.weight_lt_top ..)
          have hret := i.basis_retainIrrelevant_eq_zero_of_relevant D.p hir
          have hc : i.correction D j = D.rem (j + 1) K := by
            unfold correction
            rw [hret]
            apply JetKernel.ext_value
            funext n a x
            simp [JetKernel.add, JetKernel.smul, JetKernel.zero, K]
          have hdeg n (hn : n ≠ 2) a x : K.value n a x = 0 :=
            i.basis_degree_support D.p n (by omega) a x
          rw [ite_eq_right (show i.1 ≠ 0 by omega), hc]
          refine (mul_le_mul_right ((h _ hv htgap K (hK s hs) (hK t ht) hret hdeg).trans
            (mul_le_mul_right (hB s hs) _)) _).trans_eq ?_
          ac_rfl
        · rw [sine_onsiteQuartic_correction_eq_zero D hD j hv κ b hκ hb i hq hir hsite]
          simp [wickJoinedNormAt, JetKernel.zero]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_right (ENNReal.sum_le_tsum _) _

end TiltedIsing.Impl.RG.Packet3
