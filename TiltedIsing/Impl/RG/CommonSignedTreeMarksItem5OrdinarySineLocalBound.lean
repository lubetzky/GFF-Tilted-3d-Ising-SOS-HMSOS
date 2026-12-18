-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySineProbeBound
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MixedBudgets

import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryAddresses
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryReadout
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SuffixLinear
import TiltedIsing.Impl.RG.JetKernelReadoutBound
import Mathlib.Tactic

/-! # The prescribed ordinary local contribution on the original sine cutoff -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem onsite_order_zero_support {p d} (hd : 2 ≤ d) (he : Even d)
    (a : Fin d → JetLeg) (ha : InfraredBalancedLabels fun i => (a i).1)
    (hm : jetWordMomentum p a = 0)
    (ha₀ : jetWordOrder a = 0) (c : ℂ) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (h : (JetKernel.onsite p d hd he a ha hm c).value n l x ≠ 0) :
    n = d ∧ jetWordOrder l = 0 ∧ ∀ i j, x i = x j := by
  classical
  have hn : n = d := by
    by_contra hn
    exact h (by simp [JetKernel.onsite, hn])
  subst n
  rw [JetKernel.onsite_value] at h
  by_cases hx : ∀ i j, x i = x j
  · rw [ite_eq_left hx] at h
    have hn : jetWordDelta a l ≠ 0 := fun hh => h (by rw [hh, mul_zero])
    obtain ⟨π, hπ⟩ := jetWordDelta_nonzero a l hn
    exact ⟨rfl, by rw [← jetWordOrder_comp l π, hπ, ha₀], hx⟩
  · exact (h (ite_eq_right hx)).elim

private theorem sineEmbed_local_support (D : KernelChart) (hD : D.loc = .sine)
    (k : ℕ) (c : JetLocalCoefficients) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (hv : (D.embed k c).value n l x ≠ 0) :
    ¬ jetIrrelevantWord l ∧ (n = 2 ∨ (n = 4 ∧ ∀ i j, x i = x j)) := by
  classical
  let s := infraredScale D.shell k
  let M (w : Fin 2) := jetLocalQuadratic D.p w JetMultiIndex.zero ((s : ℂ) * c.nu w)
  let Q := jetLocalQuartic D.p c.quartic
  have hval : (D.embed k c).value n l x =
      (∑ w, (M w).value n l x) + Q.value n l x +
        ∑ wa : Fin 2 × Fin 2, c.slope wa.1 wa.2 * (sineSlope D.p wa.1 wa.2).value n l x := by
    simp [KernelChart.embed, hD, JetKernel.localize, JetKernel.add, JetKernel.finSum,
      JetKernel.smul, jetLocalQuadratic, JetKernel.onsite, M, Q, s]
  have hmass w (hm : (M w).value n l x ≠ 0) : n = 2 ∧ jetWordOrder l = 0 := by
    have he := onsite_order_zero_support _ _ (jetQuadraticWord w JetMultiIndex.zero) _ _
      (by simp [jetWordOrder, jetQuadraticWord, JetMultiIndex.zero, JetMultiIndex.order])
      _ n l x hm
    exact ⟨he.1, he.2.1⟩
  have hquartic (hq : Q.value n l x ≠ 0) :
      n = 4 ∧ jetWordOrder l = 0 ∧ ∀ i j, x i = x j :=
    onsite_order_zero_support _ _ jetQuarticWord _ _
      (by simp [jetWordOrder, jetQuarticWord, JetMultiIndex.zero, JetMultiIndex.order]) _ n l x hq
  have hslope (wa : Fin 2 × Fin 2) (hh : (sineSlope D.p wa.1 wa.2).value n l x ≠ 0) :
      n = 2 ∧ jetWordOrder l = 0 := by
    have hn : n = 2 := by
      by_contra hn
      exact hh (sineSlope_value_eq_zero_of_ne_two _ _ _ hn l x)
    subst n
    have hp : ∃ π : Equiv.Perm (Fin 2), l ∘ π = jetQuadraticWord wa.1 JetMultiIndex.zero := by
      by_contra hz
      exact hh (sineSlope_value_eq_zero_of_no_perm _ _ _ l x (fun π hπ => hz ⟨π, hπ⟩))
    obtain ⟨π, hπ⟩ := hp
    exact ⟨rfl, by rw [← jetWordOrder_comp l π, hπ]; simp
      [jetWordOrder, jetQuadraticWord, JetMultiIndex.zero, JetMultiIndex.order]⟩
  have hq2 (hn : n = 2) (ho : jetWordOrder l = 0) :
      ¬ jetIrrelevantWord l ∧ (n = 2 ∨ (n = 4 ∧ ∀ i j, x i = x j)) :=
    ⟨fun hi => by have := hi.2.1 hn; omega, Or.inl hn⟩
  by_cases hq : Q.value n l x = 0
  · by_cases hM : ∃ w, (M w).value n l x ≠ 0
    · obtain ⟨w, hw⟩ := hM
      exact hq2 (hmass w hw).1 (hmass w hw).2
    · have hS : ∃ wa : Fin 2 × Fin 2, (sineSlope D.p wa.1 wa.2).value n l x ≠ 0 := by
        by_contra hz
        apply hv
        have hm : ∀ w, (M w).value n l x = 0 := fun w => by_contra fun h => hM ⟨w, h⟩
        have hh : ∀ wa : Fin 2 × Fin 2, (sineSlope D.p wa.1 wa.2).value n l x = 0 :=
          fun wa => by_contra fun h => hz ⟨wa, h⟩
        simp [hval, hm, hq, hh]
      obtain ⟨wa, hwa⟩ := hS
      exact hq2 (hslope wa hwa).1 (hslope wa hwa).2
  · obtain ⟨hn, ho, hx⟩ := hquartic hq
    exact ⟨fun hi => by have := hi.2.2 hn; omega, Or.inr ⟨hn, hx⟩⟩

private theorem sine_prepared_ordinaryLocal_eq_embed_zero
    {D : KernelChart} (hD : D.loc = .sine) (X : Item5PrimitivePrefix D) (j : ℕ) (hj : j ≠ 0) :
    let s := infraredScale D.shell 0
    let c := (X.history j).1
    let ζ := 1 + (X.history j).2
    (Item5CenteredState.localState D).prepared (fun i : Fin (j + 1) => X.history i.val)
      (X.source j) [] =
      (D.embed 0 ⟨fun w => (↑(infraredScale D.shell j / s) : ℂ) * (ζ⁻¹ * c.1 w),
        fun w a => ζ⁻¹ * c.2.1 w a, c.2.2⟩).value := by
  intro s c ζ
  let H : Hist j := fun i => X.history i.val
  let L : JetLocalCoefficients := ⟨c.1, c.2.1, 0⟩
  have hsub :
      (((D.oldLocal H).add (JetKernel.zero D.p)).add ((D.kin j (KernelChart.z H)).smul (-1))) =
        D.embed j L := by
    unfold KernelChart.oldLocal
    apply JetKernel.ext_value
    funext n l x
    simp [JetKernel.add, JetKernel.smul, JetKernel.zero, c, H, L]
  simp only [Item5CenteredState.prepared, Item5CenteredState.ordinaryInput,
    ite_eq_right hj, Item5CenteredState.localState, KernelChart.sourceInput]
  change (D.input H ((D.oldLocal H).add (JetKernel.zero D.p))).value = _
  simp only [KernelChart.input, hsub, hj, ite_false]
  change (((D.embed j L).normalize ζ).add (jetLocalQuartic D.p c.2.2)).value = _
  rw [D.sineEmbed_normalize_shift hD j 0 L ζ, sineQuartic_eq_embed D hD 0,
    ← D.item4_embed_add]
  congr 2 <;> simp [L, s, JetLocalCoefficients.add]

/-- The actual prescribed sine local on a positive shell is bounded by
its local-vector activity on the original cutoff. This estimate is
uniform in the visited shell and uses the reference scale only for the
norm estimate on the separated columns. -/
theorem Item5PrimitivePrefix.ordinaryLocalCarry_sine_probeMass_le_of_activity
    {D : KernelChart} (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ b : ℝ, 1 ≤ b →
      ∃ C : ℝ, 0 < C ∧ ∀ (X : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff)
        (keep : List (Option ℕ) → Prop) (q : ℝ),
        0 ≤ q → ‖(X.history j).2‖ ≤ 1 / 96 →
        (keep [some j] → ‖(X.history j).1‖ ≤ q) →
        D.sampler.Valid D.shell (j + 1) →
        let t := infraredScale D.shell (j + 1)
        Item5OrdinaryRow.mass (Item5OrdinaryTrimAddress.probeMass D F.1 j
          (X.ordinaryLocalCarryMass j keep)) κ b t t ≤ ENNReal.ofReal (C * q) := by
  classical
  obtain ⟨cap, hcap, h⟩ := Item5OrdinaryTrimAddress.sine_probeMass_le_of_local_support D hD
  refine ⟨cap, hcap, fun κ hκ hk b hb => ?_⟩
  let s := infraredScale D.shell 0
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨A, hA, hbound⟩ := h κ hκ hk s b hs hb
  obtain ⟨B, hB, hemb⟩ := D.sineEmbed_normAt_le_at_scale hD 0 κ b
  refine ⟨A * (2 * B), by positivity, ?_⟩
  intro X j F keep q hq hz hact hv t
  let v := X.ordinaryLocalCarryMass j keep
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hsj : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hs₀ : infraredScale D.shell j ≤ s := by
    simpa [s, infraredScale] using infraredScale_le_dStar D.shell j
  have htgap : t ≤ s / 2 := (infraredScale_succ D.shell j).le.trans (by linarith)
  by_cases hj : j = 0 ∨ ¬ keep [some j]
  · have hvzero : v = fun _ => 0 := by
      funext r
      simp [v, Item5PrimitivePrefix.ordinaryLocalCarryMass, hj]
    change Item5OrdinaryRow.mass (Item5OrdinaryTrimAddress.probeMass D F.1 j v) κ b t t ≤ _
    rw [hvzero]
    simp [Item5OrdinaryTrimAddress.probeMass_eq, Item5OrdinaryRow.mass]
  push Not at hj
  let c := (X.history j).1
  let ζ := 1 + (X.history j).2
  let l : JetLocalCoefficients :=
    ⟨fun w => (↑(infraredScale D.shell j / s) : ℂ) * (ζ⁻¹ * c.1 w),
      fun w a => ζ⁻¹ * c.2.1 w a, c.2.2⟩
  have hv' : v = fun r => ‖r.read (D.embed 0 l)‖ₑ := by
    funext r
    unfold v Item5PrimitivePrefix.ordinaryLocalCarryMass
    rw [ite_eq_right (not_or.mpr ⟨hj.1, not_not_intro hj.2⟩)]
    have he := sine_prepared_ordinaryLocal_eq_embed_zero hD X j hj.1
    change _ = ‖r.read (D.embed 0 l)‖ₑ
    rw [he]
    rfl
  have hinv : ‖ζ⁻¹‖ ≤ 2 := sine_inverse_le_two _ hz
  have hlocal : ‖c‖ ≤ q := hact hj.2
  have hcomp (w a : Fin 2) : ‖c.2.1 w a‖ ≤ q :=
    (norm_le_pi_norm _ a).trans ((norm_le_pi_norm _ w).trans
      ((norm_fst_le c.2).trans ((norm_snd_le c).trans hlocal)))
  have hmag : (l.magnitude : ℝ) ≤ 2 * q := by
    apply l.magnitude_le_of_coefficients_le (2 * q) (by positivity)
    · intro w
      change ‖(↑(infraredScale D.shell j / s) : ℂ) * (ζ⁻¹ * c.1 w)‖ ≤ _
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hsj.le hs.le)]
      have hc : ‖c.1 w‖ ≤ q := (norm_le_pi_norm _ w).trans ((norm_fst_le c).trans hlocal)
      exact (mul_le_mul_of_nonneg_right ((div_le_one hs).mpr hs₀) (by positivity)).trans
        (by simpa only [one_mul] using mul_le_mul hinv hc (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2))
    · intro w a
      change ‖ζ⁻¹ * c.2.1 w a‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul hinv (hcomp w a) (norm_nonneg _) (by norm_num)
    · exact ((norm_snd_le c.2).trans ((norm_snd_le c).trans hlocal)).trans (by linarith)
  have hmass : Item5OrdinaryRow.mass v κ b s s ≤ ENNReal.ofReal (2 * B * q) := by
    rw [hv', Item5OrdinaryRow.mass_read]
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
      rw [hv']
      exact (congrArg (fun z : ℂ => ‖z‖ₑ) hzero).trans enorm_zero
    obtain ⟨hir, hd | ⟨hd, hx⟩⟩ := sineEmbed_local_support D hD 0 l _ _ _ hne
    · exact ⟨hir, Or.inl (by omega)⟩
    · exact ⟨hir, Or.inr ⟨by omega, hx⟩⟩
  refine (hbound j F.1 hv htgap v hsupport).trans ?_
  have hgap : t / s ≤ 1 := (div_le_one hs).mpr (by linarith)
  calc
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (2 * B * q) := by
      have hnum : A * (t / s) ≤ A := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hgap hA.le
      exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hnum) _).trans (mul_le_mul_right hmass _)
    _ = _ := by rw [← ENNReal.ofReal_mul hA.le]; congr 1; ring

end TiltedIsing.Impl.RG.Packet3
