-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneReadoutChecks
import all TiltedIsing.Impl.Reference.GMT17NativePlaneBareKernels
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Bare-coupling powers in a top-shell Wick datum

Before summing spatial labels and insertion orders, each datum carries
an exact monomial in the bare quartic coordinate. Its exponent is the
sum of the half-degrees minus one over the vertices. Vertices of
degree two have zero bare kernel.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators
open Filter Topology

/-- The unit-coordinate bare plane polynomial coefficients, one per
even exterior degree. -/
noncomputable def planeBareUnit : PlaneKernel := planeBare (plaquetteParameter 1)

/-- The power of the bare quartic coordinate at each degree. -/
theorem planeBare_eq_coordinate_pow_mul (a : ℝ) (m : ℕ) (w : Fin (2 * (m + 1)) → Leg) :
    planeBare a m w = (bareCoordinate a : ℂ) ^ m * planeBareUnit m w := by
  have hunit : bareCoordinate (plaquetteParameter 1) = 1 :=
    bareCoordinate_plaquetteParameter (by norm_num)
  cases m with
  | zero => simp [planeBare, planeBareUnit]
  | succ m =>
    cases m with
    | zero =>
      simp only [planeBare, planeBareUnit, planeBareQuarticKernel, hunit,
        plaquetteActivity, Complex.ofReal_one]
      ring
    | succ m =>
      simp only [planeBare, planeBareUnit, planeBareHigherKernel,
        hunit, plaquetteActivity, Complex.ofReal_one]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      have hp : -(bareCoordinate a : ℂ) / 32 =
          (bareCoordinate a : ℂ) * (-1 / 32) := by ring
      rw [hp, mul_pow]
      have hm : m + 3 - 1 = m + 1 + 1 := by omega
      rw [hm]
      ring

/-- The total bare-coupling order associated with a Wick datum. -/
def planeWickBarePower {s m : ℕ} (D : PlaneWickDatum s m) : ℕ :=
  ∑ i, D.degree i

/-- At the top shell the covariance is at zero incoming ratio, so it
introduces no further coupling dependence in the exact Wick summand. -/
theorem planeTopWickTerm_factor (a : ℝ) {s m : ℕ}
    (w : Fin (2 * (m + 1)) → Leg) (D : PlaneWickDatum s m) :
    planeWickTerm (planeCovariance 0 (planeRatio (planeBare a)))
        (planePrepared (planeBare a)) w D =
      (bareCoordinate a : ℂ) ^ planeWickBarePower D *
        planeWickTerm (planeCovariance 0 0) planeBareUnit w D := by
  rw [planeRatio_bare, planePrepared_bare]
  unfold planeWickTerm
  split_ifs
  · simp
  · simp only [planeBare_eq_coordinate_pow_mul, mul_assoc, Finset.prod_mul_distrib]
    rw [Finset.prod_pow_eq_pow_sum]
    unfold planeWickBarePower
    ring

/-- A two-leg bare insertion vanishes before any covariance or
localization calculation. -/
theorem planeBareUnit_wickTerm_zero_of_degree_zero {s m : ℕ}
    (w : Fin (2 * (m + 1)) → Leg) (D : PlaneWickDatum s m) (i : Fin s)
    (hi : D.degree i = 0) :
    planeWickTerm (planeCovariance 0 0) planeBareUnit w D = 0 := by
  classical
  unfold planeWickTerm
  split_ifs
  · rfl
  · have h : ∏ j : Fin s, planeBareUnit (D.degree j) (fun b => planeDatumLeg D w ⟨j, b⟩) *
          ∏ b : Fin (2 * (D.degree j + 1)),
            fermiPhase (planeDatumLeg D w ⟨j, b⟩).2 (planeDatumLeg D w ⟨j, b⟩).1 = 0 := by
      apply Finset.prod_eq_zero (i := i) (Finset.mem_univ i)
      have hu (k : ℕ) (b : Fin (2 * (k + 1)) → Leg) (hk : k = 0) :
          planeBareUnit k b = 0 := by subst k; rfl
      rw [hu _ _ hi, zero_mul]
    rw [h, mul_zero]

/-- Every nonzero grouped top datum has coupling power at least the
number of bare insertions. -/
theorem planeWickBarePower_ge_of_nonzero {s m : ℕ}
    {w : Fin (2 * (m + 1)) → Leg} {D : PlaneWickDatum s m}
    (h : planeWickTerm (planeCovariance 0 0) planeBareUnit w D ≠ 0) :
    s ≤ planeWickBarePower D := by
  classical
  have hdeg (i : Fin s) : 1 ≤ D.degree i :=
    Nat.pos_of_ne_zero (fun hi => h (planeBareUnit_wickTerm_zero_of_degree_zero w D i hi))
  calc
    s = ∑ _ : Fin s, 1 := by simp
    _ ≤ planeWickBarePower D := Finset.sum_le_sum (fun i _ => hdeg i)

/-- At quartic output the only one-insertion datum of bare order one
has an empty fast complement. That term is carried separately. -/
theorem planeBareUnit_quartic_wickTerm_zero_of_degree_one
    (w : Fin 4 → Leg) (D : PlaneWickDatum 1 1) (hdeg : D.degree 0 = 1) :
    planeWickTerm (planeCovariance 0 0) planeBareUnit w D = 0 := by
  classical
  have hcard : Fintype.card (PlaneSlot D.degree) = Fintype.card (Fin 4) := by
    rw [Fintype.card_sigma, Fin.sum_univ_one, Fintype.card_fin, hdeg]
    rfl
  have hs : Function.Surjective D.external :=
    (Fintype.bijective_iff_injective_and_card D.external).2 ⟨D.external.injective, hcard.symm⟩ |>.2
  have hfast : planeInternalSlots D = [] := by
    unfold planeInternalSlots
    apply List.filter_eq_nil_iff.mpr
    intro x _
    simp [hs x]
  simp [planeWickTerm, hfast]

/-- Every nonzero bare monomial in the fast top quartic readout is
at least quadratic in the bare quartic coordinate. -/
theorem planeWickBarePower_quartic_ge_two_of_nonzero {s : ℕ}
    {w : Fin 4 → Leg} {D : PlaneWickDatum (s + 1) 1}
    (h : planeWickTerm (planeCovariance 0 0) planeBareUnit w D ≠ 0) :
    2 ≤ planeWickBarePower D := by
  have hb := planeWickBarePower_ge_of_nonzero h
  cases s with
  | zero =>
    rw [planeWickBarePower, Fin.sum_univ_one] at hb ⊢
    by_contra! hn
    have hd : D.degree 0 = 1 := by omega
    exact h (planeBareUnit_quartic_wickTerm_zero_of_degree_one w D hd)
  | succ s => omega

/-- At order one the fast quadratic receives exactly one bare
plaquette insertion. -/
theorem planeWickBarePower_one_of_nonzero {s m : ℕ}
    {w : Fin (2 * (m + 1)) → Leg} {D : PlaneWickDatum (s + 1) m}
    (h : planeWickTerm (planeCovariance 0 0) planeBareUnit w D ≠ 0)
    (hpower : planeWickBarePower D = 1) :
    s = 0 ∧ ∀ i, D.degree i = 1 := by
  have hb := planeWickBarePower_ge_of_nonzero h
  cases s with
  | zero =>
    rw [planeWickBarePower, Fin.sum_univ_one] at hpower
    refine ⟨rfl, fun i => ?_⟩
    change Fin 1 at i
    simpa only [Subsingleton.elim i (0 : Fin 1)] using hpower
  | succ s => omega

/-- Only the linear sextic and the two-plaquette cumulant can contribute
to the quadratic bare-coupling order of the fast quartic. -/
theorem planeWickBarePower_two_of_nonzero {s m : ℕ}
    {w : Fin (2 * (m + 1)) → Leg} {D : PlaneWickDatum (s + 1) m}
    (h : planeWickTerm (planeCovariance 0 0) planeBareUnit w D ≠ 0)
    (hpower : planeWickBarePower D = 2) :
    (s = 0 ∧ ∀ i, D.degree i = 2) ∨ (s = 1 ∧ ∀ i, D.degree i = 1) := by
  have hb := planeWickBarePower_ge_of_nonzero h
  cases s with
  | zero =>
    rw [planeWickBarePower, Fin.sum_univ_one] at hpower
    refine Or.inl ⟨rfl, fun i => ?_⟩
    change Fin 1 at i
    simpa only [Subsingleton.elim i (0 : Fin 1)] using hpower
  | succ s =>
    cases s with
    | zero =>
      rw [planeWickBarePower, Fin.sum_univ_two] at hpower
      have h₀ : 1 ≤ D.degree 0 := Nat.pos_of_ne_zero
        (fun hdeg => h (planeBareUnit_wickTerm_zero_of_degree_zero w D 0 hdeg))
      have h₁ : 1 ≤ D.degree 1 := Nat.pos_of_ne_zero
        (fun hdeg => h (planeBareUnit_wickTerm_zero_of_degree_zero w D 1 hdeg))
      have hd₀ : D.degree 0 = 1 := by omega
      have hd₁ : D.degree 1 = 1 := by omega
      refine Or.inr ⟨rfl, fun i => ?_⟩
      change Fin 2 at i
      fin_cases i
      · exact hd₀
      · exact hd₁
    | succ s => omega

private theorem indiscrete_part {s : ℕ} (h : (Finset.univ : Finset (Fin s)) ≠ ∅)
    (i : Fin s) :
    (Finpartition.indiscrete h).part i = Finset.univ :=
  (Finpartition.part_eq_iff_mem _ (by simp [Finpartition.indiscrete])).2 (Finset.mem_univ i)

private theorem finOne_partition_eq (P : Finpartition (Finset.univ : Finset (Fin 1))) :
    P = Finpartition.indiscrete (by simp) := by
  classical
  have hs : P.parts.card = 1 := by
    have hle := P.card_parts_le_card
    have hp := Finset.card_pos.mpr (P.parts_nonempty (by simp))
    simp at hle
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hs
  have hsup := P.sup_parts
  rw [ha, Finset.sup_singleton, id_eq] at hsup
  exact Finpartition.ext (by simpa [Finpartition.indiscrete, hsup] using ha)

/-- A single insertion has the full Wick moment as its connected
Pfaffian. -/
theorem planeConnectedPfaffian_one {m : ℕ} (C : Leg → Leg → ℂ)
    (D : PlaneWickDatum 1 m) (w : Fin (2 * (m + 1)) → Leg) :
    planeConnectedPfaffian C D w =
      planePfaffian (fun b c => C (planeDatumLeg D w b) (planeDatumLeg D w c))
        (planeInternalSlots D).length (planeInternalSlots D) := by
  classical
  let P : Finpartition (Finset.univ : Finset (Fin 1)) := Finpartition.indiscrete (by simp)
  have h : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 1)))) = {P} := by
    ext Q
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact finOne_partition_eq Q
  have hp (i : Fin 1) : P.part i = Finset.univ :=
    indiscrete_part Finset.univ_nonempty.ne_empty i
  have hc : P.parts.card = 1 := by simp [P, Finpartition.indiscrete]
  unfold planeConnectedPfaffian
  rw [h, Finset.sum_singleton, hc]
  simp [hp]

private theorem finTwo_partition_eq_or (P : Finpartition (Finset.univ : Finset (Fin 2))) :
    P = Finpartition.indiscrete Finset.univ_nonempty.ne_empty ∨ P = ⊥ := by
  classical
  by_cases h : P.part 0 = P.part 1
  · left
    have ha : P.part 0 = Finset.univ := by
      ext i
      fin_cases i
      · exact iff_of_true (P.mem_part (Finset.mem_univ 0)) (Finset.mem_univ _)
      · rw [h]
        exact iff_of_true (P.mem_part (Finset.mem_univ 1)) (Finset.mem_univ _)
    apply Finpartition.ext
    ext t
    simp only [Finpartition.indiscrete, Finset.mem_singleton]
    constructor
    · intro ht
      obtain ⟨i, _, hi⟩ := P.part_surjOn ht
      fin_cases i
      · exact hi.symm.trans ha
      · exact hi.symm.trans (h.symm.trans ha)
    · rintro rfl
      exact (congrArg (· ∈ P.parts) ha).mp (P.part_mem.mpr (Finset.mem_univ (0 : Fin 2)))
  · right
    have hs (i : Fin 2) : P.part i = {i} := by
      ext j
      rw [Finset.mem_singleton]
      by_cases hij : j = i
      · subst j
        exact iff_of_true (P.mem_part (Finset.mem_univ _)) rfl
      · apply iff_of_false _ hij
        intro hj
        have hp := (P.mem_part_iff_part_eq_part (Finset.mem_univ j) (Finset.mem_univ i)).mp hj
        fin_cases i <;> fin_cases j
        · exact hij rfl
        · exact h hp.symm
        · exact h hp
        · exact hij rfl
    apply Finpartition.ext
    ext t
    rw [Finpartition.mem_bot_iff]
    constructor
    · intro ht
      obtain ⟨i, hi, ht'⟩ := P.part_surjOn ht
      exact ⟨i, hi, (hs i).symm.trans ht'⟩
    · rintro ⟨i, hi, rfl⟩
      exact hs i ▸ P.part_mem.mpr hi

/-- At two insertions the connected Pfaffian is the full moment minus
the Pfaffian with the cross-vertex lines zeroed. Both terms use the
same global fast-slot order. -/
theorem planeConnectedPfaffian_two {m : ℕ} (C : Leg → Leg → ℂ)
    (D : PlaneWickDatum 2 m) (w : Fin (2 * (m + 1)) → Leg) :
    planeConnectedPfaffian C D w =
      planePfaffian (fun b c => C (planeDatumLeg D w b) (planeDatumLeg D w c))
        (planeInternalSlots D).length (planeInternalSlots D) -
      planePfaffian (fun b c => if b.1 = c.1 then
        C (planeDatumLeg D w b) (planeDatumLeg D w c) else 0)
        (planeInternalSlots D).length (planeInternalSlots D) := by
  classical
  let P : Finpartition (Finset.univ : Finset (Fin 2)) :=
    Finpartition.indiscrete Finset.univ_nonempty.ne_empty
  let Q : Finpartition (Finset.univ : Finset (Fin 2)) := ⊥
  have hP : P.parts.card = 1 := by simp [P, Finpartition.indiscrete]
  have hQ : Q.parts.card = 2 := by simp [Q]
  have hneq : P ≠ Q := fun he => by rw [he, hQ] at hP; omega
  have hparts : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 2)))) =
      {P, Q} := by
    ext R
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact finTwo_partition_eq_or R
  have hp (i : Fin 2) : P.part i = Finset.univ :=
    indiscrete_part Finset.univ_nonempty.ne_empty i
  have hq (i : Fin 2) : Q.part i = {i} :=
    (Q.part_eq_iff_mem (Finpartition.mem_bot_iff.mpr ⟨i, Finset.mem_univ _, rfl⟩)).mpr (by simp)
  unfold planeConnectedPfaffian
  rw [hparts, Finset.sum_insert (by simpa using hneq), Finset.sum_singleton, hP, hQ]
  simp [hp, hq, sub_eq_add_neg]

/-- A summable majorant at one positive radius justifies taking the
coefficient of the first possible power in a grouped top-shell sum. -/
theorem planeTopMonomialSum_tendsto_of_majorant {ι : Type*} {F : Filter ℝ}
    {v : ℝ → ℂ} (hv : Tendsto v F (𝓝 0)) (hvne : ∀ᶠ a in F, v a ≠ 0)
    (power : ι → ℕ) (c : ι → ℂ) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hzero : ∀ i, power i < k → c i = 0)
    (hmajor : Summable (fun i => ρ ^ (power i - k) * ‖c i‖)) :
    Tendsto (fun a => (∑' i, v a ^ power i * c i) / v a ^ k) F
      (𝓝 (∑' i, if power i = k then c i else 0)) := by
  let g (a : ℝ) (i : ι) := v a ^ (power i - k) * c i
  have hlim (i : ι) :
      Tendsto (g · i) F (𝓝 (if power i = k then c i else 0)) := by
    rcases lt_trichotomy (power i) k with hl | he | hg
    · simpa only [g, hzero i hl, mul_zero, ite_eq_right hl.ne] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) F (𝓝 0))
    · simpa only [g, he, Nat.sub_self, pow_zero, one_mul, ite_true] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => c i) F (𝓝 (c i)))
    · have hne : power i - k ≠ 0 := Nat.sub_ne_zero_of_lt hg
      simpa only [g, zero_pow hne, zero_mul, ite_eq_right hg.ne'] using
        (hv.pow (power i - k)).mul_const (c i)
  have hbound : ∀ᶠ a in F, ∀ i, ‖g a i‖ ≤ ρ ^ (power i - k) * ‖c i‖ := by
    have hclose := (hv.norm.eventually (gt_mem_nhds (by simpa using hρ))).mono
      (fun _ h => le_of_lt h)
    filter_upwards [hclose] with a ha i
    simp only [g, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha _) (norm_nonneg _)
  refine (tendsto_tsum_of_dominated_convergence hmajor hlim hbound).congr' ?_
  filter_upwards [hvne] with a ha
  rw [div_eq_mul_inv, ← tsum_mul_right]
  apply tsum_congr
  intro i
  by_cases hi : power i < k
  · simp [g, hzero i hi]
  · have he : power i = (power i - k) + k := by omega
    have hp : v a ^ power i = v a ^ (power i - k) * v a ^ k := by
      rw [← pow_add, ← he]
    dsimp only [g]
    rw [hp]
    field_simp [ha]

end TiltedIsing.Impl.Reference.GMT17Native
