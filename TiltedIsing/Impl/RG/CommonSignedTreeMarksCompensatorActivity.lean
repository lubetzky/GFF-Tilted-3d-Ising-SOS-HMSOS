-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlacement
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksRootedReserve
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
import TiltedIsing.Impl.RG.JetKernelExteriorMass
import TiltedIsing.Impl.RG.JetKernelLocalSupport
import Mathlib.Tactic

/-! # The rooted activity of the outer compensating jet -/

public section

namespace TiltedIsing.Impl.RG.P188

open Lozenge Packet3
open scoped BigOperators ENNReal

private theorem onsiteValue_norm_le
    (p : Fin 2 → ℝ × ℝ) (k : ℕ) (hk : 2 ≤ k) (he : Even k)
    (b : Fin k → JetLeg) (hb : InfraredBalancedLabels (fun i => (b i).1))
    (hm : jetWordMomentum p b = 0) (v : ℂ)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    ‖(JetKernel.onsite p k hk he b hb hm v).value n a x‖ ≤ ‖v‖ * n.factorial := by
  classical
  by_cases hn : n = k
  · subst n
    simp only [JetKernel.onsite, dite_true, Fin.cast_refl, Function.comp_id]
    split_ifs
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((jetWordDelta_norm_le b a).trans ?_) (norm_nonneg _)
      calc
        _ ≤ ∑ _π : Equiv.Perm (Fin k), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = _ := by simp [Fintype.card_perm]
    · simpa using (mul_nonneg (norm_nonneg v) (Nat.cast_nonneg k.factorial))
  · simpa [JetKernel.onsite, hn] using
      (mul_nonneg (norm_nonneg v) (Nat.cast_nonneg n.factorial))

private theorem compensatorValue_norm_le
    (p : Fin 2 → ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) (y : PhysicalChartParameter)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    ‖(JetKernel.localize p s (coefficientRgCompensatingJet y)).value n a x‖ ≤
      ((2 * s + 4) * ‖y‖) * n.factorial := by
  classical
  let J := coefficientRgCompensatingJet y
  have hnu (w : Fin 2) : ‖J.nu w‖ ≤ ‖y‖ := by
    fin_cases w <;> simp [J, coefficientRgCompensatingJet, Prod.norm_def]
  have hv (w i : Fin 2) : ‖J.slope w i‖ ≤ ‖y‖ := by
    fin_cases w <;> fin_cases i <;>
      simp [J, coefficientRgCompensatingJet, Prod.norm_def]
  have hq (w : Fin 2) :
      ‖(jetLocalQuadratic p w JetMultiIndex.zero ((s : ℂ) * J.nu w)).value n a x‖ ≤
        (s * ‖y‖) * n.factorial := by
    refine (onsiteValue_norm_le _ _ _ _ _ _ _ _ _ _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hnu w) hs) (by positivity)
  have hsl (wi : Fin 2 × Fin 2) :
      ‖(jetLocalQuadratic p wi.1 (JetMultiIndex.unit wi.2)
        (Complex.I * J.slope wi.1 wi.2)).value n a x‖ ≤ ‖y‖ * n.factorial := by
    refine (onsiteValue_norm_le _ _ _ _ _ _ _ _ _ _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    exact mul_le_mul_of_nonneg_right (hv _ _) (by positivity)
  change ‖((∑ w : Fin 2, (jetLocalQuadratic p w JetMultiIndex.zero ((s : ℂ) * J.nu w)).value n a x) +
    ∑ wi : Fin 2 × Fin 2, (jetLocalQuadratic p wi.1 (JetMultiIndex.unit wi.2)
      (Complex.I * J.slope wi.1 wi.2)).value n a x) +
    (jetLocalQuartic p 0).value n a x‖ ≤ _
  have hz : (jetLocalQuartic p 0).value n a x = 0 := by
    simp [jetLocalQuartic, JetKernel.onsite]
  rw [hz, add_zero]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => hq w))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun wi _ => hsl wi))).trans_eq ?_
  simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod]
  ring

private theorem anchoredTreeLength_le_card_of_onsite
    (S : Finset FieldOccurrence) (hS : S.Nonempty) (h : ∀ v ∈ S, ∀ w ∈ S, v.2 = w.2) :
    anchoredTreeLength S ≤ S.card := by
  classical
  obtain ⟨G, hG, hmin, _⟩ := anchoredTreeLength_attains_minimum S hS
  have hedge (e : Sym2 {v // v ∈ S}) : supportTreeEdgeCost e = 1 := by
    induction e using Sym2.ind with
    | h v w =>
      have he := h v.val v.property w.val w.property
      change occurrenceEdgeCost v.val w.val = 1
      simp [occurrenceEdgeCost, he]
  rw [hmin]
  simp only [supportTreeCost, hedge, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (show G.edgeFinset.card ≤ S.card by
    have hcard := hG.card_edgeFinset
    rw [Fintype.card_coe] at hcard
    omega)

/-- The unscaled compensator activity at a fixed physical root.
Its on-site support forces one spatial placement for each jet word. -/
theorem rootedCompensatorMass_le
    (p : Fin 2 → ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) (y : PhysicalChartParameter)
    (a c : Pos) (u : ℝ) (hu : 0 ≤ u) (root : FieldOccurrence) :
    (∑' (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt),
      let S := Finset.univ.image fun j => (correctionSite (l j, x j)).1
      if root ∈ S then
        ENNReal.ofReal (‖(JetKernel.localize p s (coefficientRgCompensatingJet y)).value n l x‖ *
          (c.val^n / n.factorial) * Real.exp (a.val * anchoredTreeLength S)) *
          rootedTreeExpWeight (ENNReal.ofReal u) S
      else 0) ≤
      ENNReal.ofReal (((∑ n ∈ Finset.range 5,
        ((Fintype.card JetLeg : ℝ) * c.val)^n) *
        Real.exp (4 * (a.val + u)) * (2 * s + 4)) * ‖y‖) := by
  classical
  have hc : 0 < c.val := c.property
  let J := JetKernel.localize p s (coefficientRgCompensatingJet y)
  let B (n : ℕ) : ℝ := c.val^n * Real.exp (4 * (a.val + u)) * (2 * s + 4) * ‖y‖
  let term (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) : ℝ≥0∞ :=
    let S := Finset.univ.image fun j => (correctionSite (l j, x j)).1
    if root ∈ S then
      ENNReal.ofReal (‖J.value n l x‖ * (c.val^n / n.factorial) *
        Real.exp (a.val * anchoredTreeLength S)) * rootedTreeExpWeight (ENNReal.ofReal u) S
    else 0
  have hsupport (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt)
      (ht : term n l x ≠ 0) :
      n ≤ 4 ∧ x = (fun _ => -root.2) := by
    have hr : root ∈ Finset.univ.image (fun j => (correctionSite (l j, x j)).1) := by
      by_contra hh
      exact ht (if_neg hh)
    have hJ : J.value n l x ≠ 0 := by
      intro hh
      apply ht
      simp [term, hh]
    have hx : ∀ i j, x i = x j := by
      by_contra hh
      exact hJ (JetKernel.localize_isOnsite p s _ n l x hh)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hr
    refine ⟨(JetKernel.localize_degree_jets p s _ n l x hJ).1, funext fun j => ?_⟩
    have hi' : -x i = root.2 := congrArg Prod.snd hi
    rw [hx j i, ← hi', neg_neg]
  change (∑' n, ∑' l, ∑' x, term n l x) ≤ _
  rw [tsum_eq_sum (s := Finset.range 5)]
  · calc
      _ ≤ ∑ n ∈ Finset.range 5, ∑ _l : Fin n → JetLeg, ENNReal.ofReal (B n) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [tsum_fintype]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [tsum_eq_single (fun _ => -root.2) fun x hx => by
          by_contra ht
          exact hx (hsupport n l x ht).2]
        let S := Finset.univ.image (fun j => (correctionSite (l j, -root.2)).1)
        change (if root ∈ S then
          ENNReal.ofReal (‖J.value n l (fun _ => -root.2)‖ * (c.val^n / n.factorial) *
            Real.exp (a.val * anchoredTreeLength S)) * rootedTreeExpWeight (ENNReal.ofReal u) S
          else 0) ≤ _
        split_ifs with hr
        · have hcard : (S.card : ℝ) ≤ 4 := by
            have h := (Finset.card_image_le : S.card ≤ (Finset.univ : Finset (Fin n)).card)
            simp only [Finset.card_univ, Fintype.card_fin] at h
            exact_mod_cast h.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
          have hlen := anchoredTreeLength_le_card_of_onsite S ⟨root, hr⟩
            (fun v hv w hw => by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
              rfl)
          rw [firstTreeExpWeight_ofReal u hu, ← ENNReal.ofReal_mul (by positivity :
            0 ≤ ‖J.value n l (fun _ => -root.2)‖ * (c.val^n / n.factorial) *
              Real.exp (a.val * anchoredTreeLength S))]
          apply ENNReal.ofReal_le_ofReal
          rw [mul_assoc (_ * _), ← Real.exp_add]
          have he : a.val * anchoredTreeLength S + u * S.card ≤ 4 * (a.val + u) := by
            nlinarith [mul_le_mul_of_nonneg_left (hlen.trans hcard) a.property.le,
              mul_le_mul_of_nonneg_left hcard hu]
          refine (mul_le_mul (mul_le_mul_of_nonneg_right
            (compensatorValue_norm_le p hs y n l _) (by positivity))
            (Real.exp_le_exp.mpr he) (Real.exp_nonneg _) (by positivity)).trans_eq ?_
          have hn' : (n.factorial : ℝ) ≠ 0 := by positivity
          dsimp only [B]
          field_simp
        · exact bot_le
      _ = _ := by
        have hB (n : ℕ) : 0 ≤ B n := by dsimp [B]; positivity
        have hi (n : ℕ) : (∑ _l : Fin n → JetLeg, ENNReal.ofReal (B n)) =
            ENNReal.ofReal (∑ _l : Fin n → JetLeg, B n) :=
          (ENNReal.ofReal_sum_of_nonneg (fun (_ : Fin n → JetLeg) _ => hB n)).symm
        simp_rw [hi]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ =>
          Finset.sum_nonneg fun (_ : Fin n → JetLeg) _ => hB n)]
        congr 1
        simp only [B, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Nat.cast_pow, mul_pow]
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n _
        ring
  · intro n hn
    have hz : ∀ l x, term n l x = 0 := by
      intro l x
      by_contra ht
      exact hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (hsupport n l x ht).1))
    simp [hz]

end TiltedIsing.Impl.RG.P188
