-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumSpatialMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusNativeBulkVacuumTail
import Mathlib.Tactic

/-! # Spending a separate source reserve in the connected bulk vacuum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal

/-- A separate weight on each marked child pays for arbitrarily large
finite first- and second-source coefficients. Restoring the two
external source labels costs at most the inverse square of that
weight. The ordinary child and its colour mask use their original
engineering mass. -/
theorem bulkVacuumBBFRows_repeatedMass_of_markedReserve
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : JetKernel p) (U : SourceWord → Raw) (hUzero : U [] = V.value)
    {κ ρ s Cint Cgram Cpoint : ℝ}
    (G : JetKernelTreeShellControl g κ s Cint Cgram)
    (hpoint : ∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ s (a.2 - b.2) ≤
      Cpoint * s ^ (1 + (a.1.2.order + b.1.2.order)))
    (hp : 0 ≤ Cpoint) (hρ : 0 < ρ) (hρg : 4 * Real.sqrt Cgram ≤ ρ)
    (hV : V.FiniteAt κ ρ s)
    (hU : ∀ u t n α x,
      ‖U (u.map (fun a => (a.1 + selectedPatchFourierCoord t, a.2))) n α (fun j => x j + t)‖ =
        ‖U u n α x‖)
    (B A : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (hA : Summable A)
    {t x : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hx : 0 ≤ x) (hxA : ∑' n, A n ≤ x)
    (hOrd : ∀ n, (ρ * Real.sqrt s) ^ (n+2) * (V.degreeNorm κ s n).toReal / s^2 ≤ A n)
    (hMark : ∀ n, (8 * Real.sqrt (Cgram*s))^(n+2) * (t * B n) ≤ A n)
    (e f : CoefficientRgEdge) :
    let lam := max (Cpoint/Cgram) (Cint/Cgram)
    2 * lam * x < 1 →
    let word : SourceWord := [e,f]
    (∀ r (owner : Fin 2 → Fin (r+1)) (d : SourceRGVacuumColorDatum (r+1)) (i : Fin (r+1)),
      i ∈ Finset.univ.image owner →
      let child := bulkVacuumRawChild U κ s owner d i (fun j => (word.get j).2)
      Summable child ∧ (∑' y, child y) ≤ ((d.family.words i).length.factorial : ℝ) * B (d.degree i)) →
    let w := Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter word.get))
    let row (i : BulkVacuumRowIndex 2) := w * ‖bulkVacuumBBFRow g U word i‖
    Summable row ∧ (∑' i, row i) ≤ x * (2 * t⁻¹)^2 / (1 - 2 * lam * x) := by
  intro lam hsmall word hChild w row
  have hs := G.scale_pos
  have hg := G.gram_pos
  have hInt := G.line_pos
  have hlam : 0 ≤ lam := (div_nonneg hp hg.le).trans (le_max_left _ _)
  have hw : 0 ≤ w := Real.exp_nonneg _
  have hA₀ (n) : 0 ≤ A n := (div_nonneg (by positivity) (sq_nonneg _)).trans (hOrd n)
  apply bulkVacuumBBFRows_weightedMass_of_degreeMass g U word w t⁻¹ lam x hw (inv_nonneg.mpr ht.le)
    hlam hx hsmall A hA₀ hA hxA
  intro r owner degree
  let M := Finset.univ.image owner
  let row₀ (u : BulkVacuumDegreeRows (r := r) degree) :=
    w * ‖bulkVacuumBBFRow g U word ⟨r, u.1.val, owner, u.2.1, u.2.2⟩‖
  let row₁ (u : BulkVacuumDegreeRows (r := r) degree) := (w * t^M.card) *
    ‖bulkVacuumBBFRow g U word ⟨r, u.1.val, owner, u.2.1, u.2.2⟩‖
  have hW (u) : row₁ u = t^M.card * row₀ u := by unfold row₁ row₀; ring
  have hScaled : Summable row₁ ∧ (∑' u, row₁ u) ≤
      sourceAllocationFactor owner * lam^r * ∏ i, A (degree i) := by
    apply bulkVacuumDegreeRows_mass_le_of_historyMass g U V word (by simp [word])
      hρ hs hg hInt.le hp (mul_nonneg hw (pow_nonneg ht.le _)) hV hρg
      (fun n => t * B n) A (fun n => mul_nonneg ht.le (hB n)) hOrd hMark r owner degree
    intro d j
    let N (i : Fin (r+1)) :=
      if i ∈ M then B (d.val.degree i) else bulkVacuumOrdinaryDegree V κ s d.val i
    have hNB (i : Fin (r+1)) :
        let child := bulkVacuumRawChild U κ s owner d.val i (fun k => (word.get k).2)
        Summable child ∧ (∑' y, child y) ≤ ((d.val.family.words i).length.factorial : ℝ) * N i := by
      by_cases hi : i ∈ M
      · simp only [N, ite_eq_left hi]
        exact hChild r owner d.val i hi
      · simp only [N, ite_eq_right hi]
        have h := ordinaryVacuumChild_relativeMass V U hUzero hV hρ hs owner d.val i hi
          (fun k => (word.get k).2)
        exact ⟨h.1,h.2.le⟩
    have hb := bulkVacuumBBFRow_spatial_mass_le_of_childMasses g U G hpoint word (0 : Fin 2)
      hU r owner d.val j N hNB
    dsimp only at hb
    have htransfer (z : BulkVacuumOccurrences d.val) :
        row₁ ⟨d,z,j⟩ = t^M.card * row₀ ⟨d,z,j⟩ := hW _
    change Summable (fun z : BulkVacuumOccurrences d.val => row₁ ⟨d,z,j⟩) ∧
      (∑' z : BulkVacuumOccurrences d.val, row₁ ⟨d,z,j⟩) ≤ _
    let F (z : BulkVacuumOccurrences d.val) := row₀ ⟨d,z,j⟩
    have hF : Summable F := hb.1
    have he : (fun z : BulkVacuumOccurrences d.val => row₁ ⟨d,z,j⟩) = fun z => t^M.card * F z :=
      funext htransfer
    rw [he, tsum_mul_left]
    refine ⟨hF.mul_left _, (mul_le_mul_of_nonneg_left hb.2 (pow_nonneg ht.le _)).trans_eq ?_⟩
    have hprod :
        (∏ i, if i ∈ M then t * B (d.val.degree i) else bulkVacuumOrdinaryDegree V κ s d.val i) =
          t^M.card * ∏ i, N i := by
      have e (i : Fin (r+1)) :
          (if i ∈ M then t * B (d.val.degree i) else bulkVacuumOrdinaryDegree V κ s d.val i) =
            (if i ∈ M then t else 1) * N i := by
        by_cases hi : i ∈ M <;> simp [N, hi]
      simp only [e, Finset.prod_mul_distrib, ← Finset.prod_filter]
      simp
    have hq : (∑ i, (d.val.degree i + 2)) = ∑ i, (degree i + 2) := by rw [d.property]
    have hprod' :
        (∏ i, if i ∈ Finset.univ.image owner then t * B (degree i) else bulkVacuumOrdinaryDegree V κ s d.val i) =
          t^M.card * ∏ i, N i := by
      have he (i : Fin (r+1)) : degree i = d.val.degree i :=
        congrFun d.property.symm i
      simpa only [he] using hprod
    dsimp only
    rw [hq, hprod']
    ring
  have hT : 0 < t^M.card := pow_pos ht _
  have hS : Summable row₀ := (summable_mul_left_iff hT.ne').mp (hScaled.1.congr hW)
  refine ⟨hS, ?_⟩
  have hBound := hScaled.2
  rw [show row₁ = _ from funext hW, tsum_mul_left] at hBound
  let X := sourceAllocationFactor owner * lam^r * ∏ i, A (degree i)
  have hX : 0 ≤ X := mul_nonneg
    (mul_nonneg (sourceAllocationFactor_le_one owner).1 (pow_nonneg hlam _))
    (Finset.prod_nonneg fun i _ => hA₀ (degree i))
  have hCard : M.card ≤ 2 := Finset.card_image_le.trans (by simp [word])
  have ht₂ : t^2 ≤ t^M.card := pow_le_pow_of_le_one ht.le ht₁ hCard
  calc
    _ ≤ X / t^M.card := (le_div_iff₀' hT).mpr hBound
    _ ≤ X / t^2 := div_le_div_of_nonneg_left hX (pow_pos ht _) ht₂
    _ = _ := by simp only [div_eq_mul_inv, inv_pow, X, word, List.length_cons, List.length_nil]; ring

/-- Choose the source weight before periodizing the bulk scalar. Only
the ordinary child enters the geometric smallness condition. The
finite marked degree sum selects the additional reserve. -/
theorem bulkVacuum_markedReserve_of_ordinarySmallness
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) {κ ρ s Cgram x : ℝ}
    (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s)
    (hOrd : (V.normAt κ ρ s).toReal < x)
    (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
    (hBsum : Summable (fun n => (8 * Real.sqrt (Cgram*s))^(n+2) * B n)) :
    ∃ (t : ℝ) (A : ℕ → ℝ), 0 < t ∧ t ≤ 1 ∧ Summable A ∧ (∑' n, A n) ≤ x ∧
      (∀ n, (ρ * Real.sqrt s) ^ (n+2) * (V.degreeNorm κ s n).toReal / s^2 ≤ A n) ∧
      (∀ n, (8 * Real.sqrt (Cgram*s))^(n+2) * (t * B n) ≤ A n) := by
  let Q (n : ℕ) := V.oneStepInputDegreeMass κ ρ s (n+2)
  let P (n : ℕ) := (8 * Real.sqrt (Cgram*s))^(n+2) * B n
  let M := ∑' n, P n
  let q := (V.normAt κ ρ s).toReal
  let t := min 1 ((x-q) / (1+M))
  let A (n : ℕ) := Q n + t * P n
  have hM : 0 ≤ M := tsum_nonneg (fun n => mul_nonneg (by positivity) (hB n))
  have ht : 0 < t := lt_min one_pos (div_pos (sub_pos.mpr hOrd) (by positivity))
  have hQ : Summable Q := (summable_nat_add_iff 2).mpr hV.oneStepInputDegreeMass_summable
  have hQsum : ∑' n, Q n = q := by
    have h := hV.oneStepInputDegreeMass_summable.sum_add_tsum_nat_add 2
    have hz : ∑ j ∈ Finset.range 2, V.oneStepInputDegreeMass κ ρ s j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [JetKernel.oneStepInputDegreeMass, show ¬ 2 ≤ j from not_le.mpr (Finset.mem_range.mp hj)]
    rw [hz, zero_add, hV.tsum_oneStepInputDegreeMass] at h
    exact h
  have hT : t * M ≤ x-q := by
    calc
      _ ≤ t * (1+M) := mul_le_mul_of_nonneg_left (by linarith) ht.le
      _ ≤ x - q := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hOrdQ n : (ρ * Real.sqrt s) ^ (n+2) * (V.degreeNorm κ s n).toReal / s^2 = Q n := by
    unfold Q
    rw [JetKernel.oneStepInputDegreeMass_add_two, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rw [Real.rpow_sub hs, Real.rpow_two]
    have hPow : (Real.sqrt s)^(n+2) = s^(((n+2 : ℕ) : ℝ)/2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
      congr 1
      ring
    rw [mul_pow, hPow]
    push_cast
    ring
  refine ⟨t,A,ht,min_le_left _ _, hQ.add (hBsum.mul_left t),?_,?_,?_⟩
  · unfold A
    rw [hQ.tsum_add (hBsum.mul_left t), tsum_mul_left, hQsum]
    linarith
  · intro n
    rw [hOrdQ]
    exact le_add_of_nonneg_right (mul_nonneg ht.le (mul_nonneg (by positivity) (hB n)))
  · intro n
    have hQ₀ := V.oneStepInputDegreeMass_nonneg κ ρ s (n+2)
    dsimp only [A, P]
    rw [mul_left_comm]
    exact le_add_of_nonneg_left hQ₀

end TiltedIsing.Impl.RG.Packet3

