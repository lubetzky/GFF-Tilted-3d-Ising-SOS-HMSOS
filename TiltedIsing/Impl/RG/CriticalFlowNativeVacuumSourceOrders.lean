-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumMarkedReserve
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusNativeBulkVacuumTail
import Mathlib.Tactic

/-! # Arbitrary-order absolute vacuum source estimates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal

/-- Each marked child pays one degree reserve and its allocated source
labels pay one inverse source radius each. The fibers of the allocation
partition all labels, including repeated edges. This keeps the
diameter weight and an exponential prefactor for every positive order
(source-only scale summability). -/
theorem bulkVacuumBBFRows_mass_of_labelledReserve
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
    (word : SourceWord) (hne : word ≠ []) {σ : ℝ} (hσ : 0 < σ) :
    let lam := max (Cpoint/Cgram) (Cint/Cgram)
    2 * lam * x < 1 →
    (∀ r (owner : Fin word.length → Fin (r+1)) (d : SourceRGVacuumColorDatum (r+1)) (i : Fin (r+1)),
      i ∈ Finset.univ.image owner →
      let child := bulkVacuumRawChild U κ s owner d i (fun j => (word.get j).2)
      Summable child ∧ (∑' y, child y) ≤ ((d.family.words i).length.factorial : ℝ) *
        (B (d.degree i) / σ ^ (Finset.univ.filter (fun k => owner k = i)).card)) →
    let w := Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter word.get))
    let row (i : BulkVacuumRowIndex word.length) := w * ‖bulkVacuumBBFRow g U word i‖
    Summable row ∧ (∑' i, row i) ≤ x * (2 * (t * σ)⁻¹)^word.length / (1 - 2 * lam * x) := by
  intro lam hsmall hChild w row
  have hs := G.scale_pos
  have hg := G.gram_pos
  have hInt := G.line_pos
  have hlam : 0 ≤ lam := (div_nonneg hp hg.le).trans (le_max_left _ _)
  have hw : 0 ≤ w := Real.exp_nonneg _
  have hA₀ (n) : 0 ≤ A n := (div_nonneg (by positivity) (sq_nonneg _)).trans (hOrd n)
  apply bulkVacuumBBFRows_weightedMass_of_degreeMass g U word w (t * σ)⁻¹ lam x hw (inv_nonneg.mpr (mul_nonneg ht.le hσ.le))
    hlam hx hsmall A hA₀ hA hxA
  intro r owner degree
  let M := Finset.univ.image owner
  let count (i : Fin (r + 1)) := (Finset.univ.filter (fun k => owner k = i)).card
  let factor := t ^ M.card * σ ^ word.length
  have hFactor : 0 < factor := mul_pos (pow_pos ht _) (pow_pos hσ _)
  let row₀ (u : BulkVacuumDegreeRows (r := r) degree) :=
    w * ‖bulkVacuumBBFRow g U word ⟨r, u.1.val, owner, u.2.1, u.2.2⟩‖
  let row₁ (u : BulkVacuumDegreeRows (r := r) degree) := (w * factor) *
    ‖bulkVacuumBBFRow g U word ⟨r, u.1.val, owner, u.2.1, u.2.2⟩‖
  have hW (u) : row₁ u = factor * row₀ u := by unfold row₁ row₀; ring
  have hScaled : Summable row₁ ∧ (∑' u, row₁ u) ≤
      sourceAllocationFactor owner * lam^r * ∏ i, A (degree i) := by
    apply bulkVacuumDegreeRows_mass_le_of_historyMass g U V word hne
      hρ hs hg hInt.le hp (mul_nonneg hw hFactor.le) hV hρg
      (fun n => t * B n) A (fun n => mul_nonneg ht.le (hB n)) hOrd hMark r owner degree
    intro d j
    let N (i : Fin (r+1)) :=
      if i ∈ M then B (d.val.degree i) / σ ^ count i else bulkVacuumOrdinaryDegree V κ s d.val i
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
    have hb := bulkVacuumBBFRow_spatial_mass_le_of_childMasses g U G hpoint word ⟨0, List.length_pos_iff.mpr hne⟩
      hU r owner d.val j N hNB
    dsimp only at hb
    have htransfer (z : BulkVacuumOccurrences d.val) :
        row₁ ⟨d,z,j⟩ = factor * row₀ ⟨d,z,j⟩ := hW _
    change Summable (fun z : BulkVacuumOccurrences d.val => row₁ ⟨d,z,j⟩) ∧
      (∑' z : BulkVacuumOccurrences d.val, row₁ ⟨d,z,j⟩) ≤ _
    let F (z : BulkVacuumOccurrences d.val) := row₀ ⟨d,z,j⟩
    have hF : Summable F := hb.1
    have he : (fun z : BulkVacuumOccurrences d.val => row₁ ⟨d,z,j⟩) = fun z => factor * F z :=
      funext htransfer
    rw [he, tsum_mul_left]
    refine ⟨hF.mul_left _, (mul_le_mul_of_nonneg_left hb.2 hFactor.le).trans_eq ?_⟩
    have hcount : ∑ i, count i = word.length := by
      unfold count
      rw [← Finset.card_eq_sum_card_fiberwise (t := Finset.univ)
        (fun j (_ : j ∈ Finset.univ) => Finset.mem_univ (owner j))]
      simp
    have hprod :
        (∏ i, if i ∈ M then t * B (d.val.degree i) else bulkVacuumOrdinaryDegree V κ s d.val i) =
          factor * ∏ i, N i := by
      have e (i : Fin (r+1)) :
          (if i ∈ M then t * B (d.val.degree i) else bulkVacuumOrdinaryDegree V κ s d.val i) =
            ((if i ∈ M then t else 1) * σ ^ count i) * N i := by
        by_cases hi : i ∈ M
        · simp only [N, if_pos hi]
          rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hσ.ne')]
        · have hc : count i = 0 := by
            unfold count
            apply Finset.card_eq_zero.mpr
            apply Finset.filter_eq_empty_iff.mpr
            intro k hk hki
            exact hi (Finset.mem_image.mpr ⟨k, hk, hki⟩)
          simp [N, hi, hc]
      simp only [e, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hcount, factor]
      rw [← Finset.prod_filter]
      simp [M]
    have hq : (∑ i, (d.val.degree i + 2)) = ∑ i, (degree i + 2) := by rw [d.property]
    have hprod' :
        (∏ i, if i ∈ Finset.univ.image owner then t * B (degree i) else bulkVacuumOrdinaryDegree V κ s d.val i) =
          factor * ∏ i, N i := by
      have he (i : Fin (r+1)) : degree i = d.val.degree i :=
        congrFun d.property.symm i
      simpa only [he] using hprod
    dsimp only
    rw [hq, hprod']
    ring
  have hS : Summable row₀ := (summable_mul_left_iff hFactor.ne').mp (hScaled.1.congr hW)
  refine ⟨hS, ?_⟩
  have hBound := hScaled.2
  rw [show row₁ = _ from funext hW, tsum_mul_left] at hBound
  let X := sourceAllocationFactor owner * lam^r * ∏ i, A (degree i)
  have hX : 0 ≤ X := mul_nonneg
    (mul_nonneg (sourceAllocationFactor_le_one owner).1 (pow_nonneg hlam _))
    (Finset.prod_nonneg fun i _ => hA₀ (degree i))
  have hCard : M.card ≤ word.length := Finset.card_image_le.trans (by simp)
  have htM : (t * σ) ^ word.length ≤ factor := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.le ht₁ hCard) (pow_nonneg hσ.le _)
  calc
    _ ≤ X / factor := (le_div_iff₀' hFactor).mpr hBound
    _ ≤ X / (t * σ)^word.length := div_le_div_of_nonneg_left hX (pow_pos (mul_pos ht hσ) _) htM
    _ = _ := by simp only [div_eq_mul_inv, inv_pow, X]; ring

/-- Absolute control on the full signed BBF rows gives the connected
coefficient with the same weight, at every positive labelled order. -/
theorem connectedScalar_norm_le_of_weightedRows
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    {e : SourceWord} (he : e ≠ []) {w B : ℝ} (hw : 0 < w)
    (hm : Summable (fun i => w * ‖bulkVacuumBBFRow g U e i‖))
    (hB : (∑' i, w * ‖bulkVacuumBBFRow g U e i‖) ≤ B) :
    ‖connectedScalar g U e‖ ≤ B / w := by
  have hs := (summable_mul_left_iff hw.ne').mp hm
  rw [tsum_mul_left] at hB
  rw [← (bulkVacuumBBFRows_hasSum_of_summable g U he hs).tsum_eq]
  exact (norm_tsum_le_tsum_norm hs).trans ((le_div_iff₀' hw).mpr hB)

end TiltedIsing.Impl.RG.Packet3
