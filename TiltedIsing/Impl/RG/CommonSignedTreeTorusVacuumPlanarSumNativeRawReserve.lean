-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumNativeRawCount
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumMarkedReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusNativeBulkVacuumTail
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionVacuumBudget

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumSpatialMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusNativeBulkVacuumTail
import Mathlib.Tactic

/-! # Spending a separate source reserve in the connected bulk vacuum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal

/-- Put a two-mark reserve on the native rows of a raw coefficient
envelope. The ordinary bound is on the actual envelope before the
retained permutations have been summed with signs. -/
theorem vacuumPlanar_bulkVacuumBBFRows_repeatedMass_of_rawReserve
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (U : SourceWord → Raw)
    {κ ρ s Cint Cgram Cpoint : ℝ}
    (G : JetKernelTreeShellControl g κ s Cint Cgram)
    (hpoint : ∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ s (a.2 - b.2) ≤
      Cpoint * s ^ (1 + (a.1.2.order + b.1.2.order)))
    (hp : 0 ≤ Cpoint) (hρ : 0 < ρ) (hρg : 8 * Real.sqrt Cgram ≤ ρ)
    (hU : ∀ u t n α x,
      ‖U (u.map (fun a => (a.1 + selectedPatchFourierCoord t, a.2))) n α (fun j => x j + t)‖ =
        ‖U u n α x‖)
    (ordinary B A : ℕ → ℝ) (hOrd₀ : ∀ n, 0 ≤ ordinary n) (hB : ∀ n, 0 ≤ B n) (hA : Summable A)
    {t x : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hx : 0 ≤ x) (hxA : ∑' n, A n ≤ x)
    (hOrd : ∀ n, (ρ * Real.sqrt s) ^ (n+2) * ordinary n / s^2 ≤ A n)
    (hMark : ∀ n, (8 * Real.sqrt (Cgram*s))^(n+2) * (t * B n) ≤ A n)
    (e f : CoefficientRgEdge) :
    let lam := max (Cpoint/Cgram) (Cint/Cgram)
    2 * lam * x < 1 →
    let word : SourceWord := [e,f]
    (∀ r (owner : Fin 2 → Fin (r+1)) (d : SourceRGVacuumColorDatum (r+1)) (i : Fin (r+1)),
      let child := bulkVacuumRawChild U κ s owner d i (fun j => (word.get j).2)
      Summable child ∧ (∑' y, child y) ≤ ((d.family.words i).length.factorial : ℝ) *
        (if i ∈ Finset.univ.image owner then B (d.degree i) else ordinary (d.degree i))) →
    let w := Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter word.get))
    let row (i : BulkVacuumRowIndex 2) := w * ‖bulkVacuumBBFRow g U word i‖
    Summable row ∧ (∑' i, row i) ≤ x * (2 * t⁻¹)^2 / (1 - 2 * lam * x) := by
  intro lam hsmall word hChild w row
  have hs := G.scale_pos
  have hg := G.gram_pos
  have hInt := G.line_pos
  have hlam : 0 ≤ lam := (div_nonneg hp hg.le).trans (le_max_left _ _)
  have hw : 0 ≤ w := Real.exp_nonneg _
  have hA₀ (n) : 0 ≤ A n := (div_nonneg (mul_nonneg (by positivity) (hOrd₀ n)) (sq_nonneg _)).trans (hOrd n)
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
    apply vacuumPlanar_bulkVacuumDegreeRows_mass_le_of_rawHistoryMass g U word (by simp [word])
      hρ hs hg hInt.le hp (mul_nonneg hw (pow_nonneg ht.le _)) hρg ordinary
      (fun n => t * B n) A hOrd₀ (fun n => mul_nonneg ht.le (hB n)) hOrd hMark r owner degree
    intro d j
    let N (i : Fin (r+1)) :=
      if i ∈ M then B (d.val.degree i) else ordinary (d.val.degree i)
    have hb := bulkVacuumBBFRow_spatial_mass_le_of_childMasses g U G hpoint word (0 : Fin 2)
      hU r owner d.val j N (hChild r owner d.val)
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
        (∏ i, if i ∈ M then t * B (d.val.degree i) else ordinary (d.val.degree i)) =
          t^M.card * ∏ i, N i := by
      have e (i : Fin (r+1)) :
          (if i ∈ M then t * B (d.val.degree i) else ordinary (d.val.degree i)) =
            (if i ∈ M then t else 1) * N i := by
        by_cases hi : i ∈ M <;> simp [N, hi]
      simp only [e, Finset.prod_mul_distrib, ← Finset.prod_filter]
      simp
    have hq : (∑ i, (d.val.degree i + 2)) = ∑ i, (degree i + 2) := by rw [d.property]
    have hprod' :
        (∏ i, if i ∈ Finset.univ.image owner then t * B (degree i) else ordinary (degree i)) =
          t^M.card * ∏ i, N i := by
      have he (i : Fin (r+1)) : degree i = d.val.degree i :=
        congrFun d.property.symm i
      simpa only [he] using hprod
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

end TiltedIsing.Impl.RG.Packet3

