-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorNodalComparison
public import TiltedIsing.Impl.Sector.FreeCentralSectorReferenceNet

import TiltedIsing.Impl.Transfer.FreeWeightZeros

/-! # Logarithmic comparison with a fixed reference near either free node -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Matrix
open scoped Matrix

noncomputable section

private theorem reflected_norm (q : ℝ × ℝ) :
    ‖(![q.1, -q.2] : Fin 2 → ℝ)‖ = ‖q‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg q)).2
    intro i
    fin_cases i
    · exact norm_fst_le q
    · simpa using norm_snd_le q
  · apply norm_prod_le_iff.mpr
    refine ⟨norm_le_pi_norm (![q.1, -q.2] : Fin 2 → ℝ) (0 : Fin 2), ?_⟩
    simpa using norm_le_pi_norm (![q.1, -q.2] : Fin 2 → ℝ) (1 : Fin 2)

private theorem freeSector_dispersion_quadratic_error_signed (ρ : OpenDensitySimplex)
    (q : ℝ × ℝ) (hq : ‖q‖ ≤ 1) {A : ℝ} (hA : freeWeights ρ 1 + freeWeights ρ 2 ≤ A)
    (positive : Bool) :
    let p := if positive then freeFermiMomentum ρ else -freeFermiMomentum ρ
    let x : Fin 2 → ℝ := ![q.1, -q.2]
    |‖freeDispersion (freeWeights ρ) (p + q)‖ ^ 2 -
      x ⬝ᵥ (freeSectorNodeHessian ρ *ᵥ x)| ≤ 3 * A ^ 2 * ‖q‖ ^ 3 := by
  cases positive
  · let x : Fin 2 → ℝ := ![q.1, -q.2]
    have hq' : ‖-q‖ ≤ 1 := by simpa using hq
    have h := freeSector_dispersion_quadratic_error ρ (-q) hq' hA
    have hx : (![(-q).1, -(-q).2] : Fin 2 → ℝ) = -x := by
      ext i
      fin_cases i <;> simp [x]
    have hp : -freeFermiMomentum ρ + q = -(freeFermiMomentum ρ + -q) := by abel
    change |‖freeDispersion (freeWeights ρ) (-freeFermiMomentum ρ + q)‖ ^ 2 -
      x ⬝ᵥ (freeSectorNodeHessian ρ *ᵥ x)| ≤ _
    rw [hp, Transfer.freeDispersion_neg]
    dsimp only at h
    simpa only [hx, norm_neg, norm_star, Matrix.mulVec_neg, dotProduct_neg,
      neg_dotProduct, neg_neg] using h
  · exact freeSector_dispersion_quadratic_error ρ q hq hA

private theorem freeSector_nodal_data (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ A D m : ℝ, 0 < A ∧ 0 ≤ D ∧ 0 < m ∧ ∀ ρ ∈ K,
      freeWeights ρ 1 + freeWeights ρ 2 ≤ A ∧
      (∀ i j, |freeSectorNodeHessian ρ i j| ≤ D) ∧
      ∀ q : ℝ × ℝ, let x : Fin 2 → ℝ := ![q.1, -q.2]
        m * ‖q‖ ^ 2 ≤ x ⬝ᵥ (freeSectorNodeHessian ρ *ᵥ x) := by
  obtain ⟨c, hc, hlin⟩ := Transfer.freeLinearPart_uniform_lower K hK
  by_cases hne : K.Nonempty
  · obtain ⟨σ, _, hs⟩ := hK.exists_isMaxOn hne
      ((Transfer.continuous_freeWeights 1).add (Transfer.continuous_freeWeights 2)).continuousOn
    let A := freeWeights σ 1 + freeWeights σ 2
    have hAp : 0 < A := add_pos (Transfer.freeWeights_positive σ 1)
      (Transfer.freeWeights_positive σ 2)
    refine ⟨A, A ^ 2 + 1, c ^ 2, hAp, by positivity, sq_pos_of_pos hc, ?_⟩
    intro ρ hρ
    let b := freeWeights ρ 1
    let a := freeWeights ρ 2
    have hh : b + a ≤ A := hs hρ
    have hb : 0 < b := Transfer.freeWeights_positive ρ 1
    have ha : 0 < a := Transfer.freeWeights_positive ρ 2
    have hb' : b ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hb.le (by linarith only [hh, ha]) _
    have ha' : a ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ ha.le (by linarith only [hh, hb]) _
    have hoff : |(b ^ 2 + a ^ 2 - 1) / 2| ≤ A ^ 2 + 1 := by
      apply abs_le.mpr
      constructor <;> linarith only [hb', ha', sq_nonneg b, sq_nonneg a, sq_nonneg A]
    refine ⟨hh, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · change |b ^ 2| ≤ A ^ 2 + 1
        rw [abs_of_nonneg (sq_nonneg _)]
        linarith only [hb']
      · exact hoff
      · exact hoff
      · change |a ^ 2| ≤ A ^ 2 + 1
        rw [abs_of_nonneg (sq_nonneg _)]
        linarith only [ha']
    · intro q
      dsimp only
      rw [← freeSector_freeLinearPart_norm_sq ρ q, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hlin ρ hρ q) _
  · exact ⟨1, 1, 1, by norm_num, by norm_num, by norm_num,
      fun ρ hρ => False.elim (hne ⟨ρ, hρ⟩)⟩

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. Fix the compact liquid set before choosing a
radius and a comparison constant. At either node and each nonzero displacement in this
radius, the difference of the two logarithms is bounded by the displacement plus the
entrywise error of the fixed reference matrix. Reference matrices come from the same
compact set as the moving data. The second Fourier coordinate is reflected. -/
theorem freeSector_nodal_log_comparison (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧ ∀ ρ ∈ K, ∀ σ ∈ K, ∀ δ : ℝ,
      (∀ i j, |freeSectorNodeHessian ρ i j - freeSectorNodeHessian σ i j| ≤ δ) →
      ∀ (q : ℝ × ℝ), 0 < ‖q‖ → ‖q‖ ≤ r₀ → ∀ positive : Bool,
        let p := if positive then freeFermiMomentum ρ else -freeFermiMomentum ρ
        let x : Fin 2 → ℝ := ![q.1, -q.2]
        |Real.log (‖freeDispersion (freeWeights ρ) (p + q)‖ ^ 2) -
          Real.log (freeSectorReferenceAngular (freeSectorNodeHessian σ) x)| ≤ C * (‖q‖ + δ) := by
  obtain ⟨A, D, m, hA, hD, hm, hdata⟩ := freeSector_nodal_data K hK
  let B := 3 * A ^ 2 + (8 * D + 2)
  have hB : 0 < B := by dsimp [B]; positivity
  let r₀ := min 1 (m / (2 * B))
  let C := (B + 4) / (m / 2)
  refine ⟨r₀, C, lt_min zero_lt_one (by positivity), by dsimp [C]; positivity, ?_⟩
  intro ρ hρ σ hσ δ hδ q hq hqr positive
  let p := if positive then freeFermiMomentum ρ else -freeFermiMomentum ρ
  let x : Fin 2 → ℝ := ![q.1, -q.2]
  let u := ‖freeDispersion (freeWeights ρ) (p + q)‖ ^ 2
  let v := freeSectorReferenceAngular (freeSectorNodeHessian σ) x
  let P := x ⬝ᵥ (freeSectorNodeHessian ρ *ᵥ x)
  let Q := x ⬝ᵥ (freeSectorNodeHessian σ *ᵥ x)
  have hx : ‖x‖ = ‖q‖ := reflected_norm q
  have hδn : 0 ≤ δ := (abs_nonneg _).trans (hδ 0 0)
  have hq₁ : ‖q‖ ≤ 1 := hqr.trans (min_le_left ..)
  have hqr' : B * ‖q‖ ≤ m / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * B)).mp (hqr.trans (min_le_right ..))
    nlinarith only [h]
  obtain ⟨hρA, _, hρm⟩ := hdata ρ hρ
  obtain ⟨_, hσD, hσm⟩ := hdata σ hσ
  have hu : |u - P| ≤ (3 * A ^ 2) * ‖q‖ ^ 3 :=
    freeSector_dispersion_quadratic_error_signed ρ q hq₁ hρA positive
  have hv : |v - Q| ≤ (8 * D + 2) * ‖q‖ ^ 3 := by
    simpa only [v, Q, hx] using
      freeSectorReferenceAngular_error (freeSectorNodeHessian σ) hσD x (hx.trans_le hq₁)
  have hPQ : |P - Q| ≤ 4 * δ * ‖q‖ ^ 2 := by
    simpa only [P, Q, hx] using
      freeSector_quadratic_sub_le (freeSectorNodeHessian ρ) (freeSectorNodeHessian σ) hδ x
  have hlower (w W a : ℝ) (ha : a ≤ B) (hW : m * ‖q‖ ^ 2 ≤ W)
      (hw : |w - W| ≤ a * ‖q‖ ^ 3) : (m / 2) * ‖q‖ ^ 2 ≤ w := by
    have hb : a * ‖q‖ ≤ m / 2 :=
      (mul_le_mul_of_nonneg_right ha hq.le).trans hqr'
    have hb' := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖q‖)
    have hdiff := (abs_le.mp hw).1
    linarith only [hW, hdiff, show a * ‖q‖ ^ 3 ≤ (m / 2) * ‖q‖ ^ 2 by
      convert hb' using 1 <;> ring]
  have h₁ := hlower u P (3 * A ^ 2) (by dsimp [B]; linarith) (hρm q) hu
  have h₂ := hlower v Q (8 * D + 2) (by dsimp [B]; linarith [sq_nonneg A]) (hσm q) hv
  have herr : |u - v| ≤ (B * ‖q‖ + 4 * δ) * ‖q‖ ^ 2 := calc
    _ = |(u - P) + (P - Q) + (Q - v)| := by congr 1; ring
    _ ≤ |u - P| + |P - Q| + |v - Q| := by
      rw [abs_sub_comm v Q]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := (add_le_add (add_le_add hu hPQ) hv).trans_eq (by dsimp [B]; ring)
  change |Real.log u - Real.log v| ≤ C * (‖q‖ + δ)
  refine (freeSector_log_sub_log_le_of_nodal_error (by positivity) hq h₁ h₂ herr).trans ?_
  dsimp [C]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [mul_nonneg hB.le hδn, show 0 ≤ 4 * ‖q‖ by positivity]

end

end TiltedIsing.Impl.RG

end
