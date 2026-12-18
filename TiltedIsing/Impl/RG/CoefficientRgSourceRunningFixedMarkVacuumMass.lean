-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkIncoming
import Mathlib.Tactic

/-! # The inverse-length gain in the physical vacuum child -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- A fixed-mark field word norm pays the counted vacuum degree weights.
A marked child contributes one shell scale in the unnormalized vacuum
units. The bound may depend on the actual tuple, so the one-child sector
can carry an earlier connecting weight. -/
theorem sourceRGFixedMarkVacuumDegree_sum_le_of_wordBudget
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) {ρ Cgram : ℝ} (hρ : 0 < ρ) (hCg : 0 ≤ Cgram)
    (hDegree : 8 * Real.sqrt Cgram ≤ ρ) :
    let s := infraredScale D.shell j
    let word {m : ℕ} (e : Fin m → CoefficientRgEdge) :=
      let E := coefficientRgSourceTupleSupport e
      let e' (i : Fin m) : E := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      sourceRGFixedMarkWordRow D g H V w j κ ρ e'
    let B (f m : ℕ) (e : Fin m → CoefficientRgEdge) :=
      (∑' z, sourceRGMixedRunningFixedMarkRow D g H V w j κ (f := f) (fun _ => True) e z) /
        (f.factorial : ℝ)
    (∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge, Summable (word e)) →
    SourceRGRunningFixedMarkBudget D g H V w j κ B ∧
    ∀ {m : ℕ}, m ≠ 0 → ∀ (e : Fin m → CoefficientRgEdge),
      let mass (d : ℕ) := (8 * Real.sqrt (Cgram * s)) ^ (d + 2) * B (d + 2) m e
      Summable mass ∧ (∑' d, mass d) ≤ s * ∑' z, word e z := by
  intro s word B hWord
  obtain ⟨hB, hMass⟩ := sourceRGFixedMarkIncomingDegree_of_summable D g H V w j κ hρ hWord
  refine ⟨hB, ?_⟩
  intro m hm e mass
  let degree (d : ℕ) := s⁻¹ * ρ ^ (d + 2) * (Real.sqrt s) ^ (d + 2) * B (d + 2) m e
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hB₀ (d : ℕ) : 0 ≤ B (d + 2) m e := by
    unfold B
    exact div_nonneg (tsum_nonneg fun z => by unfold sourceRGMixedRunningFixedMarkRow; positivity)
      (by positivity)
  have hM₀ (d : ℕ) : 0 ≤ mass d := by
    unfold mass
    exact mul_nonneg (by positivity) (hB₀ d)
  have hM (d : ℕ) : mass d ≤ s * degree d := by
    have hBase := mul_le_mul_of_nonneg_right hDegree (Real.sqrt_nonneg s)
    have hPow := pow_le_pow_left₀
      (show 0 ≤ (8 * Real.sqrt Cgram) * Real.sqrt s by positivity) hBase (d + 2)
    unfold mass degree
    rw [Real.sqrt_mul hCg]
    calc
      _ ≤ (ρ * Real.sqrt s) ^ (d + 2) * B (d + 2) m e := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hPow (hB₀ d)
      _ = _ := by
        rw [mul_pow]
        simp only [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have hd := (hMass hm e).1.mul_left s
  have hSum := hd.of_nonneg_of_le hM₀ hM
  refine ⟨hSum, (hSum.tsum_le_tsum hM hd).trans_eq ?_⟩
  rw [tsum_mul_left, (hMass hm e).2]

/-- A bound on the word mass gives a cap on each actual marked degree.
The cap can depend on the chosen tuple, which is used to retain an
earlier two-source merger when the complete pair stays on one child. -/
theorem sourceRGFixedMarkVacuum_degreeCap_of_wordBound
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (b : (m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ) :
    let s := infraredScale D.shell j
    let word {m : ℕ} (e : Fin m → CoefficientRgEdge) :=
      let E := coefficientRgSourceTupleSupport e
      let e' (i : Fin m) : E := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      sourceRGFixedMarkWordRow D g H V w j κ ρ e'
    let B (f m : ℕ) (e : Fin m → CoefficientRgEdge) :=
      (∑' z, sourceRGMixedRunningFixedMarkRow D g H V w j κ (f := f) (fun _ => True) e z) /
        (f.factorial : ℝ)
    (∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable (word e) ∧ (∑' z, word e z) ≤ b m e) →
    SourceRGRunningFixedMarkBudget D g H V w j κ B ∧
      ∀ f m (e : Fin m → CoefficientRgEdge), 2 ≤ f → m ≠ 0 →
        B f m e ≤ s * b m e / (ρ * Real.sqrt s) ^ f := by
  intro s word B hWord
  obtain ⟨hB, hMass⟩ := sourceRGFixedMarkIncomingDegree_of_summable D g H V w j κ hρ
    (fun hm e => (hWord hm e).1)
  refine ⟨hB, ?_⟩
  intro f m e hf hm
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let row (d : ℕ) := s⁻¹ * ρ ^ (d + 2) * (Real.sqrt s) ^ (d + 2) * B (d + 2) m e
  have hRow (d : ℕ) : 0 ≤ row d := by
    unfold row B
    exact mul_nonneg (by positivity) (div_nonneg
      (tsum_nonneg fun z => by unfold sourceRGMixedRunningFixedMarkRow; positivity) (by positivity))
  have hb := hMass hm e
  have hle := ((hb.1.le_tsum (f - 2) (fun d _ => hRow d)).trans_eq hb.2).trans (hWord hm e).2
  change row (f - 2) ≤ b m e at hle
  unfold row at hle
  rw [Nat.sub_add_cancel hf] at hle
  apply (le_div_iff₀ (pow_pos (mul_pos hρ (Real.sqrt_pos.mpr hs)) _)).mpr
  have ht := mul_le_mul_of_nonneg_left hle hs.le
  simp only [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at ht
  simpa only [mul_pow, mul_left_comm, mul_comm, mul_assoc] using ht

/-- A reserve of two on the degree weight turns a bound on a whole
physical child into a summable degree cap. The cap costs at most one
shell-scale factor times that child's word bound, regardless of its
source tuple. -/
theorem sourceRGFixedMarkVacuum_degreeCap_sum
    {s ρ Cgram M : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hCg : 0 ≤ Cgram)
    (hDegree : 16 * Real.sqrt Cgram ≤ ρ) (hM : 0 ≤ M) :
    let cap (f : ℕ) := s * M / (ρ * Real.sqrt s) ^ f
    let mass (d : ℕ) := (8 * Real.sqrt (Cgram * s)) ^ (d + 2) * cap (d + 2)
    Summable mass ∧ (∑' d, mass d) ≤ s * M := by
  intro cap mass
  let a := 8 * Real.sqrt Cgram / ρ
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 / 2 := (div_le_iff₀ hρ).mpr (by linarith)
  have hEq (d : ℕ) : mass d = (s * M) * a ^ (d + 2) := by
    unfold mass cap a
    rw [Real.sqrt_mul hCg, div_pow, ← mul_assoc (8 : ℝ), mul_pow, mul_pow]
    have hn : (Real.sqrt s) ^ (d + 2) ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.mpr hs).ne'
    field_simp [hn, hρ.ne']
    rw [mul_pow]
    ring
  have ht : a < 1 := ha'.trans_lt (by norm_num)
  have hSummable := ((summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one ha ht)).mul_left (s * M)
  refine ⟨hSummable.congr (fun d => (hEq d).symm), ?_⟩
  simp_rw [hEq, pow_add a]
  rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one ha ht]
  have hB : (1 - a)⁻¹ * a ^ 2 ≤ 1 := by
    rw [mul_comm, ← div_eq_mul_inv, div_le_one (sub_pos.mpr ht)]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
  exact mul_le_of_le_one_right (mul_nonneg hs.le hM) hB

end TiltedIsing.Impl.RG

end
