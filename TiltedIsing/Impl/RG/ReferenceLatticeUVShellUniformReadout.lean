-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellWeightedReadout
import Mathlib.Tactic

/-! # Uniform centering error for shell readouts -/

public section
namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- On compact shape families the error introduced by centering a weighted
outer shell rectangle is uniformly small, for bounded centering constants. -/
theorem referenceLatticeTorusShellPair_outer_weighted_uniform_centering_error
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, |B.det| = 1) (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t → ∀ hB : (t • B).det ≠ 0,
      ∀ (M : ℤ), M ≤ 0 →
      (∀ k, referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum (t • B)) M k = 0) →
      ∀ (ω : Bool) (v : ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup (t • B)) → ℂ)
        (v₀ : ℂ), ‖v₀‖ ≤ C →
      (∀ h j, Integrable (referenceLatticeTorusShellPair χ (t • B) h j ω ω)
        (referenceLatticePeriodQuotientMeasure (t • B) hB)) →
      (∀ h j, Integrable (fun x => v x * referenceLatticeTorusShellPair χ (t • B) h j ω ω x)
        (referenceLatticePeriodQuotientMeasure (t • B) hB)) →
      ‖(∑ h ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
        ∑ j ∈ Finset.Icc (M + 1) (N : ℤ),
          ∫ x, v x * referenceLatticeTorusShellPair χ (t • B) h j ω ω x ∂referenceLatticePeriodQuotientMeasure (t • B) hB) +
      (∑ h ∈ Finset.Icc (M + 1) (H : ℤ),
        ∑ j ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
          ∫ x, v x * referenceLatticeTorusShellPair χ (t • B) h j ω ω x ∂referenceLatticePeriodQuotientMeasure (t • B) hB)‖ ≤
      ‖(∑ h ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
        ∑ j ∈ Finset.Icc (M + 1) (N : ℤ),
          ∫ x, (v x - v₀) * referenceLatticeTorusShellPair χ (t • B) h j ω ω x ∂referenceLatticePeriodQuotientMeasure (t • B) hB) +
      (∑ h ∈ Finset.Icc (M + 1) (H : ℤ),
        ∑ j ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
          ∫ x, (v x - v₀) * referenceLatticeTorusShellPair χ (t • B) h j ω ω x ∂referenceLatticePeriodQuotientMeasure (t • B) hB)‖ + ε := by
  have hp : 0 < C + 1 := by linarith
  obtain ⟨H₀, hH₀⟩ := referenceLatticeTorusBubble_zero_uniform_cauchy χ K hK hdet
    (ε / (C + 1)) (div_pos hε hp)
  refine ⟨H₀, ?_⟩
  intro H N hH hHN B hBK t ht hB M hM hz ω v v₀ hv₀ hf hv
  have hb : ‖referenceLatticeTorusBubble χ (t • B) hB H ω 0 -
      referenceLatticeTorusBubble χ (t • B) hB N ω 0‖ < ε / (C + 1) := by
    simpa only [dist_eq_norm] using hH₀ H N hH hHN B hBK t ht hB ω
  have he : ‖v₀‖ * ‖referenceLatticeTorusBubble χ (t • B) hB H ω 0 -
      referenceLatticeTorusBubble χ (t • B) hB N ω 0‖ ≤ ε := by
    have hmul := mul_le_mul hv₀ hb.le (norm_nonneg _) hC
    have heq : (C + 1) * (ε / (C + 1)) = ε := by field_simp
    calc
      _ ≤ C * (ε / (C + 1)) := hmul
      _ ≤ (C + 1) * (ε / (C + 1)) := by gcongr; linarith
      _ = ε := heq
  exact (referenceLatticeTorusShellPair_outer_weighted_bound χ (t • B) hB M H N hM hHN ω hz v v₀ hf hv).trans
    (add_le_add_right he _)

end TiltedIsing.Impl.RG
