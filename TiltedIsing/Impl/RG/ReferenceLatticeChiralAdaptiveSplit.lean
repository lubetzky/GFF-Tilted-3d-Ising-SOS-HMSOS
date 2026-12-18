-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralAdaptiveAmplitudes
public import TiltedIsing.Impl.RG.ReferenceLatticeChiralMiddleEstimate
public import TiltedIsing.Impl.RG.ReferenceLatticeChiralBandSplit
import TiltedIsing.Impl.RG.ReferenceLatticeChiralGridMoments
import Mathlib.Tactic

/-! # Adaptive decomposition and the middle estimate, -/

public section

open scoped BigOperators Matrix.Norms.L2Operator

namespace TiltedIsing.Impl.RG

/-- The adaptive decomposition satisfies the middle estimate of the T1
bundle on the actual Fourier source. The same witnesses carry the amplitude
and scale budgets and the exact low/intermediate decomposition needed by
the other two estimates. -/
theorem referenceLatticeChiralBand_exists_adaptive_split
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ S ∈ K, S.det ≠ 0)
    (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∀ S ∈ K, ∀ t : ℝ, 1 ≤ t →
      let B := t • S
      let n := ⌈t⌉₊
      let δ := t / n
      let e := (finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n)).symm
      ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (A : (ℤ × ℤ) →₀ ℂ),
        let F := referenceLatticeChiralSourceField B A
        let P := fun i => referenceLatticeChiralGridPiece S δ (e i) F
        let a := fun i p => referenceLatticeChiralFieldMoment B hB (P i) p 0
        ∃ (u : Fin (n * n) → ℝ) (M : Fin (n * n) → ℕ),
          (∀ i, 0 ≤ u i) ∧
          (∀ i x, x ∈ referenceLatticeChiralGridBox S δ (e i) → ‖F x‖ ≤ u i) ∧
          (∑ i, u i ^ 2) ≤ C * referenceLatticeSourceH2Sq B A ∧
          (∀ i, M i ≤ N) ∧
          (∀ i, M i < N → (κ * u i) * (2 : ℝ) ^ (-(M i : ℤ)) ≤ 1) ∧
          (∀ i, 0 < M i → (2 : ℝ) ^ M i ≤ 2 * (κ * u i)) ∧
          let R := ∑ i, referenceLatticeChiralBandMatrix χ B hB N ω (M i : ℤ) (a i)
          (‖R‖ ≤ 1 / 4 ∧ ‖(R ^ 2).trace‖ ≤ C * referenceLatticeSourceH2Sq B A) ∧
          referenceLatticeChiralSourceMatrix χ B hB N ω A - R =
            referenceLatticeChiralScaleMatrix χ B hB N ω 0 A +
              ∑ i, (referenceLatticeChiralScaleMatrix χ B hB N ω (M i : ℤ) (a i) -
                referenceLatticeChiralScaleMatrix χ B hB N ω 0 (a i)) := by
  obtain ⟨C₁, hC₁, hAmp⟩ := referenceLatticeChiralGrid_amplitudes_le_H2 K hK hdet hvol
  obtain ⟨κ, C₂, hκ, hC₂, hMid⟩ := referenceLatticeChiralBand_middle_estimate χ K hK hdet hvol
  refine ⟨κ, C₁ + C₂, hκ, add_nonneg hC₁ hC₂, ?_⟩
  intro S hS t ht B n δ e hB N ω A F P a
  obtain ⟨u, hu, hbox, hsum⟩ := hAmp S hS t ht hB A
  obtain ⟨M, hMN, hhigh, hmid, hR, htrace⟩ := hMid S hS t ht hB N ω A u hu hbox
  have hH : 0 ≤ referenceLatticeSourceH2Sq B A := by
    refine mul_nonneg (referenceLatticeVolume_pos B hB).le ?_
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hC₁' : C₁ ≤ C₁ + C₂ := le_add_of_nonneg_right hC₂
  have hC₂' : C₂ ≤ C₁ + C₂ := le_add_of_nonneg_left hC₁
  refine ⟨u, M, hu, hbox, hsum.trans (mul_le_mul_of_nonneg_right hC₁' hH),
    hMN, hhigh, hmid, ⟨hR, htrace.trans (mul_le_mul_of_nonneg_right hC₂' hH)⟩, ?_⟩
  obtain ⟨hn, hδ, _⟩ := referenceLatticeChiralGrid_width_bounds t ht
  have hδ' : 0 < δ := by change 0 < t / (n : ℝ); linarith
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have htδ : t = δ * n := (div_mul_cancel₀ t hnR).symm
  exact referenceLatticeChiralSourceMatrix_sub_high_eq_low_add_intermediate χ B hB N ω A _
    (fun i => (M i : ℤ)) a (fun i => by exact_mod_cast hMN i)
    (fun p _ => (referenceLatticeChiralGridPiece_sum_moment S (hdet S hS) t δ hδ' htδ hB e A p).symm)

end TiltedIsing.Impl.RG
