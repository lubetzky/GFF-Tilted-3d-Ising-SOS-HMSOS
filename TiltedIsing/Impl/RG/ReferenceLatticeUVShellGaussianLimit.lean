-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellCenteredCell
import Mathlib.Tactic

/-! # Gaussian-weighted shell-square limits -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory Filter
open scoped Topology

/-- Gaussian-weighted shell-square readout between a lower scale and an ultraviolet cutoff. -/
@[expose] noncomputable def referenceLatticeGaussianShellSquare
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (M : ℤ) (ω : Bool) (N : ℕ) : ℂ :=
  ∑ h ∈ Finset.Icc (M+1) (N : ℤ),
    ∑ j ∈ Finset.Icc (M+1) (N : ℤ),
      ∫ x, referenceLatticeQuotientGaussian B x *
        referenceLatticeTorusShellPair χ B h j ω ω x
          ∂referenceLatticePeriodQuotientMeasure B hB

/-- For every fixed admissible shape and lower cutoff, the Gaussian-weighted
shell-square readout has a limit as the ultraviolet cutoff tends to infinity. -/
theorem referenceLatticeGaussianShellSquare_tendsto
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hBK : B ∈ K) (t : ℝ) (ht : 1 ≤ t)
    (hB : (t • B).det ≠ 0) (M : ℤ) (hM : M < 0)
    (hz : ∀ k, referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum (t • B)) M k = 0)
    (ω : Bool) :
    ∃ z : ℂ, Tendsto (referenceLatticeGaussianShellSquare χ (t • B) hB M ω) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨H₀, htail⟩ := referenceLatticeTorusShellPair_periodizedGaussian_square_uniform_cauchy χ K hK hdet (ε/2) (by positivity)
  refine ⟨H₀, ?_⟩
  intro m hm n hn
  by_cases hmn : m ≤ n
  · have h := htail m n hm hmn B hBK t ht hB M hM hz ω
    change ‖referenceLatticeGaussianShellSquare χ (t • B) hB M ω n -
      referenceLatticeGaussianShellSquare χ (t • B) hB M ω m‖ ≤ ε/2 at h
    rw [dist_eq_norm, norm_sub_rev]
    linarith
  · have h := htail n m hn (le_of_not_ge hmn) B hBK t ht hB M hM hz ω
    change ‖referenceLatticeGaussianShellSquare χ (t • B) hB M ω m -
      referenceLatticeGaussianShellSquare χ (t • B) hB M ω n‖ ≤ ε/2 at h
    rw [dist_eq_norm]
    linarith

/-- The convergence to any such limit is uniform over compact shapes and
all dilations at least one, including the choice of vanishing lower cutoff. -/
theorem referenceLatticeGaussianShellSquare_uniform_limit
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t → ∀ hB : (t • B).det ≠ 0,
      ∀ M : ℤ, M < 0 →
      (∀ k, referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum (t • B)) M k = 0) →
      ∀ (ω : Bool) (z : ℂ),
      Tendsto (referenceLatticeGaussianShellSquare χ (t • B) hB M ω) atTop (𝓝 z) →
      ‖z - referenceLatticeGaussianShellSquare χ (t • B) hB M ω H‖ ≤ ε := by
  obtain ⟨H₀, htail⟩ := referenceLatticeTorusShellPair_periodizedGaussian_square_uniform_cauchy χ K hK hdet ε hε
  refine ⟨H₀, ?_⟩
  intro H hH B hBK t ht hB M hM hz ω z hlim
  apply le_of_tendsto ((hlim.sub tendsto_const_nhds).norm)
  filter_upwards [eventually_ge_atTop H] with N hHN
  exact htail H N hH hHN B hBK t ht hB M hM hz ω

end TiltedIsing.Impl.RG
