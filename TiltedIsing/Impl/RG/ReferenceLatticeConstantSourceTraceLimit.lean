-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeZeroBubbleTail
public import TiltedIsing.Impl.RG.ReferenceLatticeOddTrace

/-! # Ultraviolet limits of constant-source power traces -/

public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- The quadratic cutoff trace is the zero-transfer bubble times the area. -/
theorem referenceLattice_quadratic_trace_eq_volume_mul_bubble
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) :
    (∑ k : ReferenceLatticeRetainedMode χ B hB N,
      referenceLatticeRawPropagatorMultiplier χ B N ω k.1 ^ 2) =
      (referenceLatticeVolume B : ℂ) * referenceLatticeTorusBubble χ B hB N ω 0 := by
  have hv : (referenceLatticeVolume B : ℂ) ≠ 0 := by
    exact_mod_cast ((referenceLatticeVolume_pos B hB).ne')
  simp [referenceLatticeTorusBubble, hv, pow_two]

/-- The radially regularized quadratic trace converges at each fixed lattice. -/
theorem referenceLattice_quadratic_trace_tendsto
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (ω : Bool) : ∃ c : ℂ,
    Tendsto (fun N : ℕ => ∑ k : ReferenceLatticeRetainedMode χ B hB N,
      referenceLatticeRawPropagatorMultiplier χ B N ω k.1 ^ 2) atTop (𝓝 c) := by
  obtain ⟨c, hc⟩ := referenceLatticeTorusBubble_zero_tendsto χ B hB ω
  refine ⟨(referenceLatticeVolume B : ℂ) * c, ?_⟩
  simpa only [referenceLattice_quadratic_trace_eq_volume_mul_bubble] using
    hc.const_mul (referenceLatticeVolume B : ℂ)

/-- Every positive power trace converges at fixed lattice. The quadratic case
uses the radial prescription; higher powers converge absolutely. -/
theorem referenceLattice_positive_trace_tendsto
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (ω : Bool) (r : ℕ) (hr : 0 < r) : ∃ c : ℂ,
    Tendsto (fun N : ℕ => ∑ k : ReferenceLatticeRetainedMode χ B hB N,
      referenceLatticeRawPropagatorMultiplier χ B N ω k.1 ^ r) atTop (𝓝 c) := by
  by_cases h : 2 < r
  · exact ⟨_, referenceLattice_raw_trace_tendsto_uncut χ B hB ω r h⟩
  · have hr12 : r = 1 ∨ r = 2 := by omega
    rcases hr12 with rfl | rfl
    · refine ⟨0, ?_⟩
      simpa only [referenceLattice_odd_raw_trace_eq_zero χ B hB _ ω 1 (by decide)]
        using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    · exact referenceLattice_quadratic_trace_tendsto χ B hB ω

/-- The fixed-lattice power traces admit a common family of limits at every
positive order. -/
theorem referenceLattice_positive_trace_limits
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (ω : Bool) : ∃ c : ℕ → ℂ, ∀ r, 0 < r →
    Tendsto (fun N : ℕ => ∑ k : ReferenceLatticeRetainedMode χ B hB N,
      referenceLatticeRawPropagatorMultiplier χ B N ω k.1 ^ r) atTop (𝓝 (c r)) := by
  classical
  have h : ∀ r : ℕ, ∃ c : ℂ, 0 < r →
      Tendsto (fun N : ℕ => ∑ k : ReferenceLatticeRetainedMode χ B hB N,
        referenceLatticeRawPropagatorMultiplier χ B N ω k.1 ^ r) atTop (𝓝 c) := by
    intro r
    by_cases hr : 0 < r
    · obtain ⟨c, hc⟩ := referenceLattice_positive_trace_tendsto χ B hB ω r hr
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun hp => False.elim (hr hp)⟩
  choose c hc using h
  exact ⟨c, hc⟩

end TiltedIsing.Impl.RG
