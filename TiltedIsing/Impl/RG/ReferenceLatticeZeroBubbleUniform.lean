-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeZeroBubbleTail

/-! # Uniform cutoff convergence of the zero-transfer bubble -/

public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped Topology

/-- The finite zero-transfer bubbles form a uniformly Cauchy family over a
compact set of unit-determinant shapes and all dilations at least one. -/
theorem referenceLatticeTorusBubble_zero_uniform_cauchy
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, |B.det| = 1) :
    ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t → ∀ hB : (t • B).det ≠ 0, ∀ ω : Bool,
      dist (referenceLatticeTorusBubble χ (t • B) hB H ω 0)
        (referenceLatticeTorusBubble χ (t • B) hB N ω 0) < ε := by
  have hd : ∀ B ∈ K, B.det ≠ 0 := by
    intro B hBK hz
    have := hdet B hBK
    simp [hz] at this
  obtain ⟨a, C, ha, hC, hb⟩ :=
    referenceLattice_compact_zeroShellRectangle_sub_le χ K hK hd
  have hscale : Tendsto (fun H : ℕ => (2 : ℝ) ^ ((H : ℤ) + 1) * a) atTop atTop := by
    have ht := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).atTop_mul_const
      (show 0 < 2 * a by positivity)
    convert ht using 1
    ext H
    simp [zpow_add₀, zpow_natCast]
    ring
  have htail : Tendsto (fun H : ℕ => 2 * C *
      ((2 : ℝ) ^ ((H : ℤ) + 1) * a)⁻¹) atTop (𝓝 0) := by
    simpa using hscale.inv_tendsto_atTop.const_mul (2 * C)
  intro ε hε
  obtain ⟨H₁, hH₁⟩ := Filter.eventually_atTop.mp (hscale.eventually_ge_atTop 1)
  obtain ⟨H₂, hH₂⟩ := Filter.eventually_atTop.mp (htail.eventually (gt_mem_nhds hε))
  refine ⟨max H₁ H₂, ?_⟩
  intro H N hH hHN B hBK t ht hB ω
  rcases eq_or_lt_of_le hHN with rfl | hHN
  · simp [hε]
  obtain ⟨M, hM, hrect⟩ := referenceLatticeTorusBubble_exists_shellRectangle χ (t • B) hB
  have hs : (2 : ℝ) ^ ((H : ℤ) + 1) * a ≤
      (2 : ℝ) ^ ((H : ℤ) + 1) * (t * a) := by
    gcongr
    nlinarith
  have hspos : 0 < (2 : ℝ) ^ ((H : ℤ) + 1) * a := by positivity
  have hscale' : 1 ≤ (2 : ℝ) ^ ((H : ℤ) + 1) * (t * a) :=
    (hH₁ H (le_trans (le_max_left _ _) hH)).trans hs
  have htbound := hb B hBK t (by linarith) hB N H M ω hHN hscale'
  rw [hrect N ω 0, hrect H ω 0,
    ← referenceLattice_zeroShellRectangle_stable χ (t • B) hB M H N hHN.le ω]
  rw [dist_comm, dist_eq_norm]
  apply lt_of_le_of_lt htbound
  apply lt_of_le_of_lt ?_ (hH₂ H (le_trans (le_max_right _ _) hH))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [one_div] using one_div_le_one_div_of_le hspos hs

/-- The fixed-lattice zero-bubble limits are approached uniformly in the
compact shape family and in every dilation at least one. -/
theorem referenceLatticeTorusBubble_zero_uniform_limit
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, |B.det| = 1) :
    ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t → ∀ hB : (t • B).det ≠ 0, ∀ ω : Bool,
      ∀ c : ℂ, Tendsto (fun N : ℕ => referenceLatticeTorusBubble χ (t • B) hB N ω 0)
        atTop (𝓝 c) →
      dist (referenceLatticeTorusBubble χ (t • B) hB H ω 0) c < ε := by
  intro ε hε
  obtain ⟨H₀, hH₀⟩ := referenceLatticeTorusBubble_zero_uniform_cauchy χ K hK hdet
    (ε / 2) (by linarith)
  refine ⟨H₀, ?_⟩
  intro H hH B hBK t ht hB ω c hc
  have hd : dist (referenceLatticeTorusBubble χ (t • B) hB H ω 0) c ≤ ε / 2 := by
    apply le_of_tendsto (tendsto_const_nhds.dist hc)
    filter_upwards [eventually_ge_atTop H] with N hN
    exact le_of_lt (hH₀ H N hH hN B hBK t ht hB ω)
  linarith

end TiltedIsing.Impl.RG
