-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalFatGeometry

/-! # One common error for canonical fat geometry and rooted entropy

§4.1.1 [`sec:canonical-extension`]. Absorbing the planar/periodic union's
factor two enlarges the same vanishing error used in the geometric clause.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Filter Topology
noncomputable section

/-- The fat geometry and rooted-count clauses hold with one common
vanishing rate and an absolute C/n correction, §4.1.1 [`sec:canonical-extension`]. -/
theorem canonicalCompletion_geometryAndCount :
    ∃ (C : ℝ) (ε : ℝ → ℝ), 0 < C ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      ∀ᶠ β : ℝ in atTop, ∃ (hR : 2 ≤ historyRadius β)
        (hε : 0 < ε β) (hr : 0 < historyRadius β / 2),
        ∀ (n Θ₁ Θ₂ : ℕ+), 1000 ≤ (n : ℕ) →
        (∀ (P : Finset (PeriodicTile n Θ₁ Θ₂)),
          ((honeycombTorus n Θ₁ Θ₂).induce
            (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
          (canonicalCoefficients K hK β hR P).2.2 ≠ 0 →
          historyBudget β ≤ P.card ∧
            IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)
              ⟨ε β,hε⟩ ⟨historyRadius β / 2,hr⟩) ∧
        ∀ (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ+),
          (rootedCanonicalFatPatterns K hK β hR n Θ₁ Θ₂ root s).Finite ∧
          ((rootedCanonicalFatPatterns K hK β hR n Θ₁ Θ₂ root s).ncard : ℝ) ≤
            Real.exp ((ε β+C/(n : ℕ))*(s : ℕ)) := by
  obtain ⟨c,C,D,C₀,ε,hc,hC,hD,hC₀,hlim,he⟩ := mixedEnvelopes
  let ε' := fun β => ε β+1/Real.sqrt β
  have hlim' : Tendsto ε' atTop (𝓝 0) := by
    have hh : Tendsto (fun β : ℝ => 1/Real.sqrt β) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    simpa only [ε',add_zero] using hlim.add hh
  refine ⟨3*D,ε',by positivity,hlim',?_⟩
  intro K hK
  filter_upwards [he,eventually_gt_atTop (0 : ℝ)] with β hβ hβpos
  obtain ⟨hR,hε,hr,hp,ht⟩ := hβ
  have hle : ε β ≤ ε' β := by
    dsimp [ε']
    exact le_add_of_nonneg_right (by positivity)
  have hε' : 0 < ε' β := hε.trans_le hle
  refine ⟨hR,hε',hr,?_⟩
  intro n Θ₁ Θ₂ hn
  refine ⟨?_,?_⟩
  · intro P hc hf
    obtain ⟨hsize,hfat⟩ := canonicalCoefficients_fatGeometry_of_envelopes K hK
      β c C D (ε β) C₀ hR hε hr hp ht hn P hc hf
    obtain ⟨A,E,hW,hA,harea⟩ := hfat
    exact ⟨hsize,A,E,hW,hA,harea.trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl)⟩
  · intro root s
    let a := quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) root
    let r := sortingRotateHex (sortingRotateHex a)
    have hroot : quotientHex (diagonalLattice n Θ₁ Θ₂) (sortingRotateHex r) = root := by
      rw [show sortingRotateHex r = a from sortingRotateHex_cube a]
      exact quotientHexRepresentative_spec _ _
    have hh := canonicalFatEntropy_of_envelopes K hK β c C D (ε β) C₀ hβpos hD.le
      hR hε hr hp ht (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) hn r s
    simpa only [hroot,ε'] using hh

end
end TiltedIsing.Impl.RG
