-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorTiltLiquid

/-! # The density of a liquid free symbol -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Matrix

noncomputable section

private theorem liquidRootAngles_sin_add (w : LiquidHoneycombWeights) :
    Real.sin (liquidRootAngle₁ w + liquidRootAngle₂ w) =
      -(w.a * Real.sin (liquidRootAngle₂ w) / w.b) := by
  obtain ⟨hre, him⟩ := liquidRootAngles_triangleRelations w
  rw [Real.sin_add, ← neg_div]
  apply (eq_div_iff w.b_pos.ne').mpr
  linear_combination Real.sin (liquidRootAngle₂ w) * hre +
    Real.cos (liquidRootAngle₂ w) * him

/-- The two liquid node angles sum to more than half a turn. -/
theorem freeSectorLiquidRootAngles_add_gt_pi (w : LiquidHoneycombWeights) :
    Real.pi < liquidRootAngle₁ w + liquidRootAngle₂ w := by
  have hpos := liquidRootAngles_mem_Ioo w
  have hs := (liquidRootAngle₂_cos_sin w).2
  by_contra! h
  have hs' := Real.sin_nonneg_of_nonneg_of_le_pi (add_nonneg hpos.1.1.le hpos.2.1.le) h
  rw [liquidRootAngles_sin_add] at hs'
  exact (not_lt_of_ge hs') (neg_neg_of_pos (div_pos (mul_pos w.a_pos hs) w.b_pos))

/-- The density of a strict liquid weight triangle, in terms of its two
prescribed node angles. The same formula applies to the tilted weights. -/
def freeSectorDensityOfLiquidWeights (w : LiquidHoneycombWeights) : OpenDensitySimplex := by
  let x := liquidRootAngle₁ w
  let y := liquidRootAngle₂ w
  let ρ : Fin 3 → ℝ := ![(x + y - Real.pi) / Real.pi,
    (Real.pi - y) / Real.pi, (Real.pi - x) / Real.pi]
  refine ⟨ρ, ?_, ?_⟩
  · intro i
    have hangle := liquidRootAngles_mem_Ioo w
    fin_cases i
    · exact div_pos (sub_pos.mpr (freeSectorLiquidRootAngles_add_gt_pi w)) Real.pi_pos
    · exact div_pos (sub_pos.mpr hangle.2.2) Real.pi_pos
    · exact div_pos (sub_pos.mpr hangle.1.2) Real.pi_pos
  · rw [Fin.sum_univ_three]
    dsimp [ρ]
    field_simp [Real.pi_ne_zero]
    ring

/-- The prescribed node at this density is the positive-first-coordinate liquid root. -/
theorem freeSectorDensityOfLiquidWeights_root (w : LiquidHoneycombWeights) :
    freeFermiMomentum (freeSectorDensityOfLiquidWeights w) = liquidRootPlus w := by
  apply Prod.ext
  · change Real.pi * (1 - (Real.pi - liquidRootAngle₁ w) / Real.pi) = liquidRootAngle₁ w
    field_simp [Real.pi_ne_zero]
    ring
  · change -Real.pi * (1 - (Real.pi - liquidRootAngle₂ w) / Real.pi) = -liquidRootAngle₂ w
    field_simp [Real.pi_ne_zero]
    ring

/-- The sine weights of the recovered density are the given weights in the
normalization where the constant symbol coefficient equals one. -/
theorem freeSectorDensityOfLiquidWeights_weights (w : LiquidHoneycombWeights) :
    freeWeights (freeSectorDensityOfLiquidWeights w) = ![1, w.b / w.a, w.c / w.a] := by
  let x := liquidRootAngle₁ w
  let y := liquidRootAngle₂ w
  let ρ := freeSectorDensityOfLiquidWeights w
  have h₀ : Real.sin (Real.pi * ρ.1 0) = w.a * Real.sin y / w.b := by
    have harg : Real.pi * ρ.1 0 = x + y - Real.pi := by
      change Real.pi * ((x + y - Real.pi) / Real.pi) = _
      field_simp [Real.pi_ne_zero]
    rw [harg, Real.sin_sub_pi, show Real.sin (x + y) = _ from liquidRootAngles_sin_add w,
      neg_neg]
  have h₁ : Real.sin (Real.pi * ρ.1 1) = Real.sin y := by
    have harg : Real.pi * ρ.1 1 = Real.pi - y := by
      change Real.pi * ((Real.pi - y) / Real.pi) = _
      field_simp [Real.pi_ne_zero]
    rw [harg, Real.sin_pi_sub]
  have h₂ : Real.sin (Real.pi * ρ.1 2) = Real.sin x := by
    have harg : Real.pi * ρ.1 2 = Real.pi - x := by
      change Real.pi * ((Real.pi - x) / Real.pi) = _
      field_simp [Real.pi_ne_zero]
    rw [harg, Real.sin_pi_sub]
  have hs : 0 < Real.sin y := (liquidRootAngle₂_cos_sin w).2
  have him : w.b * Real.sin x = w.c * Real.sin y := (liquidRootAngles_triangleRelations w).2
  ext i
  fin_cases i
  · rfl
  · change Real.sin (Real.pi * ρ.1 1) / Real.sin (Real.pi * ρ.1 0) = w.b / w.a
    rw [h₀, h₁]
    field_simp [w.a_pos.ne', w.b_pos.ne', hs.ne']
  · change Real.sin (Real.pi * ρ.1 2) / Real.sin (Real.pi * ρ.1 0) = w.c / w.a
    rw [h₀, h₂]
    field_simp [w.a_pos.ne', w.b_pos.ne', hs.ne']
    linear_combination him

/-- The nonconstant coefficients of real liquid symbols with constant coefficient one. -/
def freeSectorLiquidPairDomain : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ 1 < p.1 + p.2 ∧ p.1 < 1 + p.2 ∧ p.2 < 1 + p.1}

/-- The scale-normalized liquid weight structure for a pair on the strict triangle. -/
def freeSectorLiquidPairWeights (p : ↥freeSectorLiquidPairDomain) : LiquidHoneycombWeights := by
  let m := max 1 (max p.1.1 p.1.2)
  have hm : 0 < m := zero_lt_one.trans_le (le_max_left _ _)
  have h := p.2
  exact
    { a := 1 / m
      b := p.1.1 / m
      c := p.1.2 / m
      a_pos := div_pos one_pos hm
      b_pos := div_pos h.1 hm
      c_pos := div_pos h.2.1 hm
      a_lt := by rw [← add_div]; exact div_lt_div_of_pos_right h.2.2.1 hm
      b_lt := by rw [← add_div]; exact div_lt_div_of_pos_right h.2.2.2.1 hm
      c_lt := by rw [← add_div]; exact div_lt_div_of_pos_right h.2.2.2.2 hm
      max_eq_one := by
        rw [max_div_div_right hm.le, max_div_div_right hm.le]
        exact div_self hm.ne' }

/-- The density of a liquid pair in the unit constant-coefficient gauge. -/
def freeSectorLiquidPairDensity (p : ↥freeSectorLiquidPairDomain) : OpenDensitySimplex :=
  freeSectorDensityOfLiquidWeights (freeSectorLiquidPairWeights p)

/-- The recovered density gives precisely the two nonconstant coefficients of the liquid pair. -/
theorem freeSectorLiquidPairDensity_weights (p : ↥freeSectorLiquidPairDomain) :
    freeWeights (freeSectorLiquidPairDensity p) = ![1, p.1.1, p.1.2] := by
  rw [freeSectorLiquidPairDensity, freeSectorDensityOfLiquidWeights_weights]
  let m := max 1 (max p.1.1 p.1.2)
  have hm : 0 < m := zero_lt_one.trans_le (le_max_left _ _)
  ext i
  fin_cases i
  · rfl
  · change (p.1.1 / m) / (1 / m) = p.1.1
    field_simp [hm.ne']
  · change (p.1.2 / m) / (1 / m) = p.1.2
    field_simp [hm.ne']

/-- Every real strict liquid symbol with constant coefficient one is a
density-matched free symbol. This specializes to the liquid logarithmic tilts. -/
theorem freeSector_exists_density_of_liquidWeights (w : Fin 3 → ℝ)
    (h0 : w 0 = 1) (hb : 0 < w 1) (hc : 0 < w 2)
    (ha_lt : 1 < w 1 + w 2) (hb_lt : w 1 < 1 + w 2) (hc_lt : w 2 < 1 + w 1) :
    ∃ ρ : OpenDensitySimplex, freeWeights ρ = w := by
  let p : ↥freeSectorLiquidPairDomain := ⟨(w 1, w 2), hb, hc, ha_lt, hb_lt, hc_lt⟩
  refine ⟨freeSectorLiquidPairDensity p, ?_⟩
  rw [freeSectorLiquidPairDensity_weights]
  ext i
  fin_cases i
  · exact h0.symm
  · rfl
  · rfl

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. For the same uniform liquid
threshold, the tilted weights have an exact density representation on
the project carrier, so the free Fourier estimate can be evaluated at
the shifted density. -/
theorem freeSector_exists_tiltedDensity (K : Set OpenDensitySimplex) (hK : IsCompact K) (H : ℝ) :
    ∃ N₀ : ℕ, ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
      ∀ ρ ∈ K, ∀ t : ℝ × ℝ, ‖t‖ ≤ 1 →
        ∃ ρ' : OpenDensitySimplex, freeWeights ρ' = freeSectorTiltedWeights T ρ t := by
  obtain ⟨N₀, h⟩ := freeSectorTiltedWeights_liquid K hK H
  refine ⟨N₀, fun T hN hT ρ hρ t ht => ?_⟩
  obtain ⟨h0, hb, hc, ha', hb', hc'⟩ := h T hN hT ρ hρ t ht
  exact freeSector_exists_density_of_liquidWeights _ h0 hb hc ha' hb' hc'

end

end TiltedIsing.Impl.RG

end
