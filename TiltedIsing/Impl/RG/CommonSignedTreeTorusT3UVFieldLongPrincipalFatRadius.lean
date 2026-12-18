-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformTorusFatCharts
import TiltedIsing.Impl.RG.TorusFatTransformationBallChart
import TiltedIsing.Impl.RG.HmsosRgMarkedWitnessBounds
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic

/-! # Fixed covering radius for principal patch selection -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Set AffineMap Filter Dimers
open scoped Topology

/-- A quotient pattern fat at a larger radius is fat at a smaller
positive radius with the same boundary set and area tolerance. This
lets the entropy-patch threshold be chosen using a fixed radius. -/
theorem rgIsFatTorusPattern_of_le_radius
    (T : RGTorusShape) (P : RGTorusPattern T)
    (ε r R : {x : ℝ // 0 < x}) (hrR : r.val ≤ R.val)
    (hfat : rgIsFatTorusPattern T P ε R) : rgIsFatTorusPattern T P ε r := by
  rcases hfat with ⟨U, B, hUB, ⟨centers, hU⟩, hArea⟩
  let small := {c | rgTorusBall T c r.val ⊆ U}
  refine ⟨U, B, hUB, ⟨small, ?_⟩, hArea⟩
  ext x
  simp only [rgTorusBallUnion, mem_iUnion, exists_prop]
  constructor
  · intro hx
    have hx' : x ∈ rgTorusBallUnion T centers R.val := hU ▸ hx
    simp only [rgTorusBallUnion, mem_iUnion, exists_prop] at hx'
    obtain ⟨c, hc, p, q, hp, hq, hd⟩ := hx'
    let f := diagonalEuclideanEquiv
    let t : ℝ := 1 - r.val / R.val
    let z := f.symm (lineMap (f q) (f p) t)
    have ht : 0 ≤ t := sub_nonneg.mpr ((div_le_iff₀ R.property).mpr (by simpa using hrR))
    have ht₁ : 0 < 1 - t := by dsimp [t]; linarith [div_pos r.property R.property]
    have hd' : dist (f q) (f p) < R.val := by
      rw [dist_comm, ← periodDistance_eq_orthonormal_dist]
      exact hd
    have hsmall : periodDistance true p z < r.val := by
      rw [periodDistance_eq_orthonormal_dist, dist_comm]
      change dist (f z) (f p) < r.val
      rw [show f z = lineMap (f q) (f p) t from f.apply_symm_apply _,
        dist_lineMap_right, Real.norm_eq_abs, abs_of_pos ht₁]
      have h := mul_lt_mul_of_pos_left hd' ht₁
      calc
        _ < (1 - t) * R.val := h
        _ = r.val := by dsimp [t]; field_simp [R.property.ne']; ring
    have hcenter : periodDistance true z q ≤ R.val - r.val := by
      rw [periodDistance_eq_orthonormal_dist]
      change dist (f z) (f q) ≤ R.val - r.val
      rw [show f z = lineMap (f q) (f p) t from f.apply_symm_apply _,
        dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht]
      calc
        _ ≤ t * R.val := mul_le_mul_of_nonneg_left hd'.le ht
        _ = R.val - r.val := by dsimp [t]; field_simp [R.property.ne']
    refine ⟨rgTorusProjection T z, ?_, p, z, hp, rfl, hsmall⟩
    intro y hy
    rw [rgTorusBall_eq_projection_image_of_lift T _ z r.val r.property rfl] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    have hv' := (mem_triangularBall_iff_periodDistance r.property).mp hv
    have htri : periodDistance true v q ≤ periodDistance true v z + periodDistance true z q := by
      simp only [periodDistance_eq_orthonormal_dist]
      exact dist_triangle _ _ _
    have hlarge : periodDistance true v q < R.val := by linarith
    rw [hU]
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, v, q, rfl, hq, hlarge⟩⟩
  · rintro ⟨c, hc, hx⟩
    exact hc hx

/-- Fix the entropy-patch cutoff before the temperature. Fat patterns
are passed to the original entropy theorem at the fixed covering radius. -/
theorem uvPrincipal_fatCharts_eventually_of_fixedRadius
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ᶠ β in atTop, let D := F.slice β
      ∀ (hβ : β ∈ D.betaRange) (w : LiquidHoneycombWeights)
        (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
        (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
        (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
        ∀ P : RGTorusPattern T, Q.torusFatPart T hT P ≠ 0 →
          ∃ chart : TorusFirstTreesInputChart P,
            (Fintype.card chart.selected.Residual : ℝ) ≤ η * P.1.card ∧
            (Fintype.card chart.selected.dual.Residual : ℝ) ≤ η * P.1.card ∧
            ∀ y : Fin 3 → ℂ, y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
              Real.exp ((freeDimerPressure w - η) * P.1.card) ≤
                ‖(chart.patchMatrix w y).det‖ := by
  let H := max 1 F.shapeConstant
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨ε, R, hpatch⟩ :=
    torusEntropyPatchesNode_uniformWeights_of_shape H hH hexistence hparity η hη
  obtain ⟨N, hpatch⟩ := hpatch ε R le_rfl le_rfl
  refine ⟨N, ?_⟩
  have heps := (tendsto_order.1 F.epsilon_tendsto_zero).2 ε.val ε.property
  have hrad := (tendsto_atTop.1 F.fatRadius_tendsto_top) (2 * R.val)
  filter_upwards [heps, hrad] with β heps hrad
  intro D hβ w ξ hξ Q T hT hN P hP
  have hshape := ((D.bounded_shape T hT).trans (F.shapeConstant_bound β hβ)).trans
    (le_max_right _ _ : F.shapeConstant ≤ H)
  have hfat := Q.torus_fat_shape T hT P hP
  have hfat' := rgIsFatTorusPattern_of_le_radius T P
    ⟨D.epsilon β, D.epsilon_pos β hβ⟩ R
    ⟨D.fatRadius β / 2, div_pos (D.fatRadius_pos β hβ) (by norm_num)⟩
    (by dsimp; linarith) hfat
  have hfat'' := rgIsFatTorusPattern_mono_epsilon T P
    ⟨D.epsilon β, D.epsilon_pos β hβ⟩ ε R heps.le hfat'
  obtain ⟨a, b, n, t, S, ST, hn, hblack, hwhite, hST, hchart, hres, hdual, hgain⟩ :=
    hpatch w T hshape hN P hfat''
  refine ⟨⟨a, b, n, t, S, hn, hblack, hwhite, hchart⟩, hres, hdual, ?_⟩
  intro y hy₀ hy₁ hy₂
  simpa only [TorusFirstTreesInputChart.patchMatrix, hST] using (hgain y hy₀ hy₁ hy₂).1

end TiltedIsing.Impl.RG.Packet3
