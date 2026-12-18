-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
public import TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure
import Mathlib.Tactic

/-! # The Steiner weight under the dyadic stretch of the torus

The reference model in lattice units lives on
the torus of side `2^t L` and is the stretch by `λ = 2^t` of the reference
model in adapted units (side `L`). The stretch `[y] ↦ [λ y]` multiplies
torus distances by `λ`, hence the Steiner weight of stretched
positions at exponent `κ` is at most `λ²` times the weight of the original
positions at exponent `√λ κ`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The stretch `[y] ↦ [2^t y]` from the torus of side `L` onto the torus of
side `2^t L`. -/
@[expose] noncomputable def referenceUV_torusStretch (L : ℝ) (hL : 0 < L) (t : ℕ) :
    ReferenceUVSquareTorus L ≃ ReferenceUVSquareTorus ((2 : ℝ) ^ t * L) :=
  let e := (AddCircle.equivAddCircle L ((2 : ℝ) ^ t * L) hL.ne'
    (mul_pos (by positivity) hL).ne').toEquiv
  e.prodCongr e

theorem referenceUV_torusStretch_toSquareTorus (L : ℝ) (hL : 0 < L) (t : ℕ) (y : ℝ × ℝ) :
    referenceUV_torusStretch L hL t (referenceUV_toSquareTorus L y) =
      referenceUV_toSquareTorus ((2 : ℝ) ^ t * L) ((2 : ℝ) ^ t • y) := by
  have hL0 := hL.ne'
  simp only [referenceUV_torusStretch, referenceUV_toSquareTorus, Equiv.prodCongr_apply,
    Prod.map_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv,
    AddCircle.equivAddCircle_apply_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine Prod.ext (congrArg _ ?_) (congrArg _ ?_) <;> field_simp

private theorem addCircle_norm_stretch (L : ℝ) (hL : 0 < L) (t : ℕ) (x : AddCircle L) :
    ‖AddCircle.equivAddCircle L ((2 : ℝ) ^ t * L) hL.ne' (mul_pos (by positivity) hL).ne' x‖ =
      (2 : ℝ) ^ t * ‖x‖ := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    have h2 : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    rw [AddCircle.equivAddCircle_apply_mk, AddCircle.norm_eq, AddCircle.norm_eq]
    have he : ((2 : ℝ) ^ t * L)⁻¹ * (y * (L⁻¹ * ((2 : ℝ) ^ t * L))) = L⁻¹ * y := by
      field_simp
    have hy : y * (L⁻¹ * ((2 : ℝ) ^ t * L)) = (2 : ℝ) ^ t * y := by
      field_simp
    rw [he, hy, show (2 : ℝ) ^ t * |y - round (L⁻¹ * y) * L| =
      |(2 : ℝ) ^ t * (y - round (L⁻¹ * y) * L)| by rw [abs_mul, abs_of_pos h2]]
    congr 1
    ring

/-- The stretch multiplies torus distances by `2^t`. -/
theorem referenceUV_torusStretch_dist (L : ℝ) (hL : 0 < L) (t : ℕ)
    (a b : ReferenceUVSquareTorus L) :
    dist (referenceUV_torusStretch L hL t a) (referenceUV_torusStretch L hL t b) =
      (2 : ℝ) ^ t * dist a b := by
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ t := by positivity
  rw [dist_eq_norm, dist_eq_norm]
  set E := AddCircle.equivAddCircle L ((2 : ℝ) ^ t * L) hL.ne' (mul_pos (by positivity) hL).ne'
  have hs : referenceUV_torusStretch L hL t a - referenceUV_torusStretch L hL t b =
      (E (a - b).1, E (a - b).2) := by
    simp only [referenceUV_torusStretch, Equiv.prodCongr_apply,
      AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, Prod.fst_sub, Prod.snd_sub, map_sub, E]
    rfl
  rw [hs, Prod.norm_def, Prod.norm_def, addCircle_norm_stretch L hL t,
    addCircle_norm_stretch L hL t,
    mul_max_of_nonneg _ _ h2]

/-- **The Steiner weight of stretched positions.** For `κ ≥ 0`, the torus
Steiner weight on the side `2^t L` of the stretched positions `2^t y` at
exponent `κ` is at most `(2^t)²` times the weight on the side `L` of `y` at
exponent `√(2^t) κ`. -/
theorem referenceUV_torusSteinerWeight_stretch_le {I : Type*} [Fintype I] [Nonempty I]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (t : ℕ) [Fact (0 < (2 : ℝ) ^ t * L)]
    (κ : ℝ) (hκ : 0 ≤ κ) (y : I → ℝ × ℝ) :
    referenceUV_torusSteinerWeight ((2 : ℝ) ^ t * L) κ ((2 : ℝ) ^ t • y) ≤
      ENNReal.ofReal (((2 : ℝ) ^ t) ^ 2) *
        referenceUV_torusSteinerWeight L (Real.sqrt ((2 : ℝ) ^ t) * κ) y := by
  classical
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
  let e := referenceUV_torusStretch L hL t
  let X : Finset (ReferenceUVSquareTorus L) :=
    Finset.univ.image fun i => referenceUV_toSquareTorus L (y i)
  have hX : X.Nonempty := Finset.univ_nonempty.image _
  have hmap : (Finset.univ.image fun i =>
      referenceUV_toSquareTorus ((2 : ℝ) ^ t * L) (((2 : ℝ) ^ t • y) i)) =
      X.map e.toEmbedding := by
    rw [Finset.map_eq_image, Finset.image_image]
    apply Finset.image_congr
    intro i _
    simp only [Function.comp_apply, Equiv.coe_toEmbedding, e, Pi.smul_apply]
    rw [referenceUV_torusStretch_toSquareTorus]
  have H := referenceUV_steinerWeight_map_le e ((2 : ℝ) ^ t) h1
    (fun a b => (referenceUV_torusStretch_dist L hL t a b).le) κ hκ X hX
  unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  convert H using 2

end TiltedIsing.Impl.RG
