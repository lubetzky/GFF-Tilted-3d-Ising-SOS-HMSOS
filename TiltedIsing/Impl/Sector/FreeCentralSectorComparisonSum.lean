-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorComparisonAnnuli
public import TiltedIsing.Impl.Sector.FreeCentralSectorComparisonStencil

/-! # Summing the local logarithmic comparison on reciprocal cells -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped Classical

noncomputable section

/-- The Fourier sum minus its cell means is the Fourier sum minus the
volume times the normalized integral on the Fourier torus. -/
theorem freeSector_centeredGridSum_eq (T : RGTorusShape) (θ : Circle × Circle)
    (f : Circle × Circle → ℝ) (hf : Measurable f)
    (hi : Integrable (f ∘ freeSectorAngularPoint) freeSectorAngularVolume) :
    (∑ z ∈ freeSectorCharacterGrid T θ,
      (f z - freeSectorOffsetMean (f ∘ freeSectorReciprocalCellPoint T z))) =
        (∑ z ∈ freeSectorCharacterGrid T θ, f z) -
          freeSectorVolume T * freeSectorOffsetMean (f ∘ freeSectorMomentumPoint) := by
  let μ := ((volume : Measure ℝ).prod volume).restrict freeSectorPrincipalSquare
  have hc (z : Circle × Circle) (hz : z ∈ freeSectorCharacterGrid T θ) :
      Integrable (f ∘ freeSectorReciprocalCellPoint T z) μ :=
    freeSector_integrable_reciprocalCell T hz hf hi
  rw [Finset.sum_sub_distrib]
  congr 1
  simp only [freeSectorOffsetMean, Function.comp_apply, ← Finset.mul_sum]
  have hsum := integral_finsetSum (μ := μ) (freeSectorCharacterGrid T θ) hc
  simp only [Function.comp_apply] at hsum
  rw [← hsum]
  have he : (fun u => ∑ z ∈ freeSectorCharacterGrid T θ, f (freeSectorReciprocalCellPoint T z u)) =
      (fun u => ∑ z : ↥(freeSectorCharacterGrid T θ),
        f (freeSectorReciprocalCellPoint T z.1 u)) := by
    funext u
    exact (Finset.sum_coe_sort _ _).symm
  rw [he, freeSector_integral_reciprocalCellSum T θ f hf hi]
  ring

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. With a cutoff of (R) mesh units,
the near-cell error is multiplied by at most a quadratic count in (R)
and the far-cell error has total coefficient of order (R^{-1}).
The shape bound determines the count constant. -/
theorem freeSector_centeredGridSum_le_of_cell_bounds (H : ℝ) (T : RGTorusShape)
    (hshape : rgTorusShapeNorm T ≤ H) (θ : Circle × Circle) (ρ : OpenDensitySimplex)
    (f : Circle × Circle → ℝ) {R e B : ℝ} (hR : 1 ≤ R) (he : 0 ≤ e) (hB : 0 ≤ B)
    (hnear : ∀ z ∈ freeSectorCharacterGrid T θ,
      (T.scale : ℝ) * freeSectorNodeDistance ρ z ≤ R →
      |freeSectorOffsetStencil (f ∘ freeSectorReciprocalCellPoint T z) -
        freeSectorOffsetMean (f ∘ freeSectorReciprocalCellPoint T z)| ≤ e)
    (hfar : ∀ z ∈ freeSectorCharacterGrid T θ,
      R < (T.scale : ℝ) * freeSectorNodeDistance ρ z →
      |freeSectorOffsetStencil (f ∘ freeSectorReciprocalCellPoint T z) -
        freeSectorOffsetMean (f ∘ freeSectorReciprocalCellPoint T z)| ≤
          B * ((T.scale : ℝ) * freeSectorNodeDistance ρ z)⁻¹ ^ 3) :
    let A := 2 * (2 * max 1 H / Real.pi + 4) ^ 2
    |(∑ z ∈ freeSectorCharacterGrid T θ,
      (f z - freeSectorOffsetMean (f ∘ freeSectorReciprocalCellPoint T z)))| ≤
        A * R ^ 2 * e + B * (9 * A / R) := by
  let A := 2 * (2 * max 1 H / Real.pi + 4) ^ 2
  let G := freeSectorCharacterGrid T θ
  let d := fun z => (T.scale : ℝ) * freeSectorNodeDistance ρ z
  let U := G.filter (fun z => d z ≤ R)
  have hU : U ⊆ G := Finset.filter_subset _ _
  have hS : G \ U = G.filter (fun z => R < d z) := by
    ext z
    simp only [U, Finset.mem_sdiff, Finset.mem_filter]
    exact ⟨fun ⟨hz, h⟩ => ⟨hz, lt_of_not_ge (fun hd => h ⟨hz, hd⟩)⟩,
      fun ⟨hz, h⟩ => ⟨hz, fun hn => h.not_ge hn.2⟩⟩
  have hsum : (∑ z ∈ G \ U,
      |freeSectorOffsetStencil (f ∘ freeSectorReciprocalCellPoint T z) -
        freeSectorOffsetMean (f ∘ freeSectorReciprocalCellPoint T z)|) ≤ B * (9 * A / R) := calc
    _ ≤ ∑ z ∈ G \ U, B * (d z)⁻¹ ^ 3 := by
      rw [hS]
      exact Finset.sum_le_sum fun z hz => hfar z (Finset.mem_filter.mp hz).1
        (Finset.mem_filter.mp hz).2
    _ = B * ∑ z ∈ G.filter (fun z => R < d z), (d z)⁻¹ ^ 3 := by rw [hS, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (freeSector_scaledNode_inv_cube_tail_le H T hshape θ ρ hR) hB
  exact (freeSector_centeredGridSum_le_of_stencil T θ f U hU (fun z hz =>
    hnear z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2) hsum).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right
        (freeSector_scaledNodeBall_card_le H T hshape θ ρ hR) he) _)

end

end TiltedIsing.Impl.RG

end
