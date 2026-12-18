-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorReferenceComparison

import TiltedIsing.Impl.Sector.FreeCentralSectorAngularLogStencil
import TiltedIsing.Impl.Sector.FreeCentralSectorSymbolFamilies

/-! # Uniform far-cell comparison of the moving and fixed logarithms -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Set
open scoped Classical

noncomputable section

private theorem reference_angularLogFactor (σ : OpenDensitySimplex) (x : ℝ × ℝ) :
    freeSectorReferenceLogFactor (freeSectorNodeHessian σ) (freeSectorMomentumPoint x) =
      Real.log (freeSectorReflectedAngular σ x) / 2 := by
  simp only [freeSectorReferenceLogFactor, freeSectorReflectedAngular, freeSectorReferenceAngular,
    freeSectorMomentumPoint, Matrix.cons_val_zero, Matrix.cons_val_one, ← Circle.exp_neg, Circle.coe_exp]

private theorem freeSectorOffsetStencil_sub_three (f g h : ℝ × ℝ → ℝ) :
    freeSectorOffsetStencil (fun u => (f u - g u - h u) / 2) =
      (freeSectorOffsetStencil f - freeSectorOffsetStencil g - freeSectorOffsetStencil h) / 2 := by
  unfold freeSectorOffsetStencil
  ring

private theorem freeSectorOffsetMean_sub_three {f g h : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f freeSectorPrincipalSquare (volume.prod volume))
    (hg : IntegrableOn g freeSectorPrincipalSquare (volume.prod volume))
    (hh : IntegrableOn h freeSectorPrincipalSquare (volume.prod volume)) :
    freeSectorOffsetMean (fun u => (f u - g u - h u) / 2) =
      (freeSectorOffsetMean f - freeSectorOffsetMean g - freeSectorOffsetMean h) / 2 := by
  unfold freeSectorOffsetMean
  rw [integral_div]
  change _ * ((∫ u in freeSectorPrincipalSquare, (f - g - h) u ∂(volume.prod volume)) / 2) = _
  rw [integral_sub' (hf.sub hg) hh, integral_sub' hf hg]
  ring

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. On reciprocal cells whose centers
are separated from both nodes in mesh units, the moving logarithm and the
two translated fixed-symbol logarithms have integrable offset restrictions
and an inverse-cubic stencil error. The compact density family and shape
bound determine the same constant for every torus, twist, cell and pair of
densities. -/
theorem freeSectorReferenceFarStencilStatement : FreeSectorReferenceFarStencilStatement := by
  intro K hK H
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := freeSector_squaredAngular_bounds K hK
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := freeSector_reflectedAngular_bounds K hK
  let R₀ := max 1 (4 * max 1 H * Real.pi)
  let S := 4 * max 1 H * Real.pi
  let M₁ := (1 + Real.pi) * (1 + C₁ / c₁)
  let M₂ := (1 + Real.pi) * (1 + C₂ / c₂)
  let B := (M₁ * S) ^ 3 + 2 * (M₂ * S) ^ 3
  refine ⟨B, R₀, by dsimp [B, M₁, M₂, S]; positivity, le_max_left _ _, ?_⟩
  intro T hT ρ hρ σ hσ θ z hz hfar f
  let D := freeSectorNodeDistance ρ z
  let d := D / 2
  let x := freeSectorPrincipalAngles z
  let p := freeFermiMomentum ρ
  let R := freeSectorFarRadius T H
  have hn : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hD : 2 * R < D := by
    have h := (le_max_right 1 S).trans_lt hfar
    have he : 2 * R = S / (T.scale : ℝ) := by dsimp [R, S, freeSectorFarRadius]; ring
    rw [he, div_lt_iff₀ hn, mul_comm]
    exact h
  have hd : 0 < d := by dsimp [d]; linarith [freeSectorFarRadius_pos T H]
  have hz' : z ∈ freeSectorCharacterGrid T θ \ freeSectorNearGrid T ρ θ H :=
    Finset.mem_sdiff.mpr ⟨hz, fun h => (not_le_of_gt hD) (freeSectorNearGrid_iff_radius.mp h).2⟩
  have hx : freeSectorMomentumPoint x = z := freeSectorMomentumPoint_principalAngles z
  have hzero : freeSectorMomentumPoint 0 = 1 := by simp [freeSectorMomentumPoint]
  have hnear (v : ℝ × ℝ) (hv : ‖v‖ ≤ R) :
      d ≤ freeSectorNodeDistance ρ (freeSectorMomentumPoint (x + v)) := by
    rw [freeSectorMomentumPoint_add, hx]
    exact freeSectorNodeDistance_lower_far hz' v hv
  have hrefnear (q : ℝ × ℝ) (hq : q = p ∨ q = -p) (v : ℝ × ℝ) (hv : ‖v‖ ≤ R) :
      d ≤ freeSectorAngularDistance 0 (freeSectorMomentumPoint (x - q + v)) := by
    have he : freeSectorMomentumPoint (x - q + v) =
        freeSectorMomentumPoint (x + v) / freeSectorMomentumPoint q := by
      rw [show x - q + v = (x + v) + -q by abel, freeSectorMomentumPoint_add,
        freeSectorMomentumPoint_neg, div_eq_mul_inv]
    rw [he, freeSectorAngularDistance, hzero, div_one]
    change d ≤ freeSectorAngularDistance q (freeSectorMomentumPoint (x + v))
    apply (hnear v hv).trans
    rcases hq with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  obtain ⟨hs₁, hπ₁, hl₁, hj₁, hj₂, hj₃⟩ := h₁ ρ hρ
  obtain ⟨hs₂, hπ₂, hl₂, hk₁, hk₂, hk₃⟩ := h₂ σ hσ
  let g := fun u => Real.log (freeSectorSquaredAngular ρ (x + freeSectorReciprocalShift T u))
  let r := fun q u => Real.log (freeSectorReflectedAngular σ (x - q + freeSectorReciprocalShift T u))
  let E := fun v => freeSectorOffsetStencil v - freeSectorOffsetMean v
  have hg : IntegrableOn g freeSectorPrincipalSquare (volume.prod volume) ∧
      |E g| ≤ 2 * (M₁ * (R / d)) ^ 3 :=
    freeSector_angularLog_stencil_le T H hT hs₁ x _ hc₁ hC₁ hd hnear hπ₁ hl₁ hj₁ hj₂ hj₃
  have hr (q : ℝ × ℝ) (hq : q = p ∨ q = -p) :
      IntegrableOn (r q) freeSectorPrincipalSquare (volume.prod volume) ∧
        |E (r q)| ≤ 2 * (M₂ * (R / d)) ^ 3 :=
    freeSector_angularLog_stencil_le T H hT hs₂ (x - q) _ hc₂ hC₂ hd
      (hrefnear q hq) hπ₂ hl₂ hk₁ hk₂ hk₃
  have hr₁ := hr p (Or.inl rfl)
  have hr₂ := hr (-p) (Or.inr rfl)
  have hf : f = fun u => (g u - r p u - r (-p) u) / 2 := by
    funext u
    have he (q : ℝ × ℝ) : freeSectorMomentumPoint (x - q + freeSectorReciprocalShift T u) =
        freeSectorReciprocalCellPoint T z u / freeSectorMomentumPoint q := by
      rw [show x - q + freeSectorReciprocalShift T u =
        (x + freeSectorReciprocalShift T u) + -q by abel,
        freeSectorMomentumPoint_add, freeSectorMomentumPoint_neg,
        freeSectorMomentumPoint_add, hx, div_eq_mul_inv, freeSectorReciprocalCellPoint]
    have hg' : g u = 2 * freeSectorLogSymbol ρ (freeSectorReciprocalCellPoint T z u) := by
      simp only [g, freeSectorSquaredAngular, ← Complex.sq_norm, Real.log_pow, Nat.cast_ofNat,
        freeSectorMomentumPoint_add, hx, freeSectorReciprocalCellPoint, freeSectorLogSymbol]
    have hr' (q : ℝ × ℝ) : r q u / 2 =
        freeSectorReferenceLogFactor (freeSectorNodeHessian σ)
          (freeSectorReciprocalCellPoint T z u / freeSectorMomentumPoint q) := by
      rw [← he, reference_angularLogFactor]
    change freeSectorLogSymbol ρ _ -
      freeSectorReferenceLogFactor (freeSectorNodeHessian σ) (_ / freeSectorMomentumPoint p) -
      freeSectorReferenceLogFactor (freeSectorNodeHessian σ) (_ / freeSectorMomentumPoint (-p)) = _
    rw [← hr', ← hr', hg']
    ring
  refine ⟨?_, ?_⟩
  · rw [hf]
    simpa only [IntegrableOn, div_eq_mul_inv, mul_comm, Pi.sub_apply] using ((hg.1.sub hr₁.1).sub hr₂.1).const_mul (2 : ℝ)⁻¹
  · have he : E f = (E g - E (r p) - E (r (-p))) / 2 := by
      dsimp only [E]
      rw [hf, freeSectorOffsetStencil_sub_three, freeSectorOffsetMean_sub_three hg.1 hr₁.1 hr₂.1]
      ring
    change |E f| ≤ B * ((T.scale : ℝ) * D)⁻¹ ^ 3
    rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ (|E g| + |E (r p)| + |E (r (-p))|) / 2 :=
        div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) (by norm_num)
      _ ≤ (2 * (M₁ * (R / d)) ^ 3 + 2 * (M₂ * (R / d)) ^ 3 + 2 * (M₂ * (R / d)) ^ 3) / 2 :=
        div_le_div_of_nonneg_right (add_le_add (add_le_add hg.2 hr₁.2) hr₂.2) (by norm_num)
      _ = _ := by
        have he : R / d = S * ((T.scale : ℝ) * D)⁻¹ := by
          dsimp [R, d, S, freeSectorFarRadius]
          field_simp [hn.ne', (show 0 < D by dsimp [d] at hd; linarith).ne']
          norm_num
        rw [he]
        dsimp [B]
        ring

/-- The near-cell and far-cell estimates give the full compact-uniform
centered log comparison against the translated reference factors. -/
theorem freeSectorReferenceCenteredLogStatement : FreeSectorReferenceCenteredLogStatement :=
  freeSectorReferenceCenteredLogStatement_of_farStencil freeSectorReferenceFarStencilStatement

end

end TiltedIsing.Impl.RG

end
