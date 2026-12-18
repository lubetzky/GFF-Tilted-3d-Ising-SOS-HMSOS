-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopNativeEndpoint
public import TiltedIsing.Impl.Reference.GMT20UVKineticWrap
import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuarticTracePinned
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticeWeight
import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import Mathlib.Tactic

/-! # Second displacement moment of the pinned C.3 UV coefficients -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters

/-- The full signed coefficient restored and then reanchored in the
central square is supported inside that square at every occurrence. -/
theorem nativeUVC3TopCoefficient_central_ae {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w)
    (hv : Continuous (nativeUVTorusPotential L w hL hw))
    (top : NativeUVC3TopDilation) (h M : ℕ) (χ : Fin q → Bool) (β : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin q) :
    ∀ᵐ x ∂(nativeUVC3TopCoefficient L w hL hw top h M r χ β j).variation,
      x j = 0 ∧ ∀ i, ‖x i‖ ≤ L/2 := by
  let W := nativeUVC3TopFullCoefficient (r := r) L hL (nativeUVTorusPotential L w hL hw)
    top h M χ β j
  let U := nativeUVC3TopCoefficient L w hL hw top h M r χ β j
  have hWrap : referenceUV_wrappedCoefficientReanchor L j W = (L : ℂ)^2 • U :=
    nativeUVC3TopFullCoefficient_wrapped_eq_pinned L hL _ hv χ β top h M j j
  have hDom := referenceUV_wrappedCoefficientReanchor_variation_le L j W
  rw [hWrap] at hDom
  have hSquare : MeasurableSet {x : (Fin f ⊕ Fin q) → ℝ × ℝ | ∀ i, ‖x i‖ ≤ L/2} := by
    have hset : {x : (Fin f ⊕ Fin q) → ℝ × ℝ | ∀ i, ‖x i‖ ≤ L/2} =
        ⋂ i : Fin f ⊕ Fin q, {x | ‖x i‖ ≤ L/2} := by
      ext x
      simp
    rw [hset]
    exact MeasurableSet.iInter fun i => measurableSet_le ((measurable_pi_apply i).norm) measurable_const
  have hInside : ∀ᵐ x ∂(W.variation.map (referenceUV_wrapReanchor L j)), ∀ i, ‖x i‖ ≤ L/2 := by
    apply (ae_map_iff (referenceUV_wrapReanchor_measurable L j).aemeasurable hSquare).mpr
    exact ae_of_all _ fun x i => by
      have h := referenceUV_squareCellLift_mem_closedBall L (referenceUV_relativeTorusPositions L j x i)
      simpa only [Metric.mem_closedBall, dist_zero_right, referenceUV_wrapReanchor, Function.comp_apply]
        using h
  have hScaled := ae_mono hDom hInside
  have hArea : ‖(L : ℂ)^2‖₊ ≠ 0 :=
    nnnorm_ne_zero_iff.mpr (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne'))
  rw [VectorMeasure.variation_smul, Measure.ae_smul_measure_eq hArea] at hScaled
  exact (nativeUVC3TopCoefficient_pin_ae (r := r) L w hL hw hv top h M χ β j).and hScaled

/-- The second absolute displacement moment of each signed UV coefficient
is paid by the existing compact-width native endpoint norm. -/
theorem nativeUVC3TopCoefficient_displacement_secondMoment_le {r q f : ℕ}
    [Nonempty (Fin (r+q))]
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w)
    (hv : Continuous (nativeUVTorusPotential L w hL hw))
    (top : NativeUVC3TopDilation) (h M : ℕ) (χ : Fin q → Bool) (β : Fin f → Bool × Bool)
    (j a b : Fin f ⊕ Fin q) (κ : ℝ) (hκ : 0 ≤ κ) :
    let μ := nativeUVC3TopCoefficient L w hL hw top h M r χ β j
    (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂(μ.map (fun x => x b - x a)).variation) ≤
      4 * ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂μ.variation := by
  intro μ
  have : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  have hc : 0 ≤ κ/2 := div_nonneg hκ (by norm_num)
  refine (displacement_secondMoment_le_torusSteiner L (κ/2) hc j a b μ
    (nativeUVC3TopCoefficient_central_ae L w hL hw hv top h M χ β j)).trans ?_
  apply mul_le_mul' le_rfl
  apply lintegral_mono
  intro x
  simpa only [show 2*(κ/2) = κ by ring] using
    referenceUV_torusSteinerWeight_le_nativeUVWeight L (κ/2) hc x

/-- A single geometric bound controls the variation and the second
displacement moment before removing either cutoff or period. -/
theorem nativeUVC3Top_ordinaryDisplacementMoment_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (w : K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (top : NativeUVC3TopDilation) (M r : ℕ) (_hr : 0 < r) (β : Fin 2 → Bool × Bool),
        let μ := nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r
          Fin.elim0 β (.inl 0)
        let D (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := x (.inl 1) - x (.inl 0)
        (∫⁻ z, 1 + ENNReal.ofReal (‖z‖^2) ∂(μ.map D).variation) ≤
          ENNReal.ofReal (C / γ^r) := by
  obtain ⟨κ, hκ, b, hb, γ, hγ, C, hC, H⟩ :=
    nativeUVC3Top_nativeEndpoint_on_compact K hK hpos 1 zero_lt_one
  refine ⟨γ, hγ, 5*C, by positivity, ?_⟩
  intro w L _ hL hside top M r hr β μ D
  let hWidth := hpos w.property
  let couplingNonempty : Nonempty (Fin (r+0)) := ⟨⟨0, by simpa only [Nat.add_zero] using hr⟩⟩
  obtain ⟨_, _, _, _, _, _, Hν⟩ := nativeUVTorusPotential_uniformBounds w.val 0 hWidth le_rfl
  have hv := (Hν L hL hside).continuous
  let A := nativeUVC3TopEndpointMass L w hL hWidth top M κ
  have hEnd := (H w.val w.property L hL hside top M).1
  change (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal ((1 : ℝ)^f*b^m) *
    ∑' r : ℕ, ENNReal.ofReal (γ^r) * A f m r) ≤ ENNReal.ofReal C at hEnd
  have hTerm : ENNReal.ofReal (γ^r) * A 2 0 r ≤ ENNReal.ofReal C := by
    have ha := (ENNReal.le_tsum 2).trans hEnd
    have hb := (ENNReal.le_tsum 0).trans ha
    simp only [one_pow, pow_zero, mul_one, ENNReal.ofReal_one, one_mul] at hb
    exact (ENNReal.le_tsum r).trans hb
  have hμ : (∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂μ.variation) ≤ A 2 0 r := by
    unfold A nativeUVC3TopEndpointMass
    rw [dite_eq_left (by omega : 2 ≤ 2)]
    unfold nativeUVFamilyMass
    let F (χ : Fin 0 → Bool) (a : Fin 2 → Bool × Bool) :=
      ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂
        (nativeUVC3TopCoefficient L w hL hWidth top 0 M r χ a (.inl 0)).variation
    change F Fin.elim0 β ≤ ∑ i, ∑ a, F i a
    exact (Finset.single_le_sum (f := F Fin.elim0) (fun _ _ => zero_le) (Finset.mem_univ β)).trans
      (Finset.single_le_sum (f := fun i => ∑ a, F i a) (fun _ _ => zero_le) (Finset.mem_univ Fin.elim0))
  have hγr : 0 < γ^r := pow_pos hγ _
  have hDiv : A 2 0 r ≤ ENNReal.ofReal (C / γ^r) := by
    let d := ENNReal.ofReal (γ^r)
    have hdn : d ≠ 0 := (ENNReal.ofReal_pos.mpr hγr).ne'
    have hdt : d ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmul := mul_le_mul' (le_refl (a := d⁻¹)) hTerm
    rw [← mul_assoc, ENNReal.inv_mul_cancel hdn hdt, one_mul, mul_comm] at hmul
    rw [ENNReal.ofReal_div_of_pos hγr]
    exact hmul
  have hMoment := nativeUVC3TopCoefficient_displacement_secondMoment_le (r := r) L w hL hWidth
    hv top 0 M Fin.elim0 β (.inl 0) (.inl 0) (.inl 1) κ hκ.le
  have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hMass : (μ.map D).variation univ ≤
      ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂μ.variation := by
    refine (VectorMeasure.variation_map_le (μ := μ) (φ := D) univ).trans ?_
    rw [Measure.map_apply hD MeasurableSet.univ, preimage_univ, ← lintegral_one]
    exact lintegral_mono fun x => nativeUVWeight_one_le κ hκ.le _
  let B := ENNReal.ofReal (C / γ^r)
  have hB : (∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂μ.variation) ≤ B :=
    hμ.trans hDiv
  rw [lintegral_add_left measurable_const, lintegral_one]
  calc
    _ ≤ B + 4*B := add_le_add (hMass.trans hB) (hMoment.trans (mul_le_mul' le_rfl hB))
    _ = 1*B + 4*B := by rw [one_mul]
    _ = 5*B := by rw [← add_mul]; norm_num
    _ = _ := by
      rw [mul_div_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]
      simp only [ENNReal.ofReal_ofNat, B]

end TiltedIsing.Impl.Reference
