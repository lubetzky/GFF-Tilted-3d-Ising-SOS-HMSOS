-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarPhysicalSeries
public import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone
import Mathlib.Tactic

/-! # Returning from the frame to physical lattice positions -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The dual position map is invertible at positive initial scale. -/
@[expose] noncomputable def referencePlanar_dualPositionEquiv
    (D : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := by
  let B := referencePlanar_dualPositionLinear D s
  have hB : Function.Injective B := by
    intro x y h
    have hp (q : ℝ × ℝ) : momentumPairing q x = momentumPairing q y := by
      rw [← referencePlanar_dualPosition_pairing D s hs q x,
        ← referencePlanar_dualPosition_pairing D s hs q y]
      exact congrArg (momentumPairing (D.A (s⁻¹ • q))) h
    exact Prod.ext (by simpa [momentumPairing] using hp (1, 0))
      (by simpa [momentumPairing] using hp (0, 1))
  exact (LinearEquiv.ofBijective B
    ⟨hB, LinearMap.injective_iff_surjective.mp hB⟩).toContinuousLinearEquiv

/-- The dual equivalence applies the original phase-preserving position map. -/
theorem referencePlanar_dualPositionEquiv_apply
    (D : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (x : ℝ × ℝ) :
    referencePlanar_dualPositionEquiv D s hs x = referencePlanar_dualPosition D s x :=
  rfl

/-- Stretching a nonempty position tuple costs the square of the Lipschitz
constant, with its square root multiplying the decay exponent. -/
theorem referencePlanar_steinerWeight_positionMap_le {I : Type*} [Fintype I] [Nonempty I]
    (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (κ κ' : ℝ) (hκ : 0 ≤ κ)
    (L : ℝ) (hL : 1 ≤ L) (he : ‖e.toContinuousLinearMap‖ ≤ L)
    (hκ' : Real.sqrt L * κ ≤ κ') (x : I → ℝ × ℝ) :
    referencePlanar_steinerWeight κ (e ∘ x) ≤
      ENNReal.ofReal (L^2) * referencePlanar_steinerWeight κ' x := by
  classical
  have hd (u v : ℝ × ℝ) : dist (e u) (e v) ≤ L * dist u v := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (e.toContinuousLinearMap.le_opNorm (u-v)).trans
      (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  have hx : Finset.univ.image (e ∘ x) = (Finset.univ.image x).map e.toEquiv.toEmbedding := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
      Finset.mem_map_equiv]
    exact exists_congr fun _ => e.apply_eq_iff_eq_symm_apply
  calc
    _ ≤ ENNReal.ofReal (L^2) * referencePlanar_steinerWeight (Real.sqrt L * κ) x := by
      unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight
      rw [hx, ← ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      exact referenceUV_steinerWeight_map_le e.toEquiv L hL hd κ hκ _
        (Finset.univ_nonempty.image x)
    _ ≤ _ := mul_le_mul' le_rfl (referencePlanar_steinerWeight_mono_parameter _ _ hκ' x)

/-- Absolute weighted variation after the return to physical positions,
including measures supported on coincidence diagonals. -/
theorem referencePlanar_positionMap_weightedVariation_le {I : Type*} [Fintype I] [Nonempty I]
    (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (κ κ' : ℝ) (hκ : 0 ≤ κ)
    (L : ℝ) (hL : 1 ≤ L) (he : ‖e.toContinuousLinearMap‖ ≤ L)
    (hκ' : Real.sqrt L * κ ≤ κ') (μ : VectorMeasure (I → ℝ × ℝ) ℂ) :
    (∫⁻ x, referencePlanar_steinerWeight κ x ∂(μ.map (fun x => e ∘ x)).variation) ≤
      ENNReal.ofReal (L^2) * ∫⁻ x, referencePlanar_steinerWeight κ' x ∂μ.variation := by
  have hm : Measurable (fun x : I → ℝ × ℝ => e ∘ x) :=
    Measurable.of_eval fun i => e.continuous.measurable.comp (measurable_pi_apply i)
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
  rw [lintegral_map (referencePlanar_steinerWeight_measurable κ) hm,
    ← lintegral_const_mul _ (referencePlanar_steinerWeight_measurable κ')]
  exact lintegral_mono (referencePlanar_steinerWeight_positionMap_le e κ κ' hκ L hL he hκ')

/-- Coordinate transport on the pinned chart preserves its pin and finite variation. -/
theorem referencePlanar_positionMap_pin {I : Type*} [Fintype I]
    (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (j : I)
    (μ : VectorMeasure (I → ℝ × ℝ) ℂ)
    (h : ∀ᵐ x ∂μ.variation, x j = 0) :
    ∀ᵐ x ∂(μ.map (fun x => e ∘ x)).variation, x j = 0 := by
  have hm : Measurable (fun x : I → ℝ × ℝ => e ∘ x) :=
    Measurable.of_eval fun i => e.continuous.measurable.comp (measurable_pi_apply i)
  apply ae_mono VectorMeasure.variation_map_le
  apply (ae_map_iff hm.aemeasurable
    (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)).2
  filter_upwards [h] with x hx
  change e (x j) = 0
  rw [hx, map_zero]

/-- The summability and setwise limit remain valid on the physical
position chart. -/
theorem referencePlanar_p115_physicalPositions_smallCoupling
    (y : DressedSourceParameter honeycombDressedDispersionFastFamily.toSmall.s₀.1
      honeycombDressedDispersionFastFamily.toSmall.bStar)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    let D := honeycombDressedDispersionFastFamily.toSmall.adaptedShellData y
    let s := infraredScale D.shell 0
    let Δ := |LinearMap.det D.A.toLinearEquiv.toLinearMap|
    let e := (referencePlanar_dualPositionEquiv D s
      (referencePlanar_dressed_scale_det_pos y).1).symm
    let C := fun f r N (α : Fin f → Bool × Bool) j =>
      (referencePlanar_p115_physicalCoefficient D r N α j).map
        (fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ => e ∘ x)
    ∃ γ : ℝ, 0 < γ ∧ ∀ g : ℂ,
      ‖g / (Δ : ℂ)‖ₑ * (ENNReal.ofReal γ)⁻¹ < 1 →
      ∃ (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (hp : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N,
          (∑' r, (g^(r+1) • C f r N α (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤),
        ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) S,
          MeasurableSet S → Tendsto
            (fun N => referenceUV_sumCoefficients
              (fun r => g^(r+1) • C f r N α (Sum.inl ⟨0, by omega⟩))
              (hp f hf α N) S) atTop (nhds (ν f α S)) := by
  intro D s Δ e C
  obtain ⟨γ, hγ, H⟩ := referencePlanar_p115_physicalSeries_smallCoupling y ε hε hsmall
  refine ⟨γ, hγ, ?_⟩
  intro g hg
  obtain ⟨ν, hp, hν⟩ := H g hg
  let F (f : ℕ) (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) := e ∘ x
  have hm (f : ℕ) : Measurable (F f) :=
    Measurable.of_eval fun i => e.continuous.measurable.comp (measurable_pi_apply i)
  have hsum (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N :
      (∑' r, (g^(r+1) • C f r N α (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (hp f hf α N)
    apply ENNReal.tsum_le_tsum
    intro r
    dsimp only [C]
    rw [← VectorMeasure.map_smul]
    refine (VectorMeasure.variation_map_le univ).trans_eq ?_
    rw [Measure.map_apply (hm f) MeasurableSet.univ, preimage_univ]
  refine ⟨fun f α => (ν f α).map (F f), hsum, ?_⟩
  intro f hf α S hS
  rw [VectorMeasure.map_apply _ (hm f) hS]
  refine (hν f hf α ((F f) ⁻¹' S) (hm f hS)).congr (fun N => ?_)
  change (∑' r, (g^(r+1) • referencePlanar_p115_physicalCoefficient D r N α
      (Sum.inl ⟨0, by omega⟩)) ((F f) ⁻¹' S)) =
    ∑' r, (g^(r+1) • C f r N α (Sum.inl ⟨0, by omega⟩)) S
  apply tsum_congr
  intro r
  dsimp only [C]
  rw [← VectorMeasure.map_smul, VectorMeasure.map_apply _ (hm f) hS]

end TiltedIsing.Impl.RG
