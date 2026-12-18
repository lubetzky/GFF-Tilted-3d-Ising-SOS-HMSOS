-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryContactLimit
import TiltedIsing.Impl.Reference.PositionUniformFirstContact
import TiltedIsing.Impl.Reference.PositionUniformQuadraticContact
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Tactic

/-! # Uniform comparison of signed local Taylor amplitudes -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- All ordinary Taylor amplitudes respect the incoming weighted comparison
with a common stronger plane moment. The common outgoing divisor can vary
subject to its reciprocal bound. -/
theorem nativePositionContactAmplitude_sub_tendsto_of_spatialReserve
    {ι : Type*} {l : Filter ι} {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 0 dirs) (β : Fin f → Bool × Bool)
    (lab : NativePositionLocalLabel 0) (ζ : ι → ℂ) (hζ : ∀ i, ‖(ζ i)⁻¹‖ ≤ 2)
    (T : ι → Ioi (0 : ℝ)) (hT : Tendsto (fun i => (T i).val) l atTop)
    (r κ κ' : ℝ) (hr : 0 < r) (hκ : 0 ≤ κ) (hReserve : κ < κ')
    (U V : ι → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hStrong : ∀ᶠ i in l,
      (∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂(V i).variation) ≤ M)
    (hVar : Tendsto (fun i =>
      haveI : Fact (0 < r*(T i).val) := ⟨mul_pos hr (T i).property⟩
      ∫⁻ x, referenceUV_torusSteinerWeight (r*(T i).val) κ (r • x)
        ∂(U i - V i).variation) l (𝓝 0)) :
    Tendsto (fun i =>
      haveI : Fact (0 < (T i).val) := ⟨(T i).property⟩
      haveI : Fact (0 < r*(T i).val) := ⟨mul_pos hr (T i).property⟩
      nativePositionContactAmplitude trim (nativePositionTrimGeometryT (T i).val r hr)
        β (ζ i) (U i) lab -
      nativePositionContactAmplitude trim nativePositionTrimGeometryP β (ζ i) (V i) lab)
      l (𝓝 0) := by
  classical
  conv =>
    enter [1, i]
    rw [nativePositionContactAmplitude_eq_mul_undivided (ζ := ζ i),
      nativePositionContactAmplitude_eq_mul_undivided (ζ := ζ i), ← mul_sub]
  apply isBoundedUnder_le_mul_tendsto_zero
  · refine isBoundedUnder_of_eventually_le (a := (2 : ℝ)^(f/2)) (Eventually.of_forall fun i => ?_)
    simp only [Function.comp_apply, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hζ i) _
  by_cases hDegree : f = nativePositionLocalWordLabels.degree 0 lab
  swap
  · simpa only [nativePositionContactAmplitude, dite_eq_right hDegree, sub_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℂ)) l (𝓝 0))
  have hFirst (pin : Fin f ⊕ Fin 0) :=
    nativePositionFirstContact_sub_tendsto_of_spatialReserve pin hr T hT U V κ κ' hκ hReserve M hM hStrong
      (by
        let : Nonempty (Fin f ⊕ Fin 0) := ⟨pin⟩
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hVar
          (fun _ => zero_le) (fun i => ?_)
        letI : Fact (0 < r*(T i).val) := ⟨mul_pos hr (T i).property⟩
        rw [← lintegral_one (μ := (U i - V i).variation)]
        exact lintegral_mono (fun x => referenceUV_torusSteinerWeight_one_le
          (r*(T i).val) κ hκ (r • x)))
  have hQuadratic (hf : f = 2) : by
      cases hf
      exact
        Tendsto (fun i =>
          haveI : Fact (0 < (T i).val) := ⟨(T i).property⟩
          haveI : Fact (0 < r*(T i).val) := ⟨mul_pos hr (T i).property⟩
          nativePositionQuadraticContact (nativePositionTrimGeometryT (T i).val r hr) (U i) -
            nativePositionQuadraticContact nativePositionTrimGeometryP (V i)) l (𝓝 0) := by
    cases hf
    simp only [nativePositionQuadraticContact_torus_eq, nativePositionQuadraticContact_plane_eq]
    exact (nativePositionQuadraticTest_sub_tendsto_of_spatialReserve T hT r κ κ' hr hκ hReserve
      U V (fun _ => 1) measurable_const (fun y => by simp) M hM hStrong hVar).2
  have hSlope (hf : f = 2) (axis : Fin 2) : by
      cases hf
      exact
        Tendsto (fun i =>
          haveI : Fact (0 < (T i).val) := ⟨(T i).property⟩
          haveI : Fact (0 < r*(T i).val) := ⟨mul_pos hr (T i).property⟩
          nativePositionQuadraticSlopeContact (nativePositionTrimGeometryT (T i).val r hr) (U i) axis -
            nativePositionQuadraticSlopeContact nativePositionTrimGeometryP (V i) axis) l (𝓝 0) := by
    cases hf
    let test (v : ℝ × ℝ) := (nativePositionQuadraticComponent v axis : ℂ)
    have hMeas : Measurable test := by
      fin_cases axis
      · exact Complex.measurable_ofReal.comp measurable_fst
      · exact Complex.measurable_ofReal.comp measurable_snd
    obtain ⟨hI, hlim⟩ := nativePositionQuadraticTest_sub_tendsto_of_spatialReserve
      T hT r κ κ' hr hκ hReserve U V test hMeas
      (fun y => (norm_nativePositionQuadraticComponent_le y axis).trans (by linarith)) M hM hStrong hVar
    refine hlim.congr' ?_
    filter_upwards [hI] with i hi
    simp only [nativePositionQuadraticSlopeContact_torus_eq,
      nativePositionQuadraticSlopeContact_plane_eq (V i) axis hi]
    simp only [test, Function.comp_def, Pi.neg_apply, nativeSquareQuadraticDisplacement,
      referenceUV_wrapReanchor_wrapReanchor]
  cases trim with
  | keep _ =>
    simpa only [nativePositionContactAmplitude, dite_eq_left hDegree, NativePositionTrim.contactAmplitudes,
      List.map_nil, List.sum_nil, mul_zero, sub_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℂ)) l (𝓝 0))
  | quadratic hf _ _ =>
    cases hf
    simp only [nativePositionContactAmplitude, dite_eq_left hDegree, dite_true, inv_one, one_pow,
      one_mul, NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    simp_rw [add_sub_add_comm, ← mul_sub]
    simpa only [mul_zero, add_zero] using ((hQuadratic rfl).const_mul _).add
      (((hSlope rfl 0).const_mul _).add ((hSlope rfl 1).const_mul _))
  | slope hf _ _ =>
    cases hf
    simp only [nativePositionContactAmplitude, dite_eq_left hDegree, dite_true, inv_one, one_pow,
      one_mul, NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, ← mul_sub]
    simpa only [mul_zero] using (hQuadratic rfl).const_mul _
  | quartic hf _ _ =>
    cases hf
    simp only [nativePositionContactAmplitude, dite_eq_left hDegree, show ¬ (4 : ℕ) = 2 by decide,
      dite_false, dite_true, inv_one, one_pow, one_mul, NativePositionTrim.contactAmplitudes,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← mul_sub]
    simpa only [mul_zero, Fin.cast_refl, Fin.cast_eq_self] using (hFirst (.inl 0)).const_mul _
  | marked _ h _ => omega

end TiltedIsing.Impl.Reference.Packet7R1
