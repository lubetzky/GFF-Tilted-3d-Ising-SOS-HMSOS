-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellTrim
import TiltedIsing.Impl.Reference.PositionUniformScaledLift
import TiltedIsing.Impl.Reference.PositionUniformSpatialTail

/-! # Signed coherent contacts of varying plane coefficients -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- A common stronger Steiner moment makes the signed first-order Taylor
contact converge to its varying plane counterpart at large periods. -/
theorem nativePositionFirstContact_sub_tendsto_of_spatialReserve
    {ι : Type*} {l : Filter ι} {f m : ℕ}
    (pin : Fin f ⊕ Fin m) {R : ℝ} (hR : 0 < R)
    (T : ι → Ioi (0 : ℝ)) (hT : Tendsto (fun i => (T i).val) l atTop)
    (U V : ι → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (κ κ' : ℝ) (hκ : 0 ≤ κ) (hReserve : κ < κ') (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hStrong : ∀ᶠ i in l,
      (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(V i).variation) ≤ M)
    (hVar : Tendsto (fun i => (U i - V i).variation univ) l (𝓝 0)) :
    Tendsto (fun i =>
      haveI : Fact (0 < (T i).val) := ⟨(T i).property⟩
      haveI : Fact (0 < R * (T i).val) := ⟨mul_pos hR (T i).property⟩
      nativePositionTrimFirstContact (nativePositionTrimGeometryT (T i).val R hR) pin (U i) -
        nativePositionTrimFirstContact nativePositionTrimGeometryP pin (V i)) l (𝓝 0) := by
  classical
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  letI : Nonempty (Fin f ⊕ Fin m) := ⟨pin⟩
  let A (i : ι) : Fact (0 < (T i).val) := ⟨(T i).property⟩
  let Bpos (i : ι) : Fact (0 < R * (T i).val) := ⟨mul_pos hR (T i).property⟩
  let u (i : ι) : X → X :=
    have := A i
    have := Bpos i
    (exists_nativeJet_scaledCoherentLift (T i).val R hR pin).choose
  let F (i : ι) (x : X) := referenceUV_liftSign
    (fun a => referenceUV_liftImageIndex (T i).val (x a - x pin) (u i x a))
  let S (i : ι) := {x | F i x = 1}
  have hu (i : ι) : Measurable (u i) := by
    have := A i
    have := Bpos i
    exact (exists_nativeJet_scaledCoherentLift (T i).val R hR pin).choose_spec.1
  have hS (i : ι) : MeasurableSet (S i) := by
    apply MeasurableSet.preimage (measurableSet_singleton (1 : ℂ))
    exact (measurable_of_countable referenceUV_liftSign).comp
      (Measurable.of_eval fun a => (referenceUV_liftImageIndex_measurable (T i).val).comp
        (((measurable_pi_apply a).sub (measurable_pi_apply pin)).prodMk
          ((measurable_pi_apply a).comp (hu i))))
  have hTailW := receivingPlane_steinerTail_tendsto_of_spatialReserve V S hS
    R κ κ' hReserve M hM hStrong (fun B => by
      filter_upwards [hT.eventually (eventually_scaledCoherentLift_eq_reanchor_on_steinerSublevel
        pin R hR B)] with i hi x hx
      by_contra! hB
      have := A i
      have := Bpos i
      obtain ⟨_, hpin, hquot, hlen⟩ :=
        (exists_nativeJet_scaledCoherentLift (T i).val R hR pin).choose_spec
      exact hx (hi x (u i x) hB.le (hpin x) (hquot x) (hlen x)).2)
  have hTail : Tendsto (fun i => (V i).variation (S i)ᶜ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTailW
      (fun _ => zero_le) (fun i => ?_)
    rw [← Measure.restrict_apply_univ, ← lintegral_one]
    exact lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ (R • x)
  let C (i : ι) := (U i) (S i) - (U i) (S i)ᶜ
  have hC : Tendsto (fun i => C i - V i univ) l (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    have hUpper : Tendsto (fun i => 2 * (U i - V i).variation univ + 2 * (V i).variation (S i)ᶜ)
        l (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (ENNReal.Tendsto.const_mul (a := 2) hVar (Or.inr (by norm_num))).add
          (ENNReal.Tendsto.const_mul (a := 2) hTail (Or.inr (by norm_num)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun i => ?_)
    have hp := congrArg (fun W : VectorMeasure X ℂ => W univ)
      (VectorMeasure.restrict_add_restrict_compl (v := V i) (hS i))
    simp only [_root_.add_apply, VectorMeasure.restrict_apply_univ] at hp
    have he : C i - V i univ = (U i - V i) (S i) - (U i - V i) (S i)ᶜ -
        (V i (S i)ᶜ + V i (S i)ᶜ) := by
      rw [← hp]
      simp only [C, _root_.sub_apply]
      abel
    rw [he]
    calc
      _ ≤ ‖(U i - V i) (S i)‖ₑ + ‖(U i - V i) (S i)ᶜ‖ₑ +
          (‖V i (S i)ᶜ‖ₑ + ‖V i (S i)ᶜ‖ₑ) :=
        (enorm_sub_le ..).trans (add_le_add (enorm_sub_le ..) (enorm_add_le ..))
      _ ≤ _ := by
        simp only [two_mul]
        exact add_le_add (add_le_add
          (((U i - V i).enorm_measure_le_variation _).trans (measure_mono (subset_univ _)))
          (((U i - V i).enorm_measure_le_variation _).trans (measure_mono (subset_univ _))))
          (add_le_add ((V i).enorm_measure_le_variation _) ((V i).enorm_measure_le_variation _))
  refine hC.congr (fun i => ?_)
  unfold nativePositionTrimFirstContact nativePositionTrimGeometryT nativePositionFirstSigned
    nativePositionTrimGeometryP
  simp only [C, AddMonoidHom.sub_apply, _root_.sub_apply,
    VectorMeasure.restrictGm_apply, VectorMeasure.restrict_apply_univ, AddMonoidHom.id_apply]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
