-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellTrim
import TiltedIsing.Impl.RG.WardCoherentLiftWinding
import Mathlib.Tactic

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

/-- The first Taylor contact keeps the planar value on the good lift
domain. The signed contact defect uses the same quantitative tail as
the first Taylor branches. -/
theorem wardFirstContact_winding_le {f m : ℕ} (pin : Fin f ⊕ Fin m) (T R κ κ' : ℝ)
    [Fact (0 < T)] [Fact (0 < R*T)] (hR : 0 < R) (hκ : 0 ≤ κ) (hκ' : κ < κ')
    (U V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    ‖nativePositionTrimFirstContact (nativePositionTrimGeometryT T R hR) pin U -
      nativePositionTrimFirstContact nativePositionTrimGeometryP pin V‖ₑ ≤
      2 * (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U-V).variation) +
      2 * (ENNReal.ofReal (Real.exp (-2*(κ'-κ)*(Real.sqrt (R*T/2)-1))) *
        ∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂V.variation) := by
  classical
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  letI : Nonempty (Fin f ⊕ Fin m) := ⟨pin⟩
  let u := (exists_nativeJet_scaledCoherentLift T R hR pin).choose
  let sig (x : X) := referenceUV_liftSign (fun j => referenceUV_liftImageIndex T (x j-x pin) (u x j))
  let S := {x : X | sig x = 1}
  let W (x : X) := referencePlanar_steinerWeight κ (R • x)
  let W' (x : X) := referencePlanar_steinerWeight κ' (R • x)
  let tail := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*(Real.sqrt (R*T/2)-1)))
  obtain ⟨hu, hp, hq, hl⟩ := (exists_nativeJet_scaledCoherentLift T R hR pin).choose_spec
  have hS : MeasurableSet S := by
    apply MeasurableSet.preimage (measurableSet_singleton (1 : ℂ))
    exact (measurable_of_countable referenceUV_liftSign).comp
      (Measurable.of_eval fun j => (referenceUV_liftImageIndex_measurable T).comp
        (((measurable_pi_apply j).sub (measurable_pi_apply pin)).prodMk
          ((measurable_pi_apply j).comp hu)))
  have hTail : V.variation Sᶜ ≤ tail*(∫⁻ x, W' x ∂V.variation) := by
    have hPoint (x : X) (hx : x ∈ Sᶜ) : W x ≤ tail*W' x := by
      have hLen := wardScaledCoherentLift_steinerLength_le_of_change pin T R hR x (u x)
        (hp x) (hq x) (hl x) (Or.inr (show sig x ≠ 1 from hx))
      unfold W W' tail referencePlanar_steinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm (Real.exp _), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left hLen (show 0 ≤ 2*(κ'-κ) by linarith)]
    have hMeas : Measurable W' :=
      (referencePlanar_steinerWeight_measurable κ').comp (measurable_const_smul R)
    calc
      _ = ∫⁻ _ in Sᶜ, 1 ∂V.variation := by rw [lintegral_one, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in Sᶜ, W x ∂V.variation :=
        lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ (R • x)
      _ ≤ ∫⁻ x in Sᶜ, tail*W' x ∂V.variation := setLIntegral_mono' hS.compl hPoint
      _ ≤ _ := (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_const_mul _ hMeas).le
  have hΔ : (U-V).variation univ ≤
      (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U-V).variation) := by
    rw [← lintegral_one]
    exact lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ _
  unfold nativePositionTrimFirstContact nativePositionTrimGeometryT nativePositionFirstSigned
    nativePositionTrimGeometryP
  simp only [AddMonoidHom.sub_apply, _root_.sub_apply, VectorMeasure.restrictGm_apply,
    VectorMeasure.restrict_apply_univ, AddMonoidHom.id_apply]
  change ‖(U S - U Sᶜ) - V univ‖ₑ ≤ _
  have hV := congrArg (fun W : VectorMeasure X ℂ => W univ)
    (VectorMeasure.restrict_add_restrict_compl (v := V) hS)
  simp only [_root_.add_apply, VectorMeasure.restrict_apply_univ] at hV
  have hSplit : U S - U Sᶜ - V univ =
      (U-V) S - (U-V) Sᶜ - (V Sᶜ + V Sᶜ) := by
    rw [← hV]
    simp only [_root_.sub_apply]
    abel
  rw [hSplit]
  calc
    _ ≤ ‖(U-V) S‖ₑ + ‖(U-V) Sᶜ‖ₑ + (‖V Sᶜ‖ₑ + ‖V Sᶜ‖ₑ) :=
      (enorm_sub_le ..).trans (add_le_add (enorm_sub_le ..) (enorm_add_le ..))
    _ ≤ _ := by
      simp only [two_mul]
      exact add_le_add (add_le_add
        (((U-V).enorm_measure_le_variation _).trans ((measure_mono (subset_univ _)).trans hΔ))
        (((U-V).enorm_measure_le_variation _).trans ((measure_mono (subset_univ _)).trans hΔ)))
        (add_le_add ((V.enorm_measure_le_variation _).trans hTail)
          ((V.enorm_measure_le_variation _).trans hTail))

end TiltedIsing.Impl.RG.Weak51.WardMerger
