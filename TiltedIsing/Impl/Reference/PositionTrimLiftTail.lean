-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellTrim
import TiltedIsing.Impl.Reference.PositionScaledLiftLimit
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Weighted plane mass on the disagreement set of the Taylor lifts -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The plane spatial mass on the set where either the first Taylor lift or
its image sign disagrees with the plane goes to zero at fixed radius. -/
theorem nativePositionFirstTrim_disagreement_mass_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {f m : ℕ}
    (T : ι → Set.Ioi (0 : ℝ)) (hT : Tendsto (fun i => (T i).val) l atTop)
    (r κ : ℝ) (hr : 0 < r) (pin : Fin f ⊕ Fin m)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hU : (∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂U.variation) < ⊤) :
    Tendsto (fun i =>
      have : Fact (0 < (T i).val) := ⟨(T i).property⟩
      have : Fact (0 < r*(T i).val) := ⟨mul_pos hr (T i).property⟩
      let u := (nativePositionTrimGeometryT (T i).val r hr).firstLift pin
      let bad := {x | ¬ (u x = referenceUV_reanchor pin x ∧
        referenceUV_liftSign (fun a => referenceUV_liftImageIndex (T i).val
          (x a - x pin) (u x a)) = 1)}
      ∫⁻ x in bad, referencePlanar_steinerWeight κ (r • x) ∂U.variation) l (𝓝 0) := by
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  let : Nonempty (Fin f ⊕ Fin m) := ⟨pin⟩
  let A (i : ι) : Fact (0 < (T i).val) := ⟨(T i).property⟩
  let B (i : ι) : Fact (0 < r*(T i).val) := ⟨mul_pos hr (T i).property⟩
  let u (i : ι) : X → X :=
    have := A i
    have := B i
    (exists_nativeJet_scaledCoherentLift (T i).val r hr pin).choose
  let S (i : ι) := {x : X | ¬ (u i x = referenceUV_reanchor pin x ∧
    referenceUV_liftSign (fun a => referenceUV_liftImageIndex (T i).val
      (x a - x pin) (u i x a)) = 1)}
  let W (x : X) := referencePlanar_steinerWeight κ (r • x)
  have hu (i : ι) : Measurable (u i) := by
    have := A i
    have := B i
    exact (exists_nativeJet_scaledCoherentLift (T i).val r hr pin).choose_spec.1
  have hS (i : ι) : MeasurableSet (S i) := by
    refine ((measurableSet_eq_fun (hu i) (referenceUV_reanchor_measurable pin)).inter ?_).compl
    apply MeasurableSet.preimage (measurableSet_singleton (1 : ℂ))
    exact (measurable_of_countable referenceUV_liftSign).comp
      (Measurable.of_eval fun a => (referenceUV_liftImageIndex_measurable (T i).val).comp
        (((measurable_pi_apply a).sub (measurable_pi_apply pin)).prodMk
          ((measurable_pi_apply a).comp (hu i))))
  have hW : Measurable W :=
    (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul r)
  have hPoint (x : X) : ∀ᶠ i in l, x ∉ S i := by
    filter_upwards [hT.eventually (eventually_scaledCoherentLift_eq_reanchor x pin r hr)] with i hi
    have := A i
    have := B i
    obtain ⟨_, hpin, hquot, hlen⟩ :=
      (exists_nativeJet_scaledCoherentLift (T i).val r hr pin).choose_spec
    exact not_not_intro (hi (u i x) (hpin x) (hquot x) (hlen x))
  change Tendsto (fun i => ∫⁻ x in S i, W x ∂U.variation) l (𝓝 0)
  have hi (i : ι) : (∫⁻ x, (S i).indicator W x ∂U.variation) =
      ∫⁻ x in S i, W x ∂U.variation := lintegral_indicator (hS i) W
  simp_rw [← hi]
  rw [← lintegral_zero (μ := U.variation)]
  exact tendsto_lintegral_filter_of_dominated_convergence W
    (Eventually.of_forall fun i => hW.indicator (hS i))
    (Eventually.of_forall fun i => ae_of_all _ fun x => indicator_le_self' (fun _ _ => zero_le) x)
    hU.ne (ae_of_all _ fun x => tendsto_const_nhds.congr'
      ((hPoint x).mono fun i hi => (indicator_of_notMem hi W).symm))

end TiltedIsing.Impl.Reference.Packet7R1
