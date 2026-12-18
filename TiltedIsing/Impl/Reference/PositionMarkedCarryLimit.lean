-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionMarkedContactLimit
public import TiltedIsing.Impl.Reference.NativeColumnBareContact
import all TiltedIsing.Impl.Reference.PositionMarkedContactLimit
import TiltedIsing.Impl.Reference.PositionKineticContactDifference
import Mathlib.Tactic

/-! # The signed marked carry contact, including nonlocal incoming words -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The marked carry contact has a signed large-period limit on fixed
plane words of finite weighted mass. This includes the nonlocal
two-field words at the UV seed. -/
theorem nativePositionMarkedCarryContacts_tendsto
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (U : NativePositionWords labels) [∀ l, IsFiniteMeasure (U 1 l).variation]
    (R κ A : ℝ) (hR : 0 < R) (hκ : 0 < κ) (hA : 0 < A) (d : ℂ)
    (T : {L : ℝ // 0 < L} → {T : ℝ // 0 < T})
    (hT : Tendsto (fun L => (T L).val) (comap Subtype.val atTop) atTop)
    (lab : NativePositionLocalLabel 1) :
    let scaled (l : I 1) := d^(labels.degree 1 l/2) • U 1 l
    nativeJetPlaneFamilyMass (labels.degree 1) κ A R R (labels.directions 1) scaled < ⊤ →
    Tendsto (fun L : {L : ℝ // 0 < L} =>
      haveI : Fact (0 < (T L).val) := ⟨(T L).property⟩
      haveI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
      ∑' l, nativePositionContactAmplitude (nativePositionCarryTrim labels l)
        (nativePositionTrimGeometryT (T L).val R hR) (labels.colors 1 l) 1 (scaled l) lab)
      (comap Subtype.val atTop)
      (𝓝 (∑' l, nativePositionContactAmplitude (nativePositionCarryTrim labels l)
        nativePositionTrimGeometryP (labels.colors 1 l) 1 (scaled l) lab)) := by
  intro scaled hMass
  let C := ENNReal.ofReal ((A^2)⁻¹)
  let price (l : I 1) :=
    ENNReal.ofReal (A^(labels.degree 1 l) * (Real.sqrt R)^(labels.degree 1 l) *
      R^(ordinaryJetOrder (labels.directions 1 l) + 1) / R^2) *
    ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(scaled l).variation
  have hEnv : (∑' l, C * price l) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMass).ne
  refine tendsto_tsum_of_enorm_le_envelope _ _ (fun l => C * price l) hEnv
    (Eventually.of_forall fun L l => ?_) (fun l => ?_)
  · have : Fact (0 < (T L).val) := ⟨(T L).property⟩
    have : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
    have : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
    have hle : nativeJetMass (T L).val κ A R R (labels.directions 1 l) (scaled l) ≤ price l := by
      unfold nativeJetMass price
      apply mul_le_mul' le_rfl
      have : Nonempty (Fin (labels.degree 1 l) ⊕ Fin (1 : Fin 2).val) :=
        ⟨.inl ⟨0, labels.positive _ l⟩⟩
      exact lintegral_mono fun y =>
        referencePlanar_torusSteinerWeight_le_planar (R*(T L).val) κ hκ.le (R • y)
    exact (nativePositionMarkedContactAmplitudeT_enorm_le_of_mass
      (nativePositionCarryTrim labels l) (T L).val κ R A hR hκ hA (labels.colors 1 l)
      (scaled l) lab).trans (mul_le_mul' le_rfl hle)
  · have : IsFiniteMeasure (scaled l).variation := by
      dsimp only [scaled]
      infer_instance
    let G (L : {L : ℝ // 0 < L}) :=
      haveI : Fact (0 < (T L).val) := ⟨(T L).property⟩
      haveI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
      nativePositionTrimGeometryT (T L).val R hR
    exact markedContact_tendsto_of_firstContact (nativePositionCarryTrim labels l)
      G nativePositionTrimGeometryP (fun _ => scaled l) (scaled l) (labels.colors 1 l) 1 lab
      (nativePositionFirstContact_tendsto_of_variation (.inr ⟨0, by decide⟩) hR T hT (fun _ => scaled l)
        (scaled l) (by simpa only [sub_self, VectorMeasure.variation_zero, Measure.coe_zero,
          Pi.zero_apply] using tendsto_const_nhds))

end TiltedIsing.Impl.Reference.Packet7R1
