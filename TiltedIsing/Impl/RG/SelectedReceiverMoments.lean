-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
public import TiltedIsing.Impl.Reference.PlaneMassMoments
public import TiltedIsing.Impl.Reference.PlaneTrimFinite
import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem receiverSourceFirstTaylorRow_isFinite {f : ℕ}
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (h₂ : ∀ a b, Integrable (fun x : Pos f 1 => ‖x a - x b‖ ^ 2) U.variation)
    (k : Fin f × Fin 2) :
    IsFiniteMeasure
      (nativePositionFirstTaylorRow (referenceUV_reanchor (.inr (0 : Fin 1))) U k).variation := by
  let pin : Fin f ⊕ Fin 1 := .inr 0
  let u : Pos f 1 → Pos f 1 := referenceUV_reanchor pin
  have hu : Measurable u := referenceUV_reanchor_measurable pin
  let moment (x : Pos f 1) : ℝ :=
    (![(u x (.inl k.1)).1, (u x (.inl k.1)).2] : Fin 2 → ℝ) k.2
  have hm : Measurable moment := by
    have h1 : Continuous fun x : Pos f 1 => u x (.inl k.1) :=
      (continuous_apply _).sub (continuous_apply pin)
    obtain ⟨i, a⟩ := k
    fin_cases a
    · exact h1.fst.measurable
    · exact h1.snd.measurable
  have hNorm : Integrable (fun x : Pos f 1 => ‖x (.inl k.1) - x pin‖) U.variation :=
    integrable_norm_of_sq
      (((continuous_apply (.inl k.1 : Fin f ⊕ Fin 1)).sub (continuous_apply pin)).aestronglyMeasurable)
      (h₂ (.inl k.1) pin)
  have hMoment : Integrable moment U.variation := by
    refine hNorm.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨i, a⟩ := k
    have h1 : ‖(u x (.inl i)).1‖ ≤ ‖x (.inl i) - x pin‖ := by
      have := norm_fst_le (u x (.inl i))
      simpa [u, referenceUV_reanchor] using this
    have h2 : ‖(u x (.inl i)).2‖ ≤ ‖x (.inl i) - x pin‖ := by
      have := norm_snd_le (u x (.inl i))
      simpa [u, referenceUV_reanchor] using this
    fin_cases a
    · simpa [moment] using h1
    · simpa [moment] using h2
  unfold nativePositionFirstTaylorRow
  exact taylorJet_isFiniteVariation 0 U u hu moment hm hMoment

theorem receiverActionMassInputs_of_incomingMass
    (D : AdaptedInfraredCutoffData) (g κ : ℝ) (V : State) (hκ : 0 < κ)
    (hMass : incomingMass D g κ V) :
    (∀ j f m (he : Even f) (hf : 0 < f) (hm : m ≤ 2)
      (col : Fin m → Fin 3) (β : ReceiverLegs f),
      let U := prepared D g j (V j) f m β col
      IsFiniteMeasure U.variation ∧
        ∀ a b, Integrable (fun x : Pos f m => ‖x a - x b‖ ^ 2) U.variation) ∧
    ∀ j f m (he : Even f) (hf : 0 < f) (hm : m ≤ 2)
      (col : Fin m → Fin 3) (i : ReceiverBranch he hf hm),
      IsFiniteMeasure
        (receiverBranchRow he hf hm (prepared D g j (V j)) col i).variation := by
  constructor
  · intro j f m he hf hm col β
    let U := prepared D g j (V j) f m β col
    have hIn := hMass j f m he hf hm β col
    letI : Nonempty (Fin f ⊕ Fin m) := ⟨Sum.inl ⟨0, hf⟩⟩
    have hR : 0 < ((2 : ℝ) ^ j)⁻¹ := by positivity
    refine ⟨hIn.1, ?_⟩
    intro a b
    have hScaled :
        ∫⁻ x, referencePlanar_steinerWeight κ (((2:ℝ)^j)⁻¹ • x)
          ∂U.variation < ⊤ := by
      simpa [U] using hIn.2
    exact integrable_pair_sq_of_scaledSteinerMass κ ((2 : ℝ)^j)⁻¹ hκ.le hR U hScaled a b
  · intro j f m he hf hm col i
    rcases i with ⟨β, b⟩
    let U := prepared D g j (V j) f m β col
    have hIn := hMass j f m he hf hm β col
    letI : IsFiniteMeasure U.variation := hIn.1
    letI : Nonempty (Fin f ⊕ Fin m) := ⟨Sum.inl ⟨0, hf⟩⟩
    have hR : 0 < ((2 : ℝ) ^ j)⁻¹ := by positivity
    have hSecond : ∀ a b, Integrable (fun x : Pos f m => ‖x a - x b‖ ^ 2) U.variation := by
      intro a b
      have hScaled :
          ∫⁻ x, referencePlanar_steinerWeight κ (((2:ℝ)^j)⁻¹ • x)
            ∂U.variation < ⊤ := by
        simpa [U] using hIn.2
      exact integrable_pair_sq_of_scaledSteinerMass κ ((2 : ℝ)^j)⁻¹ hκ.le hR U hScaled a b
    cases m with
    | zero =>
      change IsFiniteMeasure
        ((receiverTrim he hf (by omega) β).measure nativePositionTrimGeometryP U b).variation
      exact planeTrim_measure_isFinite (receiverTrim he hf (by omega) β) U hSecond b
    | succ m =>
      let trim := receiverTrim he hf (by omega) β
      change IsFiniteMeasure (trim.measure nativePositionTrimGeometryP U b).variation
      change trim.Branch at b
      revert b
      cases trim with
      | keep hk =>
        intro b
        cases b
        change IsFiniteMeasure U.variation
        exact hIn.1
      | quadratic _ hm0 _ => omega
      | slope _ hm0 _ => omega
      | quartic _ hm0 _ => omega
      | marked _ hm1 _ =>
        intro b
        have hmzero : m = 0 := by omega
        subst m
        change IsFiniteMeasure
          (nativePositionFirstTaylorRow (referenceUV_reanchor (.inr (0 : Fin 1))) U b).variation
        exact receiverSourceFirstTaylorRow_isFinite U hSecond b

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
end
