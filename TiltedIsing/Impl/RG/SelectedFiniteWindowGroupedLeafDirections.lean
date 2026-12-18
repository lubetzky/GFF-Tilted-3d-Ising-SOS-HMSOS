-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLabelSum
public import TiltedIsing.Impl.RG.SelectedReceiverAction
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Plane leaf symbols under grouping by receiver jets -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- At conserving momenta the signed singleton pushforward reads as the
original plane measure with the slot momenta permuted. -/
theorem planeLeafReadout_signed_reanchoredPerm {f : ℕ} (P : GMT20Parameters)
    {s : ℝ} (hs : 0 < s) (U : VM f 0) [IsFiniteMeasure U.variation]
    (π : Equiv.Perm (Fin f ⊕ Fin 0)) (pin : Fin f ⊕ Fin 0) (c : ℝ)
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) (hμ : ∑ k, μ k = 0) :
    planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
      (c • U.map (fun x => referenceUV_reanchor pin (x ∘ π))) μ =
    (c : ℂ) * planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
      U (μ ∘ π.symm) := by
  let φ (x : Pos f 0) := referenceUV_reanchor pin (x ∘ π)
  have hφ : Measurable φ := (referenceUV_reanchor_measurable pin).comp
    (measurable_pi_iff.mpr fun k => measurable_pi_apply (π k))
  let F := planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs μ
  have hF : Measurable F :=
    measurable_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs μ
  have hFi : U.Integrable (F ∘ φ) := by
    refine (integrable_const (1 : ℝ)).mono' (hF.comp hφ).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x =>
      (norm_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0)
        P hs μ (φ x)).le
  unfold planeLeafReadout
  change (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; c • U.map φ]) = _
  rw [VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul,
    VectorMeasure.integral_map hφ hF.aestronglyMeasurable hFi]
  congr 1
  refine VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change planeRetainedTest P hs μ (referenceUV_reanchor pin (x ∘ π)) =
    planeRetainedTest P hs (μ ∘ π.symm) x
  rw [planeRetainedTest_reanchor P hs μ hμ]
  unfold planeRetainedTest
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
    Equiv.prod_comp π (fun k => Complex.exp (planeLinePairing P hs (μ (π.symm k)) (x k)))

/-- Encoding a derivative list by its receiver jet preserves the signed plane
leaf at every momentum. The jet stores the counts of the two directions,
which determine the derivative multiplier. -/
theorem planeLabelTerm_receiverJet {I : Type} (D : AdaptedInfraredCutoffData)
    (f : I → ℕ) (col : ∀ l, Fin (f l) → Bool × Bool)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (hd : ∀ l k, (dirs l k).length ≤ 2) (U : ∀ l, VM (f l) 0)
    (N : ℕ) (l : I) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ) :
    planeLabelTerm D f col
      (fun l k => selectedPlaneDirections (col l k, receiverJet (dirs l k) (hd l k))) U N l β p =
    planeLabelTerm D f col dirs U N l β p := by
  classical
  unfold planeLabelTerm
  split_ifs with hf
  · refine Finset.sum_congr rfl fun π _ => congrArg (_ * ·) ?_
    unfold planeColourLeaf
    split_ifs
    · unfold planeLatticeLeaf planeLeafSymbolTerm
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [planeDerivFactor_eq, planeDerivFactor_eq, receiverJet_counts, receiverJet_counts]
    · rfl
  · rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
