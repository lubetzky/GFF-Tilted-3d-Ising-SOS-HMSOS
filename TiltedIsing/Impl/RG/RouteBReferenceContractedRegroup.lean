-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceContractedReceiver
public import TiltedIsing.Impl.RG.RouteBReferenceParentFibreTaylor
import all TiltedIsing.Impl.RG.SelectedFiniteWindowStagedContractedRegroup

/-! # Regrouping the contracted ordinary Fourier series by native parents -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Test a cut at one field degree, keeping its native derivative list. -/
@[expose] noncomputable def packet9RouteB_retainedCutReceiver
    {f n : ℕ} (D : AdaptedInfraredCutoffData) (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane)
    (β : ReceiverLegs n) (ds : Fin n → List (Fin 2)) (V : VM n 0) : ℂ := by
  classical
  exact if h : n = f then
    receiverAlt (cast (congrArg (fun l => Fin l → Bool × Bool) h.symm) α)
      (cast (congrArg (fun l => Slots l 0 → Plane) h.symm) μ) (fun γ q =>
        if γ = β then receiverLeaf D V ds q - receiverLocal D ds V q else 0)
    else 0

private theorem retainedCutReceiver_hasSum {J : Type*} {f n : ℕ}
    (D : AdaptedInfraredCutoffData) (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane)
    (β : ReceiverLegs n) (ds : Fin n → List (Fin 2)) (V : J → VM n 0) (W : VM n 0)
    (H : ∀ q, HasSum (fun t => receiverLeaf D (V t) ds q - receiverLocal D ds (V t) q)
      (receiverLeaf D W ds q - receiverLocal D ds W q)) :
    HasSum (fun t => packet9RouteB_retainedCutReceiver D α μ β ds (V t))
      (packet9RouteB_retainedCutReceiver D α μ β ds W) := by
  classical
  by_cases hn : n = f
  · subst n
    simp only [packet9RouteB_retainedCutReceiver, dite_eq_left rfl, cast_eq, receiverAlt]
    refine hasSum_sum (fun π _ => HasSum.mul_left _ (hasSum_sum (fun γ _ => ?_)))
    by_cases hγ : γ = β
    · simp only [ite_eq_left hγ]
      exact (H _).mul_left _
    · simp only [ite_eq_right hγ, mul_zero]
      exact hasSum_zero
  · simpa only [packet9RouteB_retainedCutReceiver, dite_eq_right hn] using
      (hasSum_zero : HasSum (fun _ : J => (0 : ℂ)) 0)

/-- A grouped retained cut with at least one contraction. -/
abbrev ContractedCut {r : ℕ} (p : Fin (r+1) → SelectedScalarInputWord) :=
  {b : FiniteWindowPositiveCut p // 0 < (finiteWindowGroupedCut p b).pairs}

/-- Evaluate a contracted cut on the chosen incoming parent measures. -/
@[expose] noncomputable def packet9RouteB_groupedParentCutReceiver {r f : ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane)
    (p : Fin (r+1) → SelectedScalarInputWord) (b : ContractedCut p)
    (Y : ∀ i, VM (p i).1.val 0) : ℂ :=
  let K := finiteWindowGroupedCut p b.val
  let d (i : Fin (r+1)) := selectedPlaneDirections ∘ (p i).2
  let β (l : Fin K.degree) : SelectedPlaneLeg :=
    let a := K.pick (.inr (.inr l))
    (p a.1).2 a.2
  let V := K.coefficient (nativePositionShellGeometryP D g j) 0 d (noSource r)
    Y (fun _ => 1) ((r+1 : ℂ)⁻¹)
  packet9RouteB_retainedCutReceiver D α μ β (K.directions d) V

/-- Evaluate the contracted cut with the native parents and derivative lists. -/
@[expose] noncomputable def packet9RouteB_nativeParentCutReceiver {I : Fin 2 → Type} {r f : ℕ}
    (L : NativePositionWordLabels I) (Y : NativePositionWords L)
    (hd : ∀ t k, (L.directions 0 t k).length ≤ 2)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane) (t : Fin (r+1) → I 0)
    (b : ContractedCut (nativePositionGroupedWordIndex L hd ∘ t)) : ℂ :=
  let K := finiteWindowGroupedCut (nativePositionGroupedWordIndex L hd ∘ t) b.val
  let d (i : Fin (r+1)) := L.directions 0 (t i)
  let β (l : Fin K.degree) : SelectedPlaneLeg :=
    let a := K.pick (.inr (.inr l))
    (nativePositionGroupedWordIndex L hd (t a.1)).2 a.2
  let V := K.coefficient (nativePositionShellGeometryP D g j) 0 d (noSource r)
    (fun k => Y 0 (t k)) (fun _ => 1) ((r+1 : ℂ)⁻¹)
  packet9RouteB_retainedCutReceiver D α μ β (K.directions d) V

/-- At fixed arity, grouping each incoming native word preserves the
entire Taylor-subtracted receiver series, with the repeated parent
occurrences indexed independently in the product fibre. -/
theorem packet9RouteB_contractedReceiver_regroup
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g : ℂ) (j : ℕ) (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 →
      ∀ {I : Fin 2 → Type} [Countable (I 0)] (L : NativePositionWordLabels I)
        (Y : NativePositionWords L) (U : SelectedPlaneWords)
        (hd : ∀ t k, (L.directions 0 t k).length ≤ 2) (r : ℕ)
        {f : ℕ} (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane),
      let tag := nativePositionGroupedWordIndex L hd
      let x (q : SelectedScalarInputWord) (t : {t // tag t = q}) : VM q.1.val 0 :=
        cast (congrArg (fun y : SelectedScalarInputWord => VM y.1.val 0) t.property) (Y 0 t.val)
      let C := packet9RouteB_nativeParentCutReceiver L Y hd D g j α μ (r := r)
      (∀ q, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x q t).variation) < ⊤) →
      (∀ q E, MeasurableSet E → HasSum (fun t => x q t E) (U q.1.val 0 q.2 Fin.elim0 E)) →
      Summable (fun t : Σ t, ContractedCut (tag ∘ t) => C t.1 t.2) →
      (∑' (p : Fin (r+1) → SelectedScalarInputWord), ∑' b : ContractedCut p, packet9RouteB_groupedParentCutReceiver D g j α μ p b
        (fun k => U (p k).1.val 0 (p k).2 Fin.elim0)) = ∑' (t : Fin (r+1) → I 0), ∑' b, C t b := by
  obtain ⟨κ₀,hκ₀,H⟩ := packet9RouteB_ordinaryCut_remainder_hasSum_of_parentFibres P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j κ hκ hcap D R hz I _ L Y U hd r f α μ tag x C hMass hSet hSum
  let F (p : Fin (r+1) → SelectedScalarInputWord) (b : ContractedCut p)
      (a : ∀ k, {t // tag t = p k}) := packet9RouteB_groupedParentCutReceiver D g j α μ p b (fun k => x (p k) (a k))
  let G (p : Fin (r+1) → SelectedScalarInputWord) (b : ContractedCut p) :=
    packet9RouteB_groupedParentCutReceiver D g j α μ p b (fun k => U (p k).1.val 0 (p k).2 Fin.elim0)
  have hF (p) (b : ContractedCut p) (a : ∀ k, {t // tag t = p k}) :
      F p b a = C (fun k => (a k).val)
        (cast (congrArg (fun p => ContractedCut p) (funext fun k => (a k).property)).symm b) := by
    suffices h : ∀ (t : Fin (r+1) → I 0) (ht : tag ∘ t = p),
        F p b (fun k => ⟨t k, congrFun ht k⟩) =
          C t (cast (congrArg (fun p => ContractedCut p) ht).symm b) by
      exact h _ (funext fun k => (a k).property)
    intro t ht
    subst p
    simp only [cast_eq, F, x, C, packet9RouteB_groupedParentCutReceiver, packet9RouteB_nativeParentCutReceiver, packet9RouteB_retainedCutReceiver]
    split
    · exact packet9RouteB_parentCutRemainder_eq_native L Y hd D g j t b.val _ _
    · rfl
  have hG (p) (b : ContractedCut p) : HasSum (F p b) (G p b) := by
    have h := H i g j (nativeStepRatio D g j) κ hκ hcap hz hz ⟨p,b.val⟩
      (fun k => {t // tag t = p k}) (fun k => x (p k)) U (fun k => hMass (p k)) (fun k => hSet (p k))
    exact retainedCutReceiver_hasSum D α μ _ _ _ _ h.2.2
  exact tsum_parentCuts tag (fun p => ContractedCut p) C G F hF hG hSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
