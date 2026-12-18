-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePerLabelDerivative
public import TiltedIsing.Impl.Reference.PlaneTrimLabel
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Derivatives and a common envelope for quadratic label terms -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters

/-- The derivative of one signed, colour-matched quadratic label term along a common momentum
ray. The colour condition is fixed along the ray; unmatched permutations contribute zero. -/
noncomputable def planeLabelTermQuadraticDerivative
    (D : AdaptedInfraredCutoffData) {I : Type*}
    (col : ∀ ℓ : I, Fin 2 → Bool × Bool)
    (U : ∀ ℓ : I, VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ℓ : I) (β : Fin 2 → Fin 4) (u : Fin 2 → ℝ × ℝ) (a : ℝ) : ℂ :=
  ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
    if h : ∀ x, planeColourOfLabel D (β (π x)) = col ℓ x then
      ∫ᵛ x, quadExponent (packet7C3Parameters D) (planeHalf_pos D)
          (planeRetainedMomenta (fun x => β (π x)) (fun x => u (π x))) x *
        Complex.exp ((a : ℂ) * quadExponent (packet7C3Parameters D) (planeHalf_pos D)
          (planeRetainedMomenta (fun x => β (π x)) (fun x => u (π x))) x)
        ∂[ContinuousLinearMap.mul ℝ ℂ; U ℓ]
    else 0

private theorem planeRetainedMomenta_smul_ray {n : ℕ} (α : Fin n → Fin 4)
    (u : Fin n → ℝ × ℝ) (a : ℝ) :
    planeRetainedMomenta α (fun i => a • u i) =
      fun k => a • planeRetainedMomenta α u k := by
  funext k
  cases k with
  | inl i =>
      simp only [planeRetainedMomenta, Sum.elim_inl]
      rw [show jetLabelSign (α i) • (a • u i) = a • (jetLabelSign (α i) • u i) by
        simp [smul_smul, mul_comm]]
      exact referenceWickCenterMomentum_smul a _
  | inr i => exact Fin.elim0 i

/-- The actual degree-two label term has a derivative at every real momentum on the ray. -/
theorem hasDerivAt_planeLabelTerm_quadratic
    (D : AdaptedInfraredCutoffData) {I : Type*}
    (col : ∀ ℓ : I, Fin 2 → Bool × Bool)
    (U : ∀ ℓ : I, VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hneut : ∀ ℓ, PlaneFlavourNeutral D (col ℓ))
    (β : Fin 2 → Fin 4) (u : Fin 2 → ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p β u i = 0)
    (R : ℝ) (hR : 0 ≤ R) (hu : ∀ i, momentumNorm (D.A (u i)) ≤ R)
    (hmom : ∀ (ℓ : I) (i j : Fin 2 ⊕ Fin 0),
      Integrable (fun x => ‖x i - x j‖ ^ 2) (U ℓ).variation)
    [∀ ℓ, IsFiniteMeasure (U ℓ).variation]
    (ℓ : I) (a : ℝ) :
    HasDerivAt
      (fun t : ℝ => planeLabelTerm D (fun _ : I => 2) col (fun _ _ => []) U
        2 ℓ β (fun i => t • u i))
      (planeLabelTermQuadraticDerivative D col U ℓ β u a) a := by
  have hray (t : ℝ) :
      planeLabelTerm D (fun _ : I => 2) col (fun _ _ => []) U 2 ℓ β
          (fun i => t • u i) =
        ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
          if h : ∀ x, planeColourOfLabel D (β (π x)) = col ℓ x then
            planeLeafReadout (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0)
              (packet7C3Parameters D) (planeHalf_pos D) (U ℓ)
              (fun k => t • planeRetainedMomenta (fun x => β (π x))
                (fun x => u (π x)) k)
          else 0 := by
    unfold planeLabelTerm
    simp only [dif_pos rfl]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases h : ∀ x, planeColourOfLabel D (β (π x)) = col ℓ x
    · have hcast : ∀ x : Fin 2,
          planeColourOfLabel D (β (π (Fin.cast rfl x))) = col ℓ x := by
        simpa using h
      simp only [planeColourLeaf, hcast, h]
      simp only [Fin.cast_eq_self]
      congr 1
      unfold planeLatticeLeaf
      have hdirs : ordinaryJetOrder (fun _ : Fin 2 => []) = 0 := by
        simp [ordinaryJetOrder]
      rw [planeLeafSymbolTerm_noDirs (packet7C3Parameters D)
        (planeHalf_pos D) (fun _ : Fin 2 => []) hdirs (U ℓ)
        (Sum.elim (fun x => referenceWickCenterMomentum
          (jetLabelSign (β (π x)) • (t • u (π x)))) finZeroElim)]
      change planeLeafReadout (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0)
        (packet7C3Parameters D) (planeHalf_pos D) (U ℓ)
        (planeRetainedMomenta (fun x => β (π x)) (fun x => t • u (π x))) =
        planeLeafReadout (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0)
          (packet7C3Parameters D) (planeHalf_pos D) (U ℓ)
          (fun k => t • planeRetainedMomenta (fun x => β (π x)) (fun x => u (π x)) k)
      rw [planeRetainedMomenta_smul_ray]
    · simp [planeColourLeaf, h]
  have hderivπ (π : Equiv.Perm (Fin 2)) :
      HasDerivAt
        (fun t : ℝ => (Equiv.Perm.sign π : ℂ) *
          (if h : ∀ x, planeColourOfLabel D (β (π x)) = col ℓ x then
            planeLeafReadout (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0)
              (packet7C3Parameters D) (planeHalf_pos D) (U ℓ)
              (fun k => t • planeRetainedMomenta (fun x => β (π x))
                (fun x => u (π x)) k)
          else 0))
        ((Equiv.Perm.sign π : ℂ) *
          (if h : ∀ x, planeColourOfLabel D (β (π x)) = col ℓ x then
            ∫ᵛ x, quadExponent (packet7C3Parameters D) (planeHalf_pos D)
                (planeRetainedMomenta (fun x => β (π x)) (fun x => u (π x))) x *
              Complex.exp ((a : ℂ) * quadExponent (packet7C3Parameters D)
                (planeHalf_pos D)
                (planeRetainedMomenta (fun x => β (π x)) (fun x => u (π x))) x)
              ∂[ContinuousLinearMap.mul ℝ ℂ; U ℓ]
          else 0)) a := by
    by_cases hmatch : ∀ x, planeColourOfLabel D (β (π x)) = col ℓ x
    · have hneutralπ := planeRetainedMomenta_sum_eq_zero D (col ℓ) (hneut ℓ)
        π β u hcons hmatch
      have hread := hasDerivAt_planeQuadraticLeafReadout_smul D
        (fun x => β (π x)) (fun x => u (π x)) (U ℓ) hneutralπ R hR
        (fun x => hu (π x)) (hmom ℓ) a
      simpa [hmatch] using hread.const_mul (Equiv.Perm.sign π : ℂ)
    · simpa [hmatch] using (hasDerivAt_const a (0 : ℂ)).const_mul
        (Equiv.Perm.sign π : ℂ)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun π _ => hderivπ π)
  apply hsum.congr_of_eventuallyEq
  filter_upwards with t
  exact hray t

/-- The derivative of each degree-two row is bounded uniformly along the ray by its first
displacement moment. The resulting envelope is summable under the plane family mass bound. -/
theorem planeLabelTermDerivativeEnvelope_of_planeMass
    (D : AdaptedInfraredCutoffData) {I : Type*} [Countable I]
    (col : ∀ ℓ : I, Fin 2 → Bool × Bool)
    (U : ∀ ℓ : I, VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hneut : ∀ ℓ, PlaneFlavourNeutral D (col ℓ))
    (β : Fin 2 → Fin 4) (u : Fin 2 → ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p β u i = 0)
    (R κ ρ s r : ℝ) (hR : 0 ≤ R) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hr : 0 < r)
    (hu : ∀ i, momentumNorm (D.A (u i)) ≤ R)
    (hmass : nativeJetPlaneFamilyMass (m := 0) (fun _ : I => 2) κ ρ s r
      (fun _ _ => []) U < ⊤) :
    ∃ M : I → ℝ, Summable M ∧
      ∀ ℓ a, HasDerivAt
        (fun t : ℝ => planeLabelTerm D (fun _ : I => 2) col (fun _ _ => []) U
          2 ℓ β (fun i => t • u i))
        (planeLabelTermQuadraticDerivative D col U ℓ β u a) a ∧
        ‖planeLabelTermQuadraticDerivative D col U ℓ β u a‖ ≤ M ℓ := by
  have hdata := planeLabelMomentData_of_planeFamilyMass (fun _ : I => 2)
    (fun _ _ => []) U κ ρ s r hκ hρ hs hr (fun _ => by decide)
    (lt_top_iff_ne_top.mp hmass)
  letI instFinite : ∀ ℓ, IsFiniteMeasure (U ℓ).variation := fun ℓ => (hdata ℓ).1
  have hmom : ∀ (ℓ : I) (i j : Fin 2 ⊕ Fin 0),
      Integrable (fun x => ‖x i - x j‖ ^ 2) (U ℓ).variation := by
    intro ℓ i j
    have h := (hdata ℓ).2.2
    simpa using h i j
  have hdisp := planeFamily_displacementMoment_summable_of_mass
    (deg := fun _ : I => 2) (dirs := fun _ _ => []) U κ ρ s r hκ hρ hs hr
    (fun _ => rfl) (by
      intro ℓ
      unfold ordinaryJetOrder
      simp) hmass
  let C : ℝ :=
    (Fintype.card (Equiv.Perm (Fin 2)) : ℝ) * (2 * planeSlotConst D * R)
  let M : I → ℝ := fun ℓ => C *
    ∫ x, ‖x (.inl (1 : Fin 2)) - x (.inl (0 : Fin 2))‖ ∂(U ℓ).variation
  have hMreal (ℓ : I) :
      ∫ x, ‖x (.inl (1 : Fin 2)) - x (.inl (0 : Fin 2))‖ ∂(U ℓ).variation =
        (∫⁻ x, ENNReal.ofReal ‖x (.inl ⟨1, by decide⟩) -
          x (.inl ⟨0, by decide⟩)‖ ∂(U ℓ).variation).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (μ := (U ℓ).variation)
      (f := fun x => ‖x (.inl (1 : Fin 2)) - x (.inl (0 : Fin 2))‖)
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (by fun_prop)]
    congr 2
  have hM : Summable M := by
    have h := hdisp.1.mul_left C
    exact h.congr fun ℓ => by simp [M, C, hMreal]
  refine ⟨M, hM, ?_⟩
  intro ℓ a
  refine ⟨hasDerivAt_planeLabelTerm_quadratic D col U hneut β u hcons R hR hu
    hmom ℓ a, ?_⟩
  have hformula :
      planeLabelTermQuadraticDerivative D col U ℓ β u a =
        ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
          (if h : ∀ x, planeColourOfLabel D (β (π x)) = col ℓ x then
            ∫ᵛ x, quadExponent (packet7C3Parameters D) (planeHalf_pos D)
                (planeRetainedMomenta (fun x => β (π x)) (fun x => u (π x))) x *
              Complex.exp ((a : ℂ) * quadExponent (packet7C3Parameters D)
                (planeHalf_pos D)
                (planeRetainedMomenta (fun x => β (π x)) (fun x => u (π x))) x)
              ∂[ContinuousLinearMap.mul ℝ ℂ; U ℓ]
          else 0) := rfl
  rw [hformula]
  calc
    _ ≤ ∑ π : Equiv.Perm (Fin 2),
        ‖((Equiv.Perm.sign π : ℂ) * (if h : ∀ x,
          planeColourOfLabel D (β (π x)) = col ℓ x then
          ∫ᵛ x, quadExponent (packet7C3Parameters D) (planeHalf_pos D)
              (planeRetainedMomenta (fun x => β (π x)) (fun x => u (π x))) x *
            Complex.exp ((a : ℂ) * quadExponent (packet7C3Parameters D)
              (planeHalf_pos D)
              (planeRetainedMomenta (fun x => β (π x)) (fun x => u (π x))) x)
            ∂[ContinuousLinearMap.mul ℝ ℂ; U ℓ] else 0))‖ := norm_sum_le _ _
    _ ≤ ∑ _π : Equiv.Perm (Fin 2),
        (2 * planeSlotConst D * R) *
          ∫ x, ‖x (.inl (1 : Fin 2)) - x (.inl (0 : Fin 2))‖ ∂(U ℓ).variation := by
      apply Finset.sum_le_sum
      intro π _
      by_cases hmatch : ∀ x, planeColourOfLabel D (β (π x)) = col ℓ x
      · simp only [hmatch, if_pos]
        rw [norm_mul]
        have hsign : ‖(Equiv.Perm.sign π : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;> simp [h1]
        rw [hsign, one_mul]
        exact norm_planeQuadraticLeafReadout_smul_deriv_le D
          (fun x => β (π x)) (fun x => u (π x)) (U ℓ) R hR
          (fun x => hu (π x)) (hmom ℓ) a
      · simp [hmatch]
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) (planeSlotConst_nonneg D)) hR)
          (integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => norm_nonneg _))
    _ = M ℓ := by
      simp [M, C, Finset.sum_const, Fintype.card_perm, Fintype.card_fin]
      ring

/-- A zero-momentum quadratic leaf readout is the total mass of its coefficient measure. -/
theorem planeLeafReadout_zero_eq_mass (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] :
    planeLeafReadout (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0)
      P hs U (fun _ => 0) = U Set.univ := by
  unfold planeLeafReadout
  have hphase : planeLeafPhase (r := 0) (f := fun _ => 2) (src := fun _ => 0)
      (v := 0) P hs (fun _ => 0) = fun _ => 1 := by
    funext x
    simp [planeLeafPhase]
  rw [hphase, VectorMeasure.integral_const, ContinuousLinearMap.mul_apply']
  simp

/-- The degree-two local term is the zero-momentum value plus the derivative along its momentum
ray. This is the leafwise identity that feeds the termwise label-series interchange. -/
theorem planeLabelTerm_zero_add_derivative_eq_planeLabelLoc
    (D : AdaptedInfraredCutoffData) {I : Type*}
    (col : ∀ ℓ : I, Fin 2 → Bool × Bool)
    (U : ∀ ℓ : I, VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ ℓ, IsFiniteMeasure (U ℓ).variation]
    (hneut : ∀ ℓ, PlaneFlavourNeutral D (col ℓ))
    (β : Fin 2 → Fin 4) (u : Fin 2 → ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p β u i = 0)
    (ℓ : I) :
    planeLabelTerm D (fun _ : I => 2) col (fun _ _ => []) U 2 ℓ β (fun _ => 0) +
        planeLabelTermQuadraticDerivative D col U ℓ β u 0 =
      planeLabelLoc D (fun _ : I => 2) col (fun _ _ => []) U 2 ℓ β u := by
  classical
  unfold planeLabelTerm planeLabelTermQuadraticDerivative planeLabelLoc
  have hdeg : (fun _ : I => 2) ℓ = 2 := rfl
  rw [dif_pos hdeg]
  simp only [Fin.cast_eq_self]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hmatch : ∀ x, planeColourOfLabel D (β (π x)) = col ℓ x
  · have hneutralπ := planeRetainedMomenta_sum_eq_zero D (col ℓ) (hneut ℓ)
      π β u hcons hmatch
    have hleaf0 : planeColourLeaf (r := 0) (f := fun _ : Fin 1 => 2)
        (v := 0) D (col ℓ) (U ℓ) (fun _ : Fin 2 => [])
        (fun x => β (π x)) (fun _ => 0) = U ℓ Set.univ := by
      unfold planeColourLeaf
      rw [if_pos hmatch, planeLatticeLeaf]
      rw [planeLeafSymbolTerm_noDirs (packet7C3Parameters D) (planeHalf_pos D)
        (fun _ : Fin 2 => []) (by simp [ordinaryJetOrder]) (U ℓ)]
      have hzero : planeRetainedMomenta (fun x => β (π x)) (fun _ => (0 : ℝ × ℝ)) =
          fun _ => 0 := by
        funext k
        cases k with
        | inl i => simp [planeRetainedMomenta, referenceWickCenterMomentum]
        | inr i => exact Fin.elim0 i
      change planeLeafReadout (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0)
        (packet7C3Parameters D) (planeHalf_pos D) (U ℓ)
        (planeRetainedMomenta (fun x => β (π x)) (fun _ => (0 : ℝ × ℝ))) = U ℓ Set.univ
      rw [hzero, planeLeafReadout_zero_eq_mass]
    have hfm : planeFirstMoment (packet7C3Parameters D) (planeHalf_pos D) (U ℓ)
        (planeRetainedMomenta (fun x => β (π x)) (fun x => u (π x))) =
        ∫ᵛ x, quadExponent (packet7C3Parameters D) (planeHalf_pos D)
          (planeRetainedMomenta (fun x => β (π x)) (fun x => u (π x))) x
          ∂[ContinuousLinearMap.mul ℝ ℂ; U ℓ] := by
      simp [planeFirstMoment, quadExponent, quadDisplacement]
    have hloc : planeTrimLocal (packet7C3Parameters D) (planeHalf_pos D)
        (fun _ : Fin 2 => []) (U ℓ)
        (planeRetainedMomenta (fun x => β (π x)) (fun x => u (π x))) =
        U ℓ Set.univ + planeFirstMoment (packet7C3Parameters D) (planeHalf_pos D)
          (U ℓ) (planeRetainedMomenta (fun x => β (π x)) (fun x => u (π x))) := by
      simp [planeTrimLocal, ordinaryJetOrder]
    rw [hleaf0]
    simp [hmatch, hloc, hfm]
    ring
  · simp [planeColourLeaf, hmatch]

end TiltedIsing.Impl.Reference.Packet7R1
