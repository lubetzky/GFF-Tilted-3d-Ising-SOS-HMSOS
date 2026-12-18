-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTrimSecond
import Mathlib.Tactic

/-! # The plane trim at the level of one block

Step (b4-trim). For a block of degree `f` with derivative labels `dirs` and zero sources,
the sum over the branches of its Taylor trim (`NativePositionTrim.measure` for the plane geometry)
of the leaf symbol terms is, at neutral slot momenta `μ`, the leaf symbol term of the block minus
the local term `planeTrimLocal`: its total mass in the quartic sector, the derivative factors times
its mass in the slope sector, its mass plus the first moment of the plane pairing of the
displacement in the quadratic sector, and zero in every irrelevant sector. -/

public section

open Classical MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section local_term

variable (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)

/-- The first moment of the plane pairing of the displacement between the first two fields. -/
@[expose] noncomputable def planeFirstMoment {f : ℕ}
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) : ℂ :=
  if h : 1 < f then
    ∫ᵛ x, planeLinePairing P hs (μ (.inl ⟨1, h⟩))
      (x (.inl ⟨1, h⟩) - x (.inl ⟨0, by omega⟩)) ∂[ContinuousLinearMap.mul ℝ ℂ; U]
  else 0

/-- The local (Taylor polynomial) term subtracted by the trim of a block, as a function of the
block degree and derivative order. -/
@[expose] noncomputable def planeTrimLocal {f : ℕ} (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) : ℂ :=
  if f = 4 ∧ ordinaryJetOrder dirs = 0 then U Set.univ
  else if f = 2 ∧ ordinaryJetOrder dirs = 1 then
    (∏ l : Fin f, planeDerivFactor P hs (μ (.inl l)) (dirs l)) * U Set.univ
  else if f = 2 ∧ ordinaryJetOrder dirs = 0 then U Set.univ + planeFirstMoment P hs U μ
  else 0

theorem planeTrimLocal_of_keep {f : ℕ} (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane)
    (h : 3 ≤ f / 2 + (ordinaryJetOrder dirs + 0)) : planeTrimLocal P hs dirs U μ = 0 := by
  unfold planeTrimLocal
  have h1 : ¬ (f = 4 ∧ ordinaryJetOrder dirs = 0) := by
    rintro ⟨rfl, h0⟩; omega
  have h2 : ¬ (f = 2 ∧ ordinaryJetOrder dirs = 1) := by
    rintro ⟨rfl, h0⟩; omega
  have h3 : ¬ (f = 2 ∧ ordinaryJetOrder dirs = 0) := by
    rintro ⟨rfl, h0⟩; omega
  rw [if_neg h1, if_neg h2, if_neg h3]

end local_term

section cases

variable (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)

theorem ordinaryJetOrder_eq_zero_iff {f : ℕ} (dirs : Fin f → List (Fin 2)) :
    ordinaryJetOrder dirs = 0 ↔ ∀ l, dirs l = [] := by
  unfold ordinaryJetOrder
  rw [Finset.sum_eq_zero_iff]
  simp

theorem planeLeafSymbolTerm_noDirs {f : ℕ} (dirs : Fin f → List (Fin 2)) (h : ordinaryJetOrder dirs = 0)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) :
    planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs U dirs μ =
      planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs U μ := by
  unfold planeLeafSymbolTerm
  have := (ordinaryJetOrder_eq_zero_iff dirs).mp h
  simp [this, planeDerivFactor]

/-- The quadratic sector. -/
theorem planeTrim_leafSum_quadratic {f : ℕ} {dirs : Fin f → List (Fin 2)} (hf : f = 2)
    (hm : (0 : ℕ) = 0) (h : ordinaryJetOrder dirs = 0)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hmom : ∀ l l' : Fin f ⊕ Fin 0,
      Integrable (fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ => ‖x l - x l'‖ ^ 2) U.variation)
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) (hμ : ∑ k, μ k = 0) :
    ∑ b : (NativePositionTrim.quadratic hf hm h).Branch,
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
        ((NativePositionTrim.quadratic hf hm h).measure nativePositionTrimGeometryP U b)
        ((NativePositionTrim.quadratic hf hm h).directions b) μ =
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs U dirs μ -
        planeTrimLocal P hs dirs U μ := by
  subst hf
  have h1 := planeQuadraticTrim_leafSum P hs U (hmom (.inl 1) (.inl 0)) μ hμ
  rw [planeLeafSymbolTerm_noDirs P hs dirs h U μ]
  have hloc : planeTrimLocal P hs dirs U μ = U Set.univ + planeFirstMoment P hs U μ := by
    unfold planeTrimLocal
    rw [if_neg (by rintro ⟨h4, _⟩; omega), if_neg (by rintro ⟨_, h1⟩; omega), if_pos ⟨rfl, h⟩]
  have hfm : planeFirstMoment P hs U μ =
      ∫ᵛ x, quadExponent P hs μ x ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
    simp [planeFirstMoment, quadExponent, quadDisplacement]
  rw [hloc, hfm, ← sub_sub]
  rw [← h1]
  refine Fintype.sum_equiv (Equiv.refl (Fin 2 × Fin 2)) _ _ (fun b => ?_)
  rfl

theorem integrable_norm_of_sq {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {g : X → ℝ × ℝ} (hg : AEStronglyMeasurable g ν)
    (h : Integrable (fun x => ‖g x‖ ^ 2) ν) : Integrable (fun x => ‖g x‖) ν := by
  refine (h.add (integrable_const (1 : ℝ))).mono' hg.norm (Filter.Eventually.of_forall fun x => ?_)
  simp only [norm_norm, Pi.add_apply]
  nlinarith [norm_nonneg (g x), sq_nonneg (‖g x‖ - 1 / 2)]

/-- The slope sector. -/
theorem planeTrim_leafSum_slope {f : ℕ} {dirs : Fin f → List (Fin 2)} (hf : f = 2)
    (hm : (0 : ℕ) = 0) (h : ordinaryJetOrder dirs = 1)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hmom : ∀ l l' : Fin f ⊕ Fin 0,
      Integrable (fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ => ‖x l - x l'‖ ^ 2) U.variation)
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) (hμ : ∑ k, μ k = 0) :
    ∑ b : (NativePositionTrim.slope hf hm h).Branch,
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
        ((NativePositionTrim.slope hf hm h).measure nativePositionTrimGeometryP U b)
        ((NativePositionTrim.slope hf hm h).directions b) μ =
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs U dirs μ -
        planeTrimLocal P hs dirs U μ := by
  subst hf
  have hΔ : Integrable (fun x => ‖quadDisplacement x‖) U.variation :=
    integrable_norm_of_sq continuous_quadDisplacement.aestronglyMeasurable (hmom (.inl 1) (.inl 0))
  have h1 := planeSlopeTrim_leafSum P hs U hΔ (dirs 0) (dirs 1) μ hμ
  have hdirs : ![dirs 0, dirs 1] = dirs := by
    funext i; fin_cases i <;> rfl
  rw [hdirs] at h1
  have hloc : planeTrimLocal P hs dirs U μ =
      (∏ l : Fin 2, planeDerivFactor P hs (μ (.inl l)) (dirs l)) * U Set.univ := by
    unfold planeTrimLocal
    rw [if_neg (by rintro ⟨h4, _⟩; omega), if_pos ⟨rfl, h⟩]
  rw [hloc, ← h1]
  refine Fintype.sum_equiv (Equiv.refl (Fin 2)) _ _ (fun b => ?_)
  rfl

/-- The quartic sector. -/
theorem planeTrim_leafSum_quartic {f : ℕ} {dirs : Fin f → List (Fin 2)} (hf : f = 4)
    (hm : (0 : ℕ) = 0) (h : ordinaryJetOrder dirs = 0)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hmom : ∀ l l' : Fin f ⊕ Fin 0,
      Integrable (fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ => ‖x l - x l'‖ ^ 2) U.variation)
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) (hμ : ∑ k, μ k = 0) :
    ∑ b : (NativePositionTrim.quartic hf hm h).Branch,
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
        ((NativePositionTrim.quartic hf hm h).measure nativePositionTrimGeometryP U b)
        ((NativePositionTrim.quartic hf hm h).directions b) μ =
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs U dirs μ -
        planeTrimLocal P hs dirs U μ := by
  subst hf
  have h1 := planeFirstTaylor_leafSum P hs (.inl (0 : Fin 4)) U (fun l =>
    integrable_norm_of_sq (g := fun x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ => x l - x (.inl 0))
      (((continuous_apply l).sub (continuous_apply (Sum.inl (0 : Fin 4) : Fin 4 ⊕ Fin 0))).aestronglyMeasurable)
      (hmom l (.inl 0))) μ hμ
  rw [planeLeafSymbolTerm_noDirs P hs dirs h U μ]
  have hloc : planeTrimLocal P hs dirs U μ = U Set.univ := by
    unfold planeTrimLocal
    rw [if_pos ⟨rfl, h⟩]
  rw [hloc, ← h1]
  refine Fintype.sum_equiv (Equiv.refl (Fin 4 × Fin 2)) _ _ (fun b => ?_)
  rfl

/-- The irrelevant sector: the trim is the identity and nothing is subtracted. -/
theorem planeTrim_leafSum_keep {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (hk : 3 ≤ f / 2 + (ordinaryJetOrder dirs + 0))
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) :
    ∑ b : (NativePositionTrim.keep (m := 0) (dirs := dirs) hk).Branch,
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
        ((NativePositionTrim.keep (m := 0) (dirs := dirs) hk).measure nativePositionTrimGeometryP U b)
        ((NativePositionTrim.keep (m := 0) (dirs := dirs) hk).directions b) μ =
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs U dirs μ -
        planeTrimLocal P hs dirs U μ := by
  rw [planeTrimLocal_of_keep P hs dirs U μ hk, sub_zero]
  refine (Fintype.sum_equiv (Equiv.refl Unit) _ (fun _ => planeLeafSymbolTerm (r := 0)
    (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs U dirs μ) (fun b => rfl)).trans ?_
  simp

/-- The plane trim of one ordinary block: the sum over the branches of the leaf symbol terms is the
leaf symbol term of the block minus its local term. -/
theorem planeTrim_leafSum {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 0 dirs)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hmom : ∀ l l' : Fin f ⊕ Fin 0,
      Integrable (fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ => ‖x l - x l'‖ ^ 2) U.variation)
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) (hμ : ∑ k, μ k = 0) :
    ∑ b : trim.Branch,
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
        (trim.measure nativePositionTrimGeometryP U b) (trim.directions b) μ =
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs U dirs μ -
        planeTrimLocal P hs dirs U μ := by
  cases trim with
  | keep hk => exact planeTrim_leafSum_keep P hs hk U μ
  | quadratic hf hm h => exact planeTrim_leafSum_quadratic P hs hf hm h U hmom μ hμ
  | slope hf hm h => exact planeTrim_leafSum_slope P hs hf hm h U hmom μ hμ
  | quartic hf hm h => exact planeTrim_leafSum_quartic P hs hf hm h U hmom μ hμ
  | marked hf hm h => exact absurd hm (by decide)

end cases

end TiltedIsing.Impl.Reference.Packet7R1
end
