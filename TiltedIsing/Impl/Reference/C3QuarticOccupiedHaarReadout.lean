-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedCoherentLift
public import TiltedIsing.Impl.Reference.GMT17PureLocalGradLimit

/-! # Haar tests of the restored occupied coefficients -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters

/-- Integrate the signed row over the relative vertex translations,
leaving the incoming positions available for pairing with the pinned
coefficient measures. -/
@[expose] noncomputable def packet7C3OccupiedHaarReadout
    {r m t : ℕ} {f : Fin (r+1) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) [Fact (0 < s*L)] (j : ℕ) (z : ℂ)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (m+m+t))
    (e : Fin (m+m+t) ≃ JetKernelOneStepInputSlots f)
    (β : ∀ i, Fin (f i) → Bool × Bool) (u : Finset (Fin (2*irDim (2*s) L)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory m S.toList.length)
    (root : Fin (r+1)) (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) : ℂ :=
  let T := s*L
  let I := {i : Fin (r+1) // i ≠ root}
  let lift (y : I → ReferenceUVSquareTorus T) (i : Fin (r+1)) :=
    referenceUV_squareCellLift T (if hi : i ≠ root then y ⟨i, hi⟩ else 0)
  ∫ y, packet7C3OccupiedSignedRow P s L j z A e β u S H (fun i k => x i k + lift y i)
    ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus T)))

/-- The relative Haar integral is measurable in the incoming positions
before pairing with a coefficient product. -/
theorem packet7C3OccupiedHaarReadout_measurable
    {r m t : ℕ} {f : Fin (r+1) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) [Fact (0 < s*L)] (j : ℕ) (z : ℂ)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (m+m+t))
    (e : Fin (m+m+t) ≃ JetKernelOneStepInputSlots f)
    (β : ∀ i, Fin (f i) → Bool × Bool) (u : Finset (Fin (2*irDim (2*s) L)))
    (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory m S.toList.length) (root : Fin (r+1)) :
    Measurable (packet7C3OccupiedHaarReadout P s L j z A e β u S H root) := by
  let T := s*L
  let I := {i : Fin (r+1) // i ≠ root}
  let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let Y := I → ReferenceUVSquareTorus T
  let ν := Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus T)))
  let lift (y : Y) (i : Fin (r+1)) :=
    referenceUV_squareCellLift T (if hi : i ≠ root then y ⟨i, hi⟩ else 0)
  let F := packet7C3OccupiedSignedRow P s L j z A e β u S H
  have hF := (packet7C3OccupiedSignedRow_continuous_bounded P s L j z A e β u S hS H).1
  have hLift (i : Fin (r+1)) : Measurable (fun y => lift y i) := by
    apply (referenceUV_squareCellLift_measurable T).comp
    by_cases hi : i ≠ root
    · simpa only [dif_pos hi] using (measurable_pi_apply (⟨i, hi⟩ : I))
    · simp only [dif_neg hi]
      exact measurable_const
  have h : Measurable (fun p : X × Y => F (fun i k => p.1 i k + lift p.2 i)) := by
    apply hF.measurable.comp
    refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
    have hx : Measurable (fun p : X × Y => p.1 i k) :=
      (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)
    have hy : Measurable (fun p : X × Y => lift p.2 i) := (hLift i).comp measurable_snd
    exact hx.add hy
  exact (h.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

/-- At a neutral support the signed row of the restored product is
exactly the common Haar area times its pairing with the pinned product. -/
theorem packet7C3OccupiedHaarReadout_pair_eq_restored
    {r m t : ℕ} {f : Fin (r+1) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L) [Fact (0 < s*L)]
    (j : ℕ) (z : ℂ) (A : GaussianOccurrenceFamily (Fin (r+1)) (m+m+t))
    (e : Fin (m+m+t) ≃ JetKernelOneStepInputSlots f)
    (β : ∀ i, Fin (f i) → Bool × Bool) (u : Finset (Fin (2*irDim (2*s) L)))
    (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory m S.toList.length) (root : Fin (r+1))
    (hf : ∀ i, Even (f i)) (μ : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation]
    (hNeutral : ∀ y, (∏ k ∈ u, packet7C3SlowTranslationWeight (2*s) L (s*L) y k) = 1) :
    let T := s*L
    let M := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ x, packet7C3OccupiedSignedRow P s L j z A e β u S H x
      ∂[M; referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (μ i))]) =
    (T : ℂ)^2 * ∫ᵛ x, packet7C3OccupiedHaarReadout P s L j z A e β u S H root x
      ∂[M; referenceUV_coefficientProduct μ] :=
  packet7C3OccupiedSignedRow_integral_eq_pinned_of_neutral P s L hs hL j z A e β u S hS H root
    hf μ hNeutral

end TiltedIsing.Impl.Reference
