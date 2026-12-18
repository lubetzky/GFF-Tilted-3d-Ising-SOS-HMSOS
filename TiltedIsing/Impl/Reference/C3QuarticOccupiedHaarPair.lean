-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedHaarReadout
import Mathlib.Tactic

/-! # Finite Haar pinning for a signed two-slot readout -/

public section

open MeasureTheory Set

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A finite-period Haar test can be integrated against any finite
pinned coefficient product. -/
theorem packet7C3OccupiedHaarReadout_integrable
    {r m t : ℕ} {f : Fin (r+1) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) [Fact (0 < s*L)] (j : ℕ) (z : ℂ)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (m+m+t))
    (e : Fin (m+m+t) ≃ JetKernelOneStepInputSlots f)
    (β : ∀ i, Fin (f i) → Bool × Bool) (u : Finset (Fin (2*irDim (2*s) L)))
    (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory m S.toList.length) (root : Fin (r+1))
    (μ : VectorMeasure (∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] :
    μ.Integrable (packet7C3OccupiedHaarReadout P s L j z A e β u S H root) := by
  obtain ⟨_,B,hB⟩ := packet7C3OccupiedSignedRow_continuous_bounded P s L j z A e β u S hS H
  let T := s*L
  let I := {i : Fin (r+1) // i ≠ root}
  let ν := Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus T)))
  exact Integrable.of_bound
    (packet7C3OccupiedHaarReadout_measurable P s L j z A e β u S hS H root).aestronglyMeasurable
    (B * ν.real univ) (ae_of_all _ fun x => norm_integral_le_of_norm_le_const (μ := ν)
      (ae_of_all _ fun _ => hB _))

/-- In the actual finite Fourier gradient, the four signed restored
rows are paired after the common Haar area is removed. The outer
minus sign is the two-point kernel convention. -/
theorem packet7C3OccupiedHaarPair_grad_eq_restored
    {r m : ℕ} {f : Fin (r+1) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L) [Fact (0 < s*L)]
    (j : ℕ) (z : ℂ)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (m+m+2))
    (e : Fin (m+m+2) ≃ JetKernelOneStepInputSlots f)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (hf : ∀ i, Even (f i)) (d : Bool)
    (μ : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation] :
    let T := s*L
    let M := ContinuousLinearMap.mul ℝ ℂ
    let F (n : ℤ × ℤ) := if hn : n ∈ irModes (2*s) L then
      let U := pairSet (irEquiv (2*s) L (⟨n,hn⟩, (1 : ℤˣ)))
      ∫ᵛ x, packet7C3OccupiedSignedRow P s L j z A e β U H.1.val H.2.val x
        ∂[M; referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (μ i))]
      else 0
    let Q (n : ℤ × ℤ) (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :=
      if hn : n ∈ irModes (2*s) L then
        let U := pairSet (irEquiv (2*s) L (⟨n,hn⟩, (1 : ℤˣ)))
        packet7C3OccupiedHaarReadout P s L j z A e β U H.1.val H.2.val root x
      else 0
    (-((L : ℂ)^3 / (4 * Real.pi))) * gradCombo d F =
      (s : ℂ)⁻¹^3 * (∫ᵛ x, (-(T^5 / (4 * Real.pi) : ℝ)) • gradCombo d (fun n => Q n x)
        ∂[M; referenceUV_coefficientProduct μ]) := by
  classical
  intro T M F Q
  let ν := referenceUV_coefficientProduct μ
  let finiteProduct : IsFiniteMeasure ν.variation := referenceUV_coefficientProduct_finite μ
  have hQ (n : ℤ × ℤ) : ν.Integrable (Q n) := by
    by_cases hn : n ∈ irModes (2*s) L
    · have hEq : Q n = _ := funext fun _ => dite_eq_left hn
      rw [hEq]
      exact packet7C3OccupiedHaarReadout_integrable P s L j z A e β _ _ H.1.property
        H.2.val root ν
    · have hEq : Q n = fun _ => 0 := funext fun _ => dite_eq_right hn
      rw [hEq]
      exact integrable_zero _ _ _
  have hF (n : ℤ × ℤ) : F n = (T : ℂ)^2 * ∫ᵛ x, Q n x ∂[M; ν] := by
    by_cases hn : n ∈ irModes (2*s) L
    · have hLeft : F n = _ := dite_eq_left hn
      have hRight : Q n = _ := funext fun _ => dite_eq_left hn
      rw [hLeft,hRight]
      exact packet7C3OccupiedHaarReadout_pair_eq_restored P s L hs hL j z A e β _ _
        H.1.property H.2.val root hf μ (packet7C3SlowTranslationWeight_pairSet _ _ _ · _)
    · have hLeft : F n = 0 := dite_eq_right hn
      have hRight : Q n = fun _ => 0 := funext fun _ => dite_eq_right hn
      rw [hLeft,hRight,VectorMeasure.integral_zero,mul_zero]
  have hGrad : (∫ᵛ x, gradCombo d (fun n => Q n x) ∂[M; ν]) =
      gradCombo d (fun n => ∫ᵛ x, Q n x ∂[M; ν]) := by
    change (∫ᵛ x, (Q (0,0) - Q (gradMode₁ d) + Q (gradMode₂ d) - Q (-1,-1)) x ∂[M; ν]) = _
    have hSub := (hQ (0,0)).sub (hQ (gradMode₁ d))
    have hAdd := hSub.add (hQ (gradMode₂ d))
    rw [VectorMeasure.integral_sub hAdd (hQ (-1,-1)),
      VectorMeasure.integral_add hSub (hQ (gradMode₂ d)),
      VectorMeasure.integral_sub (hQ (0,0)) (hQ (gradMode₁ d))]
    rfl
  rw [VectorMeasure.integral_fun_smul, hGrad, Complex.real_smul]
  simp only [gradCombo, hF, ← mul_sub, ← mul_add, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat, T]
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp

end TiltedIsing.Impl.Reference
