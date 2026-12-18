-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedChoiceReadout
public import TiltedIsing.Impl.Reference.C3QuarticOccupiedReadout
public import TiltedIsing.Impl.Reference.C3QuarticOccupiedArityFactor
import Mathlib.Tactic

/-! # The occupied ordinary branching bound at one slow Fourier coordinate -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- The slow-coordinate readout of the actual branching cumulant has
one root area, one inverse area per external field, and the degree
reserve from the input coefficient measures. -/
theorem packet7C3OccupiedCumulant_coord_enorm_le_of_arity
    {r : ℕ} {f : Fin (r+1) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L) [Fact (0 < s*L)]
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (β : ∀ i, Fin (f i) → Bool × Bool) (hf : ∀ i, Even (f i))
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (u : Finset (Fin (2*irDim (2*s) L)))
    (Γ η A : ℝ) (hΓ : 1 ≤ Γ) (hη : 0 ≤ η) (hA : 1 + 4 * Real.sqrt Γ ≤ A)
    (hGram : P.sqrtDisc * (2 * (192*2/(Real.pi^2*P.sqrtDisc)/2^j)) ≤ Γ)
    (hEdge : ∀ w, ENNReal.ofReal P.sqrtDisc *
      (∫⁻ y, packet7C3WardVacuumEdgeMass P 2 (s*L) j z w y ∂volume) ≤ ENNReal.ofReal η) :
    let c := 2*s
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let D := packet7C3WardShellVacuumCovariance P c L j z
    let V (i : Fin (r+1)) := packet7C3WardOccupiedPolynomial c L T a (β i) (K i)
    let B := ENNReal.ofReal ((u.card.factorial : ℝ) * (‖a⁻¹‖ * (T^2)⁻¹)^u.card) *
      (volume : Measure (ReferenceUVSquareTorus T)) Set.univ * ∏ i, (K i).variation Set.univ
    ‖packet7C3OccupiedCumulantReadout D ((monomialBasis _).coord u) V‖ₑ ≤
      B * ENNReal.ofReal (packet7C3OccupiedArityFactor r Γ η * A^(∑ i, f i)) := by
  classical
  intro c T a D V B
  let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let μ i := referenceUV_restoreCoefficient T (K i)
  let U := referenceUV_coefficientProduct μ
  letI restoredFinite (i : Fin (r+1)) : IsFiniteMeasure (μ i).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (K i))
  letI productFinite : IsFiniteMeasure U.variation := referenceUV_coefficientProduct_finite μ
  let σ := jetKernelOneStepInputEnum f
  let probe (x : X) k := packet7C3RetainedPositionProbe c L T a
    (β (σ.symm k).1 (σ.symm k).2) (x (σ.symm k).1 (.inl (σ.symm k).2))
  let C (x : X) := Matrix.of fun b w => ∑ l, probe x b (phiIdx l false) * D l * probe x w (phiIdx l true)
  let role S := firstTreeChoiceRole (fun k => (β (σ.symm k).1 (σ.symm k).2).2) S
  let row (S : Finset (Fin (Fintype.card (JetKernelOneStepInputSlots f)))) (x : X) :=
    if h : firstTreeRoleCount (role S) .fastWhite = firstTreeRoleCount (role S) .fastBlack then
      if firstTreeRoleCount (role S) .external = u.card then
        let m := firstTreeRoleCount (role S) .fastBlack
        let t := firstTreeRoleCount (role S) .external
        let e := firstTreeBalancedRoleEnum (role S) h
        gaussianMarkedTreeCoefficient (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e)
          (fun b : Fin m => e (Fin.castAdd t (Fin.castAdd m b)))
          (fun w : Fin m => e (Fin.castAdd t (Fin.natAdd m w)))
          (fun i : Fin t => phiGen (shiftGen (probe x (e (Fin.natAdd (m+m) i))))) (C x) u
      else 0
    else 0
  let val S := ∫ᵛ x, row S x ∂[ContinuousLinearMap.mul ℝ ℂ; U]
  have hRow S := packet7C3OccupiedChoiceReadout_integrable_and_enorm_le
    P s L hs hL j z hz β K u S Γ η hGram hEdge
  have hIntegrable S : U.Integrable (row S) := by
    unfold row
    split_ifs with h ht
    · exact (hRow S h ht).1
    all_goals exact integrable_zero _ _ _
  have hMass := packet7C3OccupiedChoiceMass_sum_le β u.card Γ (ENNReal.ofReal η) B
    (fun S => ‖val S‖ₑ)
  have hBudget : (∑ S, ‖val S‖ₑ) ≤ B * referenceUV_torusRetainedSubsetBudget f u.card Γ
      (ENNReal.ofReal η) := by
    apply hMass
    intro S
    change ‖val S‖ₑ ≤
      if h : firstTreeRoleCount (role S) .fastWhite = firstTreeRoleCount (role S) .fastBlack then
        if firstTreeRoleCount (role S) .external = u.card then
          let F := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f)
            (firstTreeBalancedRoleEnum (role S) h)
          B * ((∑ T ∈ wickSpanningTrees (V := Fin (r+1)),
            ((compatibleContractionHistories T.toList F.blackVertex F.whiteVertex).card : ℝ≥0∞)) *
            ENNReal.ofReal η^r * ENNReal.ofReal (Γ^(firstTreeRoleCount (role S) .fastBlack - r)))
        else 0
      else 0
    by_cases h : firstTreeRoleCount (role S) .fastWhite = firstTreeRoleCount (role S) .fastBlack
    · by_cases ht : firstTreeRoleCount (role S) .external = u.card
      · simpa only [val, row, dite_eq_left h, ite_eq_left ht] using (hRow S h ht).2
      · simp only [val, row, dite_eq_left h, ite_eq_right ht, VectorMeasure.integral_zero, enorm_zero, le_refl]
    · simp only [val, row, dite_eq_right h, VectorMeasure.integral_zero, enorm_zero, le_refl]
  rw [packet7C3OccupiedCumulant_readout_eq_integral]
  have hRead (x : X) :
      packet7C3OccupiedCumulantReadout D ((monomialBasis _).coord u)
        (fun i => ExteriorAlgebra.ιMulti ℂ (f i)
          (fun k => packet7C3RetainedPositionProbe c L T a (β i k) (x i (.inl k)))) =
        ∑ S, row S x := by
    rw [packet7C3OccupiedCumulantReadout_apply]
    exact packet7C3OccupiedCumulant_coord_eq_markedTrees c L T a D β hf x u
  simp_rw [hRead]
  rw [VectorMeasure.integral_finsetSum _ (fun S _ => hIntegrable S)]
  exact (enorm_sum_le _ _).trans
    (packet7C3OccupiedChoiceMass_degree_le_of_arity f Γ η A hΓ hη hA B _ hBudget)

/-- The positive branching specialization of the all-arity bound. -/
theorem packet7C3OccupiedCumulant_coord_enorm_le_of_branching
    {n : ℕ} {f : Fin (n+2) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L) [Fact (0 < s*L)]
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (β : ∀ i, Fin (f i) → Bool × Bool) (hf : ∀ i, Even (f i))
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (u : Finset (Fin (2*irDim (2*s) L)))
    (Γ η A : ℝ) (hΓ : 1 ≤ Γ) (hη : 0 ≤ η) (hA : 1 + 4 * Real.sqrt Γ ≤ A)
    (hGram : P.sqrtDisc * (2 * (192*2/(Real.pi^2*P.sqrtDisc)/2^j)) ≤ Γ)
    (hEdge : ∀ w, ENNReal.ofReal P.sqrtDisc *
      (∫⁻ y, packet7C3WardVacuumEdgeMass P 2 (s*L) j z w y ∂volume) ≤ ENNReal.ofReal η) :
    let c := 2*s
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let D := packet7C3WardShellVacuumCovariance P c L j z
    let V (i : Fin (n+2)) := packet7C3WardOccupiedPolynomial c L T a (β i) (K i)
    let B := ENNReal.ofReal ((u.card.factorial : ℝ) * (‖a⁻¹‖ * (T^2)⁻¹)^u.card) *
      (volume : Measure (ReferenceUVSquareTorus T)) Set.univ * ∏ i, (K i).variation Set.univ
    ‖packet7C3OccupiedCumulantReadout D ((monomialBasis _).coord u) V‖ₑ ≤
      B * ENNReal.ofReal ((n.factorial : ℝ) / 2^(n+2) * (η/Γ)^(n+1) * A^(∑ i, f i)) := by
  simpa only [packet7C3OccupiedArityFactor] using
    packet7C3OccupiedCumulant_coord_enorm_le_of_arity P s L hs hL j z hz β hf K u Γ η A
      hΓ hη hA hGram hEdge

end TiltedIsing.Impl.Reference
