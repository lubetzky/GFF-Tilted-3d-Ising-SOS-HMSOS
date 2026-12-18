-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTrimLeaf
public import TiltedIsing.Impl.RG.ReferencePlanarIncomingMass
import TiltedIsing.Impl.Reference.PositionPlaneTrimMass
import TiltedIsing.Impl.RG.SelectedReceivingTestedSum
import TiltedIsing.Impl.RG.RouteBReferenceWeightedOccurrenceRead
import Mathlib.Tactic.FunProp

/-! # Taylor readout of a signed ordinary occurrence fibre -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The signed local polynomial of an ordinary word is the sum of the local
polynomials of its occurrence rows. The plane spatial budget pays the
first moment in the derivative-free quadratic sector. -/
theorem packet9RouteB_ordinaryTaylor_hasSum_of_setwise
    {I : Type*} [Countable I] {f : ℕ} (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    (r κ : ℝ) (hr : 0 < r) (hκ : 0 < κ) (dirs : Fin f → List (Fin 2))
    (row : I → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hSpace : (∑' i, ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(row i).variation) < ⊤)
    (hSet : ∀ E, MeasurableSet E → HasSum (fun i => row i E) (V E))
    (q : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) :
    HasSum (fun i => planeTrimLocal P hs dirs (row i) q) (planeTrimLocal P hs dirs V q) := by
  classical
  have hUniv := hSet univ MeasurableSet.univ
  unfold planeTrimLocal
  split_ifs with h4 hSlope hQuad
  · exact hUniv
  · exact hUniv.mul_left _
  · have hf : 1 < f := by omega
    simp only [planeFirstMoment, dite_eq_left hf]
    apply hUniv.add
    let a : Fin f ⊕ Fin 0 := .inl ⟨0, by omega⟩
    let b : Fin f ⊕ Fin 0 := .inl ⟨1, hf⟩
    let : Nonempty (Fin f ⊕ Fin 0) := ⟨a⟩
    let F (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) := planeLinePairing P hs (q b) (x b - x a)
    let G (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) := referencePlanar_steinerWeight κ (r • x)
    let C := ‖planeLinePairing P hs (q b) (planeUnit 0)‖ +
      ‖planeLinePairing P hs (q b) (planeUnit 1)‖
    let K := ENNReal.ofReal (r⁻¹ * (4 * ((6 : ℕ).factorial : ℝ) / (κ/2)^6 * Real.exp (2*κ)))
    have hF : Measurable F := by
      apply Continuous.measurable
      dsimp [F]
      simp only [planeLinePairing_apply]
      fun_prop
    have hG : Measurable G :=
      (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul r)
    have hMass : (∑' i, (row i).variation univ) ≠ ⊤ := by
      refine ((ENNReal.tsum_le_tsum fun i => ?_).trans_lt hSpace).ne
      rw [← lintegral_one]
      exact lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (r • x)
    have hPoint (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) : ‖F x‖ₑ ≤ (ENNReal.ofReal C * K) * G x := by
      have hPay := nativePositionPlaneDisplacement_weight_le r κ hr hκ a b 1 x
      have hOne := referencePlanar_steinerWeight_one_le κ hκ.le ((r/2) • referenceUV_reanchor a x)
      have hBound : ENNReal.ofReal ‖x b - x a‖ ≤ K * G x := by
        refine (le_mul_of_one_le_right' hOne).trans ?_
        norm_num [K, G, referenceUV_reanchor] at hPay ⊢
        exact hPay
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal (norm_planeLinePairing_le P hs (q b) (x b - x a))).trans ?_
      rw [ENNReal.ofReal_mul (by dsimp [C]; positivity), mul_assoc]
      exact mul_le_mul' le_rfl hBound
    have hMoment : (∑' i, ∫⁻ x, ‖F x‖ₑ ∂(row i).variation) ≠ ⊤ := by
      refine ((ENNReal.tsum_le_tsum (fun i => lintegral_mono hPoint)).trans_lt ?_).ne
      simp only [lintegral_const_mul _ hG, ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hSpace
    exact packet9RouteB_weightedOccurrenceFibre_hasSum_integral_of_setwise row V hMass hSet F hF hMoment
  · exact hasSum_zero

/-- On one ordinary word fibre, the Fourier read after Taylor subtraction
is the signed sum of the same Fourier remainder on the individual rows. -/
theorem packet9RouteB_ordinaryRemainder_hasSum_of_setwise
    {I : Type*} [Countable I] {f : ℕ} (hf : 0 < f) (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    (r κ : ℝ) (hr : 0 < r) (hκ : 0 < κ) (dirs : Fin f → List (Fin 2))
    (row : I → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hSpace : (∑' i, ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(row i).variation) < ⊤)
    (hSet : ∀ E, MeasurableSet E → HasSum (fun i => row i E) (V E))
    (q : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) :
    let leaf (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs U dirs q
    HasSum (fun i => leaf (row i) - planeTrimLocal P hs dirs (row i) q)
      (leaf V - planeTrimLocal P hs dirs V q) := by
  intro leaf
  let : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0,hf⟩⟩
  have hMass : (∑' i, (row i).variation univ) ≠ ⊤ := by
    refine ((ENNReal.tsum_le_tsum fun i => ?_).trans_lt hSpace).ne
    rw [← lintegral_one]
    exact lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (r • x)
  have hLeaf : HasSum (fun i => leaf (row i)) (leaf V) := by
    let φ := planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs q
    have hφ : Measurable φ :=
      measurable_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs q
    have hBound (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) : ‖φ x‖ ≤ 1 :=
      (norm_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs q x).le
    exact (receivingWord_hasSum_integral_of_setwise row V hMass hSet φ hφ hBound).mul_left _
  exact hLeaf.sub (packet9RouteB_ordinaryTaylor_hasSum_of_setwise P hs r κ hr hκ dirs
    row V hSpace hSet q)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
