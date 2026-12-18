-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryVacuumSummability
public import TiltedIsing.Impl.RG.SelectedFiniteWindowVacuumWordPriceAtRatio
import TiltedIsing.Impl.Reference.LabelledPairedOrders

/-! # Vacuum log summability on the prepared auxiliary run -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann
open MeasureTheory
open scoped ENNReal

/-- Small weighted mass of labelled words representing the prepared
input gives absolute scalar-log summability on the torus at any depth
and at the prescribed incoming ratio. -/
theorem selectedFiniteWindowVacuumLog_summable_of_labelledInput_atRatio_withGammaBound
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ θ : ℝ, 1 ≤ Γ ∧ Γ ≤ max 1 (384 / Real.pi^2) ∧ 0 < θ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ)
        {B : ℝ} (hB : 0 < B),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let T := c/2*B
        let r := ((2 : ℝ)^j)⁻¹
        let Q := packet7C3Parameters D
        let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
        let mask := nativeReceivingLowModeProjection c B j
        ∀ (X : Alg (irDim c B)), ‖z‖ ≤ 1/2 → 1 ≤ r*B →
        ∀ [Fact (0 < T)] [Fact (0 < r*T)] (κ ρ : ℝ), 0 ≤ κ → 16 * Real.sqrt Γ ≤ ρ →
        ∀ {I : Type} (f : I → ℕ), (∀ l, 0 < f l) → (∀ l, Even (f l)) →
        ∀ (β : ∀ l, Fin (f l) → Bool × Bool)
          (dirs : ∀ l, Fin (f l) → List (Fin 2)), (∀ l i, (dirs l i).length ≤ 2) →
        ∀ (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ l, IsFiniteMeasure (U l).variation],
          let mass := ∑' l, ordinaryJetMass T κ ρ r r (dirs l) (U l)
          let Y l := nativeOrdinaryPairedJetWord c B T a (β l) (dirs l) (U l)
          mass < ⊤ → ENNReal.ofReal θ * mass ≤ (2 : ℝ≥0∞)⁻¹ →
          (∀ u, Summable (fun l => ‖(basis _).coord u (mask (Y l))‖)) →
          (∀ u, HasSum (fun l => (basis _).coord u (mask (Y l))) ((basis _).coord u (mask X))) →
          Summable (fun n => ‖scalarPart (stepLogCoefficient (Q.shellCovariance c B j z)
            (substitute X) n)‖) := by
  obtain ⟨Γ, C, hΓ, hΓbound, hC, H⟩ := selectedFiniteWindowVacuumLabelled_arity_sum_scaled_le_atRatio_withGammaBound P
  let θ := C/Γ
  refine ⟨Γ, θ, hΓ, hΓbound, div_pos hC (zero_lt_one.trans_le hΓ), ?_⟩
  intro i z j B hB D c T r Q a mask X hz hSide _ _ κ ρ hκ hρ
    I f hf heev β dirs hd U _ mass Y hFin hsmall hCoords hRead
  have hr : 0 < r := by dsimp only [r]; positivity
  have hρ₀ : 0 ≤ ρ := (by positivity : 0 ≤ 16 * Real.sqrt Γ).trans hρ
  let m := ∑' l, ENNReal.ofReal (ρ^(f l)) * (ENNReal.ofReal
    (r^(f l/2) * r^(ordinaryJetOrder (dirs l)) / r^2) * (U l).variation Set.univ)
  have hm : m ≤ mass := by
    refine ENNReal.tsum_le_tsum fun l => ?_
    have hHalf : (Real.sqrt r)^(f l) = r^(f l/2) := by
      obtain ⟨n, hn⟩ := heev l
      rw [hn, ← two_mul, pow_mul, Real.sq_sqrt hr.le]
      congr 1
      omega
    have hvar : (U l).variation Set.univ ≤
        ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i) ∂(U l).variation := by
      let : Nonempty (Fin (f l) ⊕ Fin 0) := ⟨.inl ⟨0, hf l⟩⟩
      rw [← lintegral_one]
      exact lintegral_mono fun _ => referenceUV_torusSteinerWeight_one_le _ _ hκ _
    rw [ordinaryJetMass, hHalf, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (by apply ENNReal.ofReal_le_ofReal; simp only [mul_div_assoc, mul_assoc, le_rfl]) hvar
  have hOrders := (H i z j hB hz hSide f β heev dirs hd U ρ hρ
    ((mul_le_mul' le_rfl hm).trans hsmall)).1
  let area := (volume : Measure (ReferenceUVSquareTorus T)) Set.univ * ENNReal.ofReal (r^2)
  have hArea : area < ⊤ := ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top
  let E (n : ℕ) := (area*m) * (2 : ℝ≥0∞)⁻¹ ^ n
  have hE : ∑' n, E n < ⊤ := by
    simp only [E, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hArea (hm.trans_lt hFin)) (by norm_num)
  apply finiteWindowVacuumLog_summable_of_maskedRows_and_orderEnvelope_atRatio
    D B j z X Y hCoords hRead E hE
  intro n
  let C := Q.shellCovariance c B j z
  change (∑' p : Fin (n+1) → I, ‖((n+1).factorial : ℂ)⁻¹ *
    scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun k => splitAlg (substitute (Y (p k))))))‖ₑ) ≤ E n
  have hTuple (p : Fin (n+1) → I) :=
    nativeOrdinaryPairedJetWords_cumulant_eq_integral c B T a (fun k => β (p k))
      (fun k => dirs (p k)) (fun k => U (p k)) (Matrix.diagonal C) scalarPart
  simp only [Y, enorm_mul, hTuple, ENNReal.tsum_mul_left, ← ofReal_norm ((↑(n+1).factorial : ℂ)⁻¹),
    norm_inv, Complex.norm_natCast]
  exact hOrders n

/-- The original existential estimate follows by dropping the explicit upper bound. -/
theorem selectedFiniteWindowVacuumLog_summable_of_labelledInput_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ θ : ℝ, 1 ≤ Γ ∧ 0 < θ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ)
        {B : ℝ} (hB : 0 < B),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let T := c/2*B
        let r := ((2 : ℝ)^j)⁻¹
        let Q := packet7C3Parameters D
        let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
        let mask := nativeReceivingLowModeProjection c B j
        ∀ (X : Alg (irDim c B)), ‖z‖ ≤ 1/2 → 1 ≤ r*B →
        ∀ [Fact (0 < T)] [Fact (0 < r*T)] (κ ρ : ℝ), 0 ≤ κ → 16 * Real.sqrt Γ ≤ ρ →
        ∀ {I : Type} (f : I → ℕ), (∀ l, 0 < f l) → (∀ l, Even (f l)) →
        ∀ (β : ∀ l, Fin (f l) → Bool × Bool)
          (dirs : ∀ l, Fin (f l) → List (Fin 2)), (∀ l i, (dirs l i).length ≤ 2) →
        ∀ (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ l, IsFiniteMeasure (U l).variation],
          let mass := ∑' l, ordinaryJetMass T κ ρ r r (dirs l) (U l)
          let Y l := nativeOrdinaryPairedJetWord c B T a (β l) (dirs l) (U l)
          mass < ⊤ → ENNReal.ofReal θ * mass ≤ (2 : ℝ≥0∞)⁻¹ →
          (∀ u, Summable (fun l => ‖(basis _).coord u (mask (Y l))‖)) →
          (∀ u, HasSum (fun l => (basis _).coord u (mask (Y l))) ((basis _).coord u (mask X))) →
          Summable (fun n => ‖scalarPart (stepLogCoefficient (Q.shellCovariance c B j z)
            (substitute X) n)‖) := by
  obtain ⟨Γ, θ, hΓ, _, hθ, h⟩ := selectedFiniteWindowVacuumLog_summable_of_labelledInput_atRatio_withGammaBound P
  exact ⟨Γ, θ, hΓ, hθ, h⟩

/-- Small weighted mass of labelled words representing the prepared
ordinary input gives absolute scalar-log summability at any depth on
the auxiliary period, with the incoming ratio of the physical window. -/
theorem selectedFiniteWindowAuxiliaryVacuumLog_summable_of_labelledInput
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ θ : ℝ, 1 ≤ Γ ∧ 0 < θ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        {L : ℝ} (hL : 0 < L) (N : ℕ) {B : ℝ} (hB : 0 < B),
        let D := packet7C3SelectedChart P i
        let w : Window := ⟨D,L,hL,N⟩
        let c := packet7InitialRadius D
        let T := c/2*B
        let r := ((2 : ℝ)^j)⁻¹
        let Q := packet7C3Parameters D
        let z := zAt w g j
        let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
        let X := gmt20NativeShellInput Q c B z (ordinary w g j B)
        let mask := nativeReceivingLowModeProjection c B j
        ‖z‖ ≤ 1/2 → 1 ≤ r*B →
        ∀ [Fact (0 < T)] [Fact (0 < r*T)] (κ ρ : ℝ), 0 ≤ κ → 16 * Real.sqrt Γ ≤ ρ →
        ∀ {I : Type} (f : I → ℕ), (∀ l, 0 < f l) → (∀ l, Even (f l)) →
        ∀ (β : ∀ l, Fin (f l) → Bool × Bool)
          (dirs : ∀ l, Fin (f l) → List (Fin 2)), (∀ l i, (dirs l i).length ≤ 2) →
        ∀ (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ l, IsFiniteMeasure (U l).variation],
          let mass := ∑' l, ordinaryJetMass T κ ρ r r (dirs l) (U l)
          let Y l := nativeOrdinaryPairedJetWord c B T a (β l) (dirs l) (U l)
          mass < ⊤ → ENNReal.ofReal θ * mass ≤ (2 : ℝ≥0∞)⁻¹ →
          (∀ u, Summable (fun l => ‖(basis _).coord u (mask (Y l))‖)) →
          (∀ u, HasSum (fun l => (basis _).coord u (mask (Y l))) ((basis _).coord u (mask X))) →
          Summable (fun n => ‖scalarPart (stepLogCoefficient (Q.shellCovariance c B j z)
            (substitute X) n)‖) := by
  obtain ⟨Γ, θ, hΓ, hθ, H⟩ := selectedFiniteWindowVacuumLog_summable_of_labelledInput_atRatio P
  refine ⟨Γ, θ, hΓ, hθ, ?_⟩
  intro i g j L hL N B hB D w c T r Q z a X mask
  exact H i z j hB X

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
