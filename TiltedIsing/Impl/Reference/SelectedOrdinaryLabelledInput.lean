-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledNorm
public import TiltedIsing.Impl.Reference.SelectedOrdinaryInputBound
public import TiltedIsing.Impl.Reference.SelectedOrdinaryCumulantJet
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import all TiltedIsing.Impl.Reference.SelectedUVStart
import Mathlib.Tactic

/-! # Derivative-labelled invariant for the ordinary native shell recursion -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Pair the Haar-restored ordered coefficient using its original colours
and the unit coordinate derivatives attached to its individual occurrences. -/
@[expose] noncomputable def nativeOrdinaryPairedJetWord
    {f : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) : Alg (irDim c L) :=
  ∑ u, (∫ᵛ y, (basis _).coord u (ExteriorAlgebra.ιMulti ℂ f
      (fun l => nativeOrdinaryOccurrenceJet c L T a (β l)
        ((dirs l).map (![(1,0), (0,1)] : Fin 2 → ℝ × ℝ)) (y (.inl l))))
    ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) • basis _ u

/-- The zero-order pairing uses precisely the original native position probes. -/
theorem nativeOrdinaryPairedJetWord_nil
    {f : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : Fin f → Bool × Bool)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    nativeOrdinaryPairedJetWord c L T a β (fun _ => []) U =
      nativeCenteredPairedWord c L T a β U := by
  simp [nativeOrdinaryPairedJetWord, nativeCenteredPairedWord, nativeOrdinaryOccurrenceJet_nil]

/-- One selected native depth, with the marginal contact guarded by the
restart prefix guard. The even positive degree condition makes `3 ≤ f/2 + k`
exactly the irrelevant support condition of the Taylor trim. The measures
carry the displacement factors and only the prescribed unit derivatives
act on the reconstructed word (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] def SelectedOrdinaryLabelledInputBound
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (κ ρ A d ε : ℝ) (j : ℕ) : Prop :=
  ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let t := c/2
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
    let r := ((2 : ℝ)^j)⁻¹
    let q := packet7C3ComplexQuartic D j g
    (∀ k ≤ j, ‖packet7C3ComplexQuartic D k g‖ ≤ ε) ∧
    ‖nativeStepRatio D g j‖ ≤ 1/2 ∧
    ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 ∧
    (∀ᶠ L : ℝ in atTop,
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c
        packet7Gaussian g L N) ≠ 0) ∧
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0)) ∧
    ∃ (I : Type) (f : I → ℕ) (β : ∀ l, Fin (f l) → Bool × Bool)
      (dirs : ∀ l, Fin (f l) → List (Fin 2))
      (U : ℝ → ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
      (V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
      (e : I → ℝ≥0∞),
      (∀ l, 0 < f l ∧ Even (f l) ∧ 3 ≤ f l / 2 + ordinaryJetOrder (dirs l) ∧
        ∀ a, (dirs l a).length ≤ 2) ∧
      (∀ L l, IsFiniteMeasure (U L l).variation) ∧
      (∀ l, IsFiniteMeasure (V l).variation) ∧
      (∀ l, Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l)) atTop (𝓝 0)) ∧
      (∑' l, e l) ≤ ENNReal.ofReal (A * ‖g‖) ∧
      ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < t*L,
        letI : Fact (0 < t*L) := ⟨hT⟩
        letI : Fact (0 < r*(t*L)) := ⟨mul_pos (by dsimp [r]; positivity) hT⟩
        (∀ l, ordinaryJetMass (t*L) κ ρ r r (dirs l) (U L l) ≤ e l) ∧
        ∃ J : Alg (irDim c L),
          nativeReceivingLowModeProjection c L j (q • localQuartic c L + J) =
            nativeReceivingLowModeProjection c L j (nativeCenteredPositionInput D g L j) ∧
          let Y l := nativeOrdinaryPairedJetWord c L (t*L) a (β l) (dirs l) (U L l)
          (∀ u, Summable (fun l => ‖(basis _).coord u (Y l)‖)) ∧
          (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u J))

end TiltedIsing.Impl.Reference.Packet7R1
