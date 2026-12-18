-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedFourierTransport
public import TiltedIsing.Impl.Reference.C3SeedPreparedKinetic
import Mathlib.Tactic

/-! # The ordered Fourier symbol in the native restart conventions -/

public section

namespace TiltedIsing.Impl.Reference

open MeasureTheory GMT20Parameters TiltedIsing.Impl.RG
open scoped ENNReal

/-- A native slow generator with chirality `w` and interleaved index colour
`p` has the opposite Boolean colour in the ordered symbol. The physical
flavour undoes the chart orientation before the label is formed. -/
@[expose] noncomputable def packet7C3SeedJetLabel (G : AdaptedInfraredCutoffData)
    (w : ℤˣ) (p : Bool) : Fin 4 :=
  let v := referenceLatticeOrientedFlavor G (if w = 1 then 0 else 1)
  if p then jetBlackLabel v else jetWhiteLabel v

/-- The chart orientation and colour conversion recover exactly the
label of every native generator used by the pinned Fourier leaf. -/
theorem packet7C3SeedJetLabel_oriented (G : AdaptedInfraredCutoffData) {f : ℕ}
    (w : Fin f → ℤˣ) (p : Fin f → Bool) :
    packet7C3SeedLabelEquiv G f (referenceTorus_jetToLabel ∘
      (fun i => packet7C3SeedJetLabel G (w i) (p i))) =
      fun i => (decide (w i = 1), !(p i)) := by
  classical
  funext i
  unfold packet7C3SeedLabelEquiv packet7C3SeedJetLabel referenceLatticeOrientedFlavor
  by_cases h : 0 < (referenceLatticeAdaptedMatrix G).det
  · simp only [h, ite_true, Equiv.refl_apply, Function.comp_apply]
    by_cases hw : w i = 1 <;> cases p i <;>
      simp [hw, referenceTorus_jetToLabel, jetBlackLabel, jetWhiteLabel]
  · simp only [h, ite_false, Equiv.piCongrRight_apply, Equiv.prodCongr_apply]
    by_cases hw : w i = 1 <;> cases hp : p i <;>
      simp [hw, hp, referenceLatticeFlavorSwap, referenceTorus_jetToLabel,
        jetBlackLabel, jetWhiteLabel, Equiv.swap_apply_def]

/-- The physical Fourier symbol of a degree-rescaled finite-period leaf
is its signed pinned Fourier sum. The degree factor changes position and
field units. The area and the exterior colour sign are left for the
finite exterior coordinate. -/
theorem packet7C3ContinuumEndpointSymbol_eq_nativeOrderedFourier
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L)
    (U : ∀ f : ℕ, (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (n : ℕ) (hn : Even (n+2)) (m : Fin (n+2) → ℤ × ℤ)
    (w : Fin (n+2) → ℤˣ) (p : Fin (n+2) → Bool)
    (hU : ∀ β, IsFiniteMeasure (U (n+2) β).variation) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let α k := packet7C3SeedJetLabel G (w k) (p k)
    let β k := (decide (w k = 1), !(p k))
    let ν f a := packet7C3SeedPhysicalFactor G f • U f a
    o4ContinuumEndpointSymbol (packet7C3OrdinaryPhysicalCoefficients G ν) (n+1) α
      (fun k => P.modeMomentum L (m k)) =
      (packet7C3SeedPhysicalFactor G (n+2) : ℂ) *
        ∑ π : Equiv.Perm (Fin (n+2)), (π.sign : ℂ) *
          ∫ᵛ x, packet7C3RetainedFourierPhase (s*L) (m ∘ π) (fun k => !(p (π k))) x
            ∂[ContinuousLinearMap.mul ℝ ℂ; U (n+2) (β ∘ π)] := by
  intro s P α β ν
  have hfin (a : Fin (n+2) → Bool × Bool) : IsFiniteMeasure (ν (n+2) a).variation := by
    let finitePinned : IsFiniteMeasure (U (n+2) a).variation := hU a
    dsimp only [ν]
    rw [VectorMeasure.variation_smul]
    infer_instance
  rw [packet7C3ContinuumEndpointSymbol_eq_retainedFourier G L hL ν n hn α m hfin]
  change (∑ π : Equiv.Perm (Fin (n+2)), (π.sign : ℂ) *
    ∫ᵛ x, packet7C3RetainedFourierPhase (s*L) (m ∘ π)
      (fun k => (packet7C3SeedLabelEquiv G (n+2) (referenceTorus_jetToLabel ∘ α) (π k)).2) x
      ∂[ContinuousLinearMap.mul ℝ ℂ;
        ν (n+2) (packet7C3SeedLabelEquiv G (n+2) (referenceTorus_jetToLabel ∘ α) ∘ π)]) = _
  rw [show packet7C3SeedLabelEquiv G (n+2) (referenceTorus_jetToLabel ∘ α) = β from
    packet7C3SeedJetLabel_oriented G w p, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  simp only [ν, β, VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul]
  ring

/-- The ordered Fourier dictionary at the degree of an exterior support. -/
theorem packet7C3ContinuumEndpointSymbol_eq_nativeOrderedFourier_of_degree
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L)
    (U : ∀ f : ℕ, (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (f : ℕ) (hf : 2 ≤ f) (heven : Even f) (m : Fin f → ℤ × ℤ)
    (w : Fin f → ℤˣ) (p : Fin f → Bool)
    (hU : ∀ β, IsFiniteMeasure (U f β).variation) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let α k := packet7C3SeedJetLabel G (w k) (p k)
    let β k := (decide (w k = 1), !(p k))
    let ν d a := packet7C3SeedPhysicalFactor G d • U d a
    o4ContinuumEndpointSymbol (packet7C3OrdinaryPhysicalCoefficients G ν) (f-1)
      (α ∘ Fin.cast (by omega)) (fun k => P.modeMomentum L (m (Fin.cast (by omega) k))) =
      (packet7C3SeedPhysicalFactor G f : ℂ) *
        ∑ π : Equiv.Perm (Fin f), (π.sign : ℂ) *
          ∫ᵛ x, packet7C3RetainedFourierPhase (s*L) (m ∘ π) (fun k => !(p (π k))) x
            ∂[ContinuousLinearMap.mul ℝ ℂ; U f (β ∘ π)] := by
  cases f with
  | zero => omega
  | succ f =>
    cases f with
    | zero => omega
    | succ n =>
      exact packet7C3ContinuumEndpointSymbol_eq_nativeOrderedFourier G L hL U n heven m w p hU

end TiltedIsing.Impl.Reference
