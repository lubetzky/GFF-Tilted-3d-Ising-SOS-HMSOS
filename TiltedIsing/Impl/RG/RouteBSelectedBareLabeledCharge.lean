-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedBareRestoredCharge
public import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledFourierUniqueness
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopContractionFourier
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock

/-! # Charge reversal of labeled C.3 seed Fourier pairings -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann

/-- The symmetrized C.3 seed has one minus sign per source on each labeled
Fourier pairing under simultaneous field-charge and mode reversal.
The periodic source modes are held fixed. -/
theorem routeB_bareFullCoefficient_reverseLabeledFourierCharge
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation)
    (h : ℤ) (M N : ℕ) (hh : h ≤ (M+1 : ℕ)) (hN : M+1 ≤ N)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (l : Fin q → ℤ × ℤ)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (α : Fin u.card → Bool × Bool)
    (k : Fin u.card → ReferenceDensityRetainedMode L hL N) :
    let pair (β : Fin u.card → Bool × Bool) (p : Fin u.card → ReferenceDensityRetainedMode L hL N) :=
      ∫ᵛ y, (∏ a, referenceUV_sourceFourierTest L (l a) (y (.inr a))) *
        ∏ i, Complex.exp (referenceDensityTorusRawFourierPhase L (p i).val
          (if (β i).2 then y (.inl i) else -y (.inl i)))
          ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient
            (r := r) L hL v top h M χ β j]
    pair α k = (-1 : ℂ)^q *
      pair (fun a => ((α a).1, !(α a).2)) (fun a => referenceDensityRetainedReversal L hL N (k a)) := by
  classical
  intro pair
  let φ (a : Fin q) := referenceUV_sourceFourierTest L (l a)
  have hφ (a : Fin q) : Continuous (φ a) := referenceUV_sourceFourierTest_continuous L _
  have hbφ (a : Fin q) y : ‖φ a y‖ ≤ 1 := (referenceUV_sourceFourierTest_norm L _ y).le
  let E (i : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl i)
  let wedge β p := ∑ γ : Fin u.card → Bool × Bool,
    ∫ᵛ y, referenceUV_exteriorCoefficientTest u γ
      (fun a x => referenceUV_fourierTestMap L hL N β p E
        (referenceUV_positionFieldVector L hL N a.1 a.2 x)) φ y
        ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullOrderedCoefficient
          (r := r) L hL v top h M χ γ j]
  have hPair (β) (p) : wedge β p = (u.card.factorial : ℂ) * pair β p := by
    let P := referenceUV_fourierTestMap L hL N β p E
    let Q (γ : Bool × Bool) x := P (referenceUV_positionFieldVector L hL N γ.1 γ.2 x)
    have hQ (γ : Bool × Bool) : Continuous (Q γ) :=
      P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL N γ.1 γ.2)
    have hQb (γ : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q γ x‖ ≤ K := by
      let A := P.toContinuousLinearMap
      obtain ⟨K, hK⟩ := referenceUV_positionFieldVector_norm_le L hL N γ.1 γ.2
      exact ⟨‖A‖ * K, fun x => (A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg A))⟩
    have hT (γ : Fin u.card → Bool × Bool) :=
      referenceUV_exteriorCoefficientTest_measurable_bounded u γ Q hQ hQb φ
        (fun a => (hφ a).measurable) hbφ
    have hOrdered := nativeUVC3TopFormalLog_coord_eq_restoredOrderedPairings (r := r)
      L hL top h M N hh hN v hv χ φ hφ u j P (fun γ => (hT γ).1) (fun γ => (hT γ).2)
    have hSymm := nativeUVC3TopFormalLog_coord_eq_restoredPairings (r := r)
      L hL top h M N hh hN v hv χ φ hφ u j P (fun γ => (hT γ).1) (fun γ => (hT γ).2)
    exact hOrdered.symm.trans (hSymm.trans
      (referenceUV_alternatingFamily_pair_fourier L hL N φ (fun a => (hφ a).measurable) hbφ u
        (fun γ => nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ γ j)
        (fun γ => topFullCoefficient_finiteVariation L hL v hv top h M χ γ j)
        (fun γ σ => topFullCoefficient_map_fermionPerm L hL v top h M χ γ j σ) β p))
  have hSigned : wedge α k = (-1 : ℂ)^q *
      wedge (fun a => ((α a).1, !(α a).2)) (fun a => referenceDensityRetainedReversal L hL N (k a)) :=
    routeB_bareRestoredPairings_reverseFourierCharge (r := r)
      L hL top h M N hh hN v hv χ φ hφ hbφ u j α k E
  rw [hPair, hPair, ← mul_left_comm] at hSigned
  exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero u.card) hSigned

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
