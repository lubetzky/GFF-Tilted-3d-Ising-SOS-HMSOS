-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopOrderedPairing
public import TiltedIsing.Impl.RG.RouteBSelectedBareFourierCharge
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedLog

/-! # Charge reversal of the restored UV seed pairings -/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann

/-- Charge and mode reversal on the surviving field probes commutes with
the full-cell restored C.3 pairing sum up to one minus sign per source.
The continuous source tests remain in their original order. -/
theorem routeB_bareRestoredPairings_reverseFourierCharge
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (top : NativeUVC3TopDilation)
    (h : ℤ) (M N : ℕ) (hh : h ≤ (M+1 : ℕ)) (hN : M+1 ≤ N)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hφb : ∀ i x, ‖φ i x‖ ≤ 1) (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (α : Fin u.card → Bool × Bool)
    (k : Fin u.card → ReferenceDensityRetainedMode L hL N) (E : Fin u.card → GeneratorSpace d) :
    let pair (β : Fin u.card → Bool × Bool) (p : Fin u.card → ReferenceDensityRetainedMode L hL N) :=
      ∑ γ : Fin u.card → Bool × Bool,
        ∫ᵛ y, referenceUV_exteriorCoefficientTest u γ
          (fun a x => referenceUV_fourierTestMap L hL N β p E
            (referenceUV_positionFieldVector L hL N a.1 a.2 x)) φ y
          ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullOrderedCoefficient
            (r := r) L hL v top h M χ γ j]
    pair α k = (-1 : ℂ)^q *
      pair (fun a => ((α a).1, !(α a).2)) (fun a => referenceDensityRetainedReversal L hL N (k a)) := by
  classical
  intro pair
  let weight (x : ReferenceUVBarePositions r q) :=
    referenceUV_barePotentialDensity L v x * ∏ i, φ i (x (referenceUV_bareSource i))
  let density (β : Fin u.card → Bool × Bool)
      (p : Fin u.card → ReferenceDensityRetainedMode L hL N) (x : ReferenceUVBarePositions r q) :=
    ∑ s : {s // s ∈ referenceUV_bareSelections r q u.card},
      nativeUVC3TopBareSelectedLogDensity L hL v χ top M h u
        (fun y i => referenceUV_fourierTestMap L hL N β p E
          (referenceUV_bareFourierField L hL N χ y i)) s j x
  let μ := Measure.pi fun _ : Fin (2*r+q) => volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let a := (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹)
  have hpair (β) (p) : pair β p = a * (∫ x, weight x * density β p x ∂μ) := by
    let P := referenceUV_fourierTestMap L hL N β p E
    let Q (γ : Bool × Bool) (x : ℝ × ℝ) := P (referenceUV_positionFieldVector L hL N γ.1 γ.2 x)
    have hQ (γ) : Continuous (Q γ) :=
      P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL N γ.1 γ.2)
    have hQb (γ) : ∃ K : ℝ, ∀ x, ‖Q γ x‖ ≤ K := by
      let A := P.toContinuousLinearMap
      obtain ⟨K, hK⟩ := referenceUV_positionFieldVector_norm_le L hL N γ.1 γ.2
      exact ⟨‖A‖ * K, fun x => (A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg A))⟩
    have hT (γ : Fin u.card → Bool × Bool) := referenceUV_exteriorCoefficientTest_measurable_bounded u γ Q hQ hQb
      φ (fun i => (hφ i).measurable) hφb
    have hread := nativeUVC3TopFormalLog_coord_eq_restoredOrderedPairings (r := r)
      L hL top h M N hh hN v hv χ φ hφ u j P (fun γ => (hT γ).1) (fun γ => (hT γ).2)
    have hint := nativeUVC3TopFormalLog_coord_eq_selectedIntegrals (r := r)
      L hL top M N h hh hN v hv χ φ hφ u j P
    exact hread.symm.trans (congrArg (a * ·) hint)
  rw [hpair, hpair]
  let β (i : Fin u.card) := ((α i).1, !(α i).2)
  let p (i : Fin u.card) := referenceDensityRetainedReversal L hL N (k i)
  have hpoint (x) : density α k x = (-1 : ℂ)^q * density β p x :=
    routeB_bareSelectedLogs_reverseFourierCharge L hL v top h M N χ u j x α k E
  have hIntegral : (∫ x, weight x * density α k x ∂μ) =
      (-1 : ℂ)^q * ∫ x, weight x * density β p x ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [hpoint]
      ring
  rw [hIntegral]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
