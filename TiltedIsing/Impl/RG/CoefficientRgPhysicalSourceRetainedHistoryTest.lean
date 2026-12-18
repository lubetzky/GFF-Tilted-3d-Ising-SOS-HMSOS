-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedCutoff
import Mathlib.Tactic

/-! # Low-field test of the one-retained-leg subtraction -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators

/-- For one retained marked leg, center the contracted occurrence first.
The signed difference then consists of a contracted difference tested at
the original retained sites, and a sampled retained difference multiplied
by the centered contraction. The sampling uses the jet of the actual
retained low field (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistory_test_sub_eq_of_adaptedCutoff
    {n : ℕ} (D : AdaptedInfraredCutoffData) (j : ℕ)
    (y : Fin n → ℤ × ℤ) (slot : Fin n) (source : ℤ × ℤ)
    (α : Fin n → Fin 4) (m : Fin n → JetMultiIndex) {R : ℝ}
    (φ : (i : Fin n) → JetLowFunction R (α i))
    (hR : R ≤ Real.pi)
    (hmargin : ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi)
    (hφ : ∀ᵐ q ∂(φ slot).spectralMeasure, q ∈ jetAdaptedLowRegion D j)
    (original centered : ℂ) :
    let test (x : Fin n → ℤ × ℤ) := ∏ i, ((φ i).jet (m i)).value (jetShellSite (x i))
    let K (t : ℤ × ℤ) :=
      shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement t)
    let row (t : ℤ × ℤ) := centered * (K (y slot - t) - K (source - t)) *
      test (Function.update y slot t)
    HasSum row
      (original * test y - centered * test (Function.update y slot source) -
        (original - centered) * test y) := by
  classical
  intro test K row
  let ψ := (φ slot).jet (m slot)
  have hψ : ∀ᵐ q ∂ψ.spectralMeasure, q ∈ jetAdaptedLowRegion D j := by
    dsimp only [ψ]
    rwa [(jetKernelOneStep_jet_spectrum (φ slot) (m slot)).1]
  let e := finTwoArrowEquiv ℤ
  have hsample : HasSum
      (fun t : ℤ × ℤ => (K (y slot - t) - K (source - t)) * ψ.value (jetShellSite t))
      (ψ.value (jetShellSite (y slot)) - ψ.value (jetShellSite source)) := by
    apply e.hasSum_iff.mp
    have hcoord (z : ℤ × ℤ) (t : Fin 2 → ℤ) :
        rgIntegerDisplacement (z - e t) =
          ((jetShellSite z).re, (jetShellSite z).im) - ((t 0 : ℝ), (t 1 : ℝ)) := by
      ext <;> simp [rgIntegerDisplacement, jetShellSite, e, finTwoArrowEquiv, piFinTwoEquiv]
    change HasSum (fun t : Fin 2 → ℤ =>
      (K (y slot - e t) - K (source - e t)) * ψ.value (jetShellSite (e t))) _
    have hsite (t : Fin 2 → ℤ) :
        jetShellSite (e t) = (⟨(t 0 : ℝ), (t 1 : ℝ)⟩ : ℂ) := by
      apply Complex.ext <;> simp [jetShellSite, e, finTwoArrowEquiv, piFinTwoEquiv]
    simpa only [K, hcoord, hsite] using
      ψ.samplingDifference_adapted D j hR hmargin hψ (jetShellSite (y slot)) (jetShellSite source)
  let T := ∏ i ∈ Finset.univ.erase slot, ((φ i).jet (m i)).value (jetShellSite (y i))
  have htest (t : ℤ × ℤ) : test (Function.update y slot t) = ψ.value (jetShellSite t) * T := by
    unfold test
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ slot), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hy : test y = ψ.value (jetShellSite (y slot)) * T := by
    simpa only [Function.update_eq_self] using htest (y slot)
  have hr (t : ℤ × ℤ) : row t =
      (centered * T) * ((K (y slot - t) - K (source - t)) * ψ.value (jetShellSite t)) := by
    unfold row
    rw [htest]
    ring
  have ht := hsample.mul_left (centered * T)
  rw [← show row = _ from funext hr] at ht
  convert ht using 1
  rw [hy, htest]
  ring

end TiltedIsing.Impl.RG
