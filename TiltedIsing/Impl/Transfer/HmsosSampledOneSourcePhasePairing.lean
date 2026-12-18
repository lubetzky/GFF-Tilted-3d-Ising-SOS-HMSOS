-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePhaseTransport
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceFieldSymmetry
import TiltedIsing.Impl.RG.JetKernelLowTranslation
import Mathlib.Tactic

/-! # Preservation of the adapted test region under the marked phase -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- Multiplying the test density by a constant scales the jet
without changing its spectral measure. -/
@[expose] noncomputable def JetLowFunction.scaleDensity {R : ℝ} {a : Fin 4}
    (φ : JetLowFunction R a) (c : ℂ) : JetLowFunction R a where
  spectralMeasure := φ.spectralMeasure
  finite := φ.finite
  density q := c * φ.density q
  density_integrable := φ.density_integrable.const_mul c
  support := φ.support

private theorem JetLowFunction.scaleDensity_directional {R : ℝ} {a : Fin 4}
    (φ : JetLowFunction R a) (c : ℂ) (u : ℂ) :
    (φ.scaleDensity c).directional u = (φ.directional u).scaleDensity c := by
  cases φ
  simp only [JetLowFunction.scaleDensity, JetLowFunction.directional]
  congr 1
  funext q
  ring

/-- Density scaling commutes with every iterated directional derivative. -/
theorem JetLowFunction.scaleDensity_iteratedDirectional {R : ℝ} {a : Fin 4}
    (φ : JetLowFunction R a) (c : ℂ) (l : List ℂ) :
    (φ.scaleDensity c).iteratedDirectional l = (φ.iteratedDirectional l).scaleDensity c := by
  induction l generalizing φ with
  | nil => rfl
  | cons d l ih =>
    simp only [JetLowFunction.iteratedDirectional]
    rw [JetLowFunction.scaleDensity_directional, ih]

/-- The position value scales by the same scalar as the spectral density. -/
theorem JetLowFunction.scaleDensity_value {R : ℝ} {a : Fin 4}
    (φ : JetLowFunction R a) (c z : ℂ) :
    (φ.scaleDensity c).value z = c * φ.value z := by
  rw [JetLowFunction.value_eq_integral_phase, JetLowFunction.value_eq_integral_phase]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  simp only [JetLowFunction.scaleDensity]
  ring

/-- The finite flavor phases in a recentered marked coefficient
can be moved to the density of each low field. The spectral
support condition stays exactly the same (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawFullLowPairing_fermiPhase {n : ℕ} {R : ℝ} {S : Set ℂ}
    (p : Fin 2 → ℝ × ℝ) (u : ℤ × ℤ) (U W : SourceRGRawKernel)
    (h : ∀ φ : JetLowFamily R n,
      (∀ i a, ∀ᵐ q ∂(φ i a).spectralMeasure, q ∈ S) →
      (∑ α, ∑' x, U n α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑ α, ∑' x, W n α x * ∏ l, φ.jetValue l (α l) (x l)) :
    ∀ φ : JetLowFamily R n,
      (∀ i a, ∀ᵐ q ∂(φ i a).spectralMeasure, q ∈ S) →
      (∑ α, ∑' x, sourceRGRawFermiPhase p u U n α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑ α, ∑' x, sourceRGRawFermiPhase p u W n α x * ∏ l, φ.jetValue l (α l) (x l) := by
  intro φ hφ
  let c (a : Fin 4) := renormalizedLatticeCharacter
    (infraredSignedMomentum a (p (infraredLabelFlavor a))) u
  let ψ : JetLowFamily R n := fun i a => (φ i a).scaleDensity (c a)
  have hψ (i : Fin n) (a : Fin 4) : ∀ᵐ q ∂(ψ i a).spectralMeasure, q ∈ S := hφ i a
  have he (i : Fin n) (a : JetLeg) (x : ℤ × ℤ) :
      ψ.jetValue i a x = c a.1 * φ.jetValue i a x := by
    unfold ψ JetLowFamily.jetValue JetLowFunction.jet
    rw [JetLowFunction.scaleDensity_iteratedDirectional, JetLowFunction.scaleDensity_value]
  have ht (K : SourceRGRawKernel) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      sourceRGRawFermiPhase p u K n α x * ∏ l, φ.jetValue l (α l) (x l) =
        K n α x * ∏ l, ψ.jetValue l (α l) (x l) := by
    simp only [sourceRGRawFermiPhase, jetWordMomentum, renormalizedLatticeCharacter_sum,
      he, Finset.prod_mul_distrib, c, mul_assoc]
  simp_rw [ht]
  exact h ψ hψ

/-- Rephasing preserves exterior symmetry and the vanishing of
unbalanced field words. -/
theorem SourceRGRawExteriorField.fermiPhase {U : SourceRGRawKernel}
    (hU : SourceRGRawExteriorField U) (p : Fin 2 → ℝ × ℝ) (u : ℤ × ℤ) :
    SourceRGRawExteriorField (sourceRGRawFermiPhase p u U) := by
  refine ⟨?_, fun n α x h => by simp only [sourceRGRawFermiPhase, hU.2 n α x h, zero_mul]⟩
  intro n α x π
  have hm : jetWordMomentum p (α ∘ π) = jetWordMomentum p α :=
    Equiv.sum_comp π (fun i => infraredSignedMomentum (α i).1 (p (infraredLabelFlavor (α i).1)))
  simp only [sourceRGRawFermiPhase, hm, hU.1 n α x π, mul_assoc]

end TiltedIsing.Impl.RG
