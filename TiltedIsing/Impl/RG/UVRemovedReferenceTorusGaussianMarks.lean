-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusScaleTiedMarks
public import TiltedIsing.Impl.RG.ReferenceUVGaussianPotential
import Mathlib.Tactic

/-! # The source's reference potential

The reference potential is the normalized Gaussian
`v₀(y) = π⁻¹ e^{-|y|²}` in adapted coordinates,
periodized on the adapted torus of side `L`
(`referenceUV_gaussianTorusPotential`, with `ReferenceUVTorusPotentialBounds` uniform
in `L ≥ 1`: `referenceUV_gaussianTorusPotential_bounds`). In lattice units
it is `referenceUV_latticePotential L hL t v₀_L`. This file specializes
`referenceTorus_initialMarks_irrelevant_uniform_lattice` to it: the
potential constants disappear from the statement.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- ** for the Gaussian reference potential.**
The integrated reference ultraviolet kernels of the reference model with
the source's Gaussian potential, in lattice units at reference scale `-t`,
are irrelevant initial marks with norm bounded uniformly in the adapted
side `L ≥ 1`, the quotient, the twists and the Fermi datum. -/
theorem referenceTorus_initialMarks_irrelevant_gaussian :
    ∃ cS cT : ℝ, 1 ≤ cS ∧ 0 < cT ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (ε : ℝ), 0 < ε → Real.sqrt 1000 * ε ≤ 1 / 64 →
    ∃ κ : ℝ, 0 < κ ∧ ∃ γ₀ > 0, ∃ Bt : ℝ≥0∞, Bt ≠ ⊤ ∧
      ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 → 2 * infraredScale D 0 ≤ 1 →
      ∀ (t : ℕ) (κ₁ : ℝ), 0 ≤ κ₁ → κ₁ ≤ κ / Real.sqrt ((2 : ℝ) ^ t) →
      κ₁ ≤ c * Real.sqrt (infraredScale D 0) / 4 →
      let s := infraredScale D 0
      let B := ENNReal.ofReal ((2 + 48 / (c * Real.sqrt s / 2) ^ 4) * C)
      let sq := ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ t))
      ∀ κr ρr : ℝ, 0 < κr → κr ≤ cT → 0 ≤ ρr → 4 * κr * Real.sqrt s ≤ 2 * κ₁ →
      4 * ((ENNReal.ofReal (2 * ρr * Real.sqrt s) * B) * sq) * ENNReal.ofReal ε < 1 →
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L → ∀ [Fact (0 < (2 : ℝ) ^ t * L)]
        (hL' : 0 < (2 : ℝ) ^ t * L),
      ∀ (g : ℂ), ‖g‖ₑ * (ENNReal.ofReal γ₀)⁻¹ < 1 →
      ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
          let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
          let W := referenceUV_torusCoefficient (r := r+1) ((2 : ℝ) ^ t * L) hL'
            (referenceUV_latticePotential L hL t (referenceUV_gaussianTorusPotential L))
            (Fin.elim0 : Fin 0 → Bool) α N (-(t : ℤ)) N j
          (∫⁻ x, referenceUV_torusSteinerWeight ((2 : ℝ) ^ t * L) (κ / Real.sqrt ((2 : ℝ) ^ t)) x
              ∂(μ f α r-W).variation) ≤
            sq^f*((2*Bt*((ENNReal.ofReal ε)^f*((ENNReal.ofReal γ₀)⁻¹)^(r+1)))*
              (3/4 : ℝ≥0∞)^N*(1-3/4 : ℝ≥0∞)⁻¹)) ∧
        ∃ hs : ∀ (f : ℕ) (α : Fin f → Bool × Bool),
            (∑' r, (g^(r+1) • μ f α r).variation Set.univ) ≠ ⊤,
          ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)],
          (∀ b : Γ, referenceUV_toSquareTorus ((2 : ℝ) ^ t * L) (rgIntegerDisplacement b.val) = 0) →
          (∀ δ : ℝ × ℝ, referenceUV_toSquareTorus ((2 : ℝ) ^ t * L) δ = 0 →
            ∃ γ' : Γ, δ = rgIntegerDisplacement γ'.val) →
          (volume : Measure (ReferenceUVSquareTorus ((2 : ℝ) ^ t * L))) Set.univ ≤
            Fintype.card ((ℤ × ℤ) ⧸ Γ) →
          ∀ (χ : Fin 4 → Γ → ℂ), (∀ l b, ‖χ l b‖ = 1) → ∀ (p : Fin 2 → ℝ × ℝ),
          let K := referenceTorus_twistedMarkKernel ((2 : ℝ) ^ t * L) Γ χ
            (shellInverseFourierInterpolation (renormalizedExternalCutoff D 0))
            (referenceTorus_uvLimitMarkMeasure fun f α =>
              referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hs f α))
          (finiteVolumeInitialMark D p Γ K).IsIrrelevant ∧
          (finiteVolumeInitialMark D p Γ K).normAt κr ρr s ≤
            ENNReal.ofReal (3 * cS) * (ENNReal.ofReal (2 + 48 / κr ^ 4) *
              (ENNReal.ofReal (s ^ (-2 : ℝ)) *
                ((Bt+2*Bt*(1-3/4 : ℝ≥0∞)⁻¹) * (‖g‖ₑ*(ENNReal.ofReal γ₀)⁻¹) *
                  (1-‖g‖ₑ*(ENNReal.ofReal γ₀)⁻¹)⁻¹ *
                  (1-4*((ENNReal.ofReal (2 * ρr * Real.sqrt s) * B) * sq)*
                    ENNReal.ofReal ε)⁻¹))) := by
  obtain ⟨cS, cT, hcS, hcT, C, c, hC, hc, H⟩ :=
    referenceTorus_initialMarks_irrelevant_uniform_lattice
  refine ⟨cS, cT, hcS, hcT, C, c, hC, hc, ?_⟩
  intro ε hε hsmall
  obtain ⟨κ, hκ, Hκ⟩ := H ε hε hsmall
  obtain ⟨vInf, v₁, v₂, hInf, h₁, h₂, hv⟩ := referenceUV_gaussianTorusPotential_bounds κ hκ.le
  obtain ⟨γ₀, hγ₀, Bt, hBt, HB⟩ := Hκ vInf v₁ v₂ hInf h₁ h₂
  refine ⟨κ, hκ, γ₀, hγ₀, Bt, hBt, ?_⟩
  intro D hD hd0 t κ₁ hκ₁ hκ₁κ hκc s B sq κr ρr hκr hκrc hρr hκs ha L _ hL hL₁ _ hL'
  exact HB D hD hd0 t κ₁ hκ₁ hκ₁κ hκc κr ρr hκr hκrc hρr hκs ha L hL hL₁ hL'
    (referenceUV_gaussianTorusPotential L) (hv L hL₁)

/-! ## Statement

* Source: as `referenceTorus_initialMarks_irrelevant_uniform_lattice`, with
 the reference potential fixed by §5.7.2 [`sec:height-covariance`].
* Lean: `referenceTorus_initialMarks_irrelevant_gaussian`.
* Quantifier order: `∃ cS cT C c ∀ ε ∃ κ ∃ γ₀ Bt ∀ D t κ₁ κr ρr L g ∃ μ
 ∀ Γ χ p`; the potential constants are absorbed (`vInf, v₁, v₂` of
 `referenceUV_gaussianTorusPotential_bounds` at the `κ`).
* Premises: those of the general statement, minus the potential bounds,
 which are proved (`referenceUV_gaussianTorusPotential_bounds`).
* Reading: the trimmed family is the sum over all orders
 `r ≥ 0` of the Gaussian-model coefficients, i.e. all reference graphs
 with the Gaussian potential (the bare vertex and every graph containing
 it), with the pure-local part removed by the trim; the marks
 therefore contain the smooth reference-potential remainders together
 with the integrated ultraviolet kernels.
-/

end TiltedIsing.Impl.RG
