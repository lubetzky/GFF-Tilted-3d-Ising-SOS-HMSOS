-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferStatement
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitMomentsStatement
public import TiltedIsing.Impl.Transfer.PhysicalPalmDiagonalLaw
public import TiltedIsing.Impl.Transfer.CoordinateMatrix

/-! # Statement for the diagonal HMSOS GFF

§6.3.1 [`sec:hmsos-reconstruction`], referring to Corollary 5.57 [`cor:height-covariance-limit`].
The limiting reference law is identified with the actual complete-fiber
Gibbs laws along every approximating winding sequence. The Gaussian
parameters are identified by the source's second-moment covariance
limit, rather than being arbitrary parameters of a possible Gaussian.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The actual probability matching law, without changing its measure. -/
def hmsosLozengeProbabilityLaw (L : StationaryErgodicLozengeLaw) :
    ProbabilityMeasure TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
  ⟨L.measure, L.probability⟩

/-- The integer diagonal height law of a stationary lozenge law. -/
def hmsosDiagonalHeightLaw (L : StationaryErgodicLozengeLaw) :
    ProbabilityMeasure (ℤ × ℤ → ℤ) :=
  ProbabilityMeasure.map (hmsosLozengeProbabilityLaw L) (fun M => matchingHeight M)

/-- The unmarked edge observation of a whole-plane matching, in exactly
the raw edge-indicator carrier used by `physicalPalmDiagonalLaw`. -/
def hmsosDiagonalMatchingObservation
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) : PhysicalPalmDiagonalData PUnit :=
  (fun e => decide (e ∈ surfacePlaquetteImage (matchingSurface M)), PUnit.unit)

/-- The actual HMSOS reference limit: every admissible sequence of
physical windings has the same local diagonal reference limit. The
finite laws are the complete-fiber Boltzmann laws, not auxiliary RG laws
on a freely selected family (§6.3.1 [`sec:hmsos-reconstruction`]). -/
def HmsosDiagonalReferenceLimit (β : ℝ) (θ₁ θ₂ : ℝ)
    (L : StationaryErgodicLozengeLaw) : Prop :=
  ∀ hβ : 0 < β, ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
    Tendsto (fun k => physicalPalmDiagonalLaw β hβ
      (n := n k) (Θ₁ := Θ₁ k) (Θ₂ := Θ₂ k) (fun _ => PUnit.unit)) atTop
      (𝓝 (ProbabilityMeasure.map (hmsosLozengeProbabilityLaw L)
        hmsosDiagonalMatchingObservation))

/-- The inverse-transpose convention of `eq:dimer-height-gff`, expressed
on the standard Euclidean basis. -/
def HmsosInverseTranspose
    (AD Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ x i, Ld x i = ∑ j : Fin 2, AD.symm (PiLp.single 2 i 1) j * x j

/-- Identification of the Gaussian covariance parameters by the exact
second-moment limit of `eq:height-covariance-limit`, Corollary 5.57 [`cor:height-covariance-limit`].
This uses the equivalent `gffCovariance` convention of the frozen test
interface. Integrability is included for each finite-scale covariance. -/
def HmsosDiagonalCovarianceParameters
    (μ : ProbabilityMeasure (ℤ × ℤ → ℤ)) (aStar : ℝ)
    (AD Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < aStar ∧ HmsosInverseTranspose AD Ld ∧
    ∀ F G : HmsosSmoothTest,
      (∫ u, F.1 u) = 0 → (∫ u, G.1 u) = 0 →
        (∀ k : ℕ+, Integrable
          (fun h => TiltedIsing.testPairing (μ : Measure _) k F.1 h *
            TiltedIsing.testPairing (μ : Measure _) k G.1 h) (μ : Measure _)) ∧
        Tendsto (fun k : ℕ+ => ∫ h,
          TiltedIsing.testPairing (μ : Measure _) k F.1 h *
            TiltedIsing.testPairing (μ : Measure _) k G.1 h ∂(μ : Measure _)) atTop
          (𝓝 (TiltedIsing.gffCovariance
            (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|)) Ld F.1 G.1))

/-- Statement: Theorem 5.1 [`thm:coefficient-rg`], §6.3.1 [`sec:hmsos-reconstruction`].
For every positive physical slope and sufficiently large inverse
temperature, the actual Tetris-image reference law has the diagonal GFF
`sqrt(aStar/|det AD|) GFF ∘ AD^{-T}`. Its covariance is the one identified
by the source covariance limit, and convergence includes the local 
Sobolev topology for every order greater than one.

The existence of the limiting law and its covariance parameters are
conclusions. -/
def HmsosDiagonalGffStatement : Prop :=
  ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → 0 < θ₂ →
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ L : StationaryErgodicLozengeLaw,
        HmsosMixingLozengeLaw L ∧
        HmsosDiagonalReferenceLimit β θ₁ θ₂ L ∧
        (∀ i : Fin 3, lozengeOrientationDensity L i = physicalFaceDensities θ₁ θ₂ i) ∧
        ∃ (aStar : ℝ)
          (AD Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
          HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw L) aStar AD Ld ∧
          HmsosHasLocalSobolevGffLimit (hmsosDiagonalHeightLaw L)
            (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|)) Ld 1

end
end TiltedIsing.Impl.Transfer
end

/-!
## Statement — HmsosDiagonalGffStatement

Lean statement, verbatim:

```lean
def HmsosDiagonalGffStatement : Prop :=
  ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → 0 < θ₂ →
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ L : StationaryErgodicLozengeLaw,
        HmsosMixingLozengeLaw L ∧
        HmsosDiagonalReferenceLimit β θ₁ θ₂ L ∧
        (∀ i : Fin 3, lozengeOrientationDensity L i = physicalFaceDensities θ₁ θ₂ i) ∧
        ∃ (aStar : ℝ)
          (AD Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
          HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw L) aStar AD Ld ∧
          HmsosHasLocalSobolevGffLimit (hmsosDiagonalHeightLaw L)
            (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|)) Ld 1
```

* §6.3.1 [`sec:hmsos-reconstruction`], every positive slope: `∀ θ₁ θ₂` and their strict positivity.
* §6.3.1 [`sec:hmsos-reconstruction`], sufficiently large inverse temperature: `∃ β₀`, its positivity, then every β≥β₀.
* §6.3.1 [`sec:hmsos-reconstruction`], the actual Tetris-image fixed-sector law: `HmsosDiagonalReferenceLimit` uses `physicalPalmDiagonalLaw`, the complete-fiber Gibbs law, along every sequence satisfying `HmsosWindingsConverge`. It quantifies over its positive-temperature proof, not over an auxiliary arbitrary law.
* The section's limiting law is stationary, mixing, and has the prescribed positive densities: the structure `L`, `HmsosMixingLozengeLaw`, and the orientation density equality.
* Theorem 5.58 [`thm:dimer-height-gff`], the Gaussian in `eq:dimer-height-gff`: amplitude `sqrt(aStar/|det AD|)` and `Ld`, with `HmsosInverseTranspose AD Ld` in the covariance-parameter predicate.
* Theorem 5.58 [`thm:dimer-height-gff`], covariance and normalization from `cor:height-covariance-limit`: `HmsosDiagonalCovarianceParameters` identifies the actual finite-scale second-moment limit with the same frozen Gaussian covariance. The parameters are conclusion witnesses, not a new source hypothesis.
* §6.3.1 [`sec:hmsos-reconstruction`], centered diagonal height modulo constants in the stated topology: `hmsosDiagonalHeightLaw L` and `HmsosHasLocalSobolevGffLimit ... 1`, with the explicit smooth and rectangle-mode field realization.
* The statement identifies the Gaussian by its covariance limit; it does not export a canonical RG-selected representative of the equivalent matrix/amplitude parameterization.
 No proof of the diagonal GFF is asserted.
-/
