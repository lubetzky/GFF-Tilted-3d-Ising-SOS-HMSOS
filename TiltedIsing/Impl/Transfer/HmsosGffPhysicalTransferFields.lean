-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferSpectral
public import TiltedIsing.Frozen.Defs.HasGFFScalingLimit

/-! # Test and local Sobolev topology for height fields

§6.2 [`sec:transfer-criteria`]; §6.1 [`sec:quantitative-coordinate-change`]; .
A representative modulo constants is chosen by subtracting a fixed smooth
test of integral one, exactly as at §6.1 [`sec:quantitative-coordinate-change`]. Local spectral data and
test pairings belong to one field and obey the sine expansion identity.
In particular they cannot be specified as unrelated random variables.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff BigOperators

noncomputable section

/-- Smooth compactly supported tests, with smoothness `∞`, not analytic
regularity. The integral-zero condition is imposed at use sites. -/
abbrev HmsosSmoothTest :=
  {f : EuclideanSpace ℝ (Fin 2) → ℝ // ContDiff ℝ ∞ f ∧ HasCompactSupport f}

/-- The fixed unit-integral test used to select representatives modulo
constants (§6.1 [`sec:quantitative-coordinate-change`]). -/
abbrev HmsosUnitTest := {η : HmsosSmoothTest // ∫ u, η.1 u = 1}

/-- Evaluate a Euclidean-plane test on the product coordinates used by
the rectangle basis. -/
def hmsosTestOnProduct (f : HmsosSmoothTest) (z : ℝ × ℝ) : ℝ :=
  f.1 (WithLp.toLp 2 ![z.1, z.2])

/-- The ordinary rectangle sine coefficient of a smooth test. -/
def hmsosTestSineCoefficient (U : CorrectionRectangle) (f : HmsosSmoothTest)
    (j : ℕ × ℕ) : ℝ :=
  ∫ z, U.sineMode j z * hmsosTestOnProduct f z ∂U.measure

/-- A full rectangle sine mode extended by zero, in the Euclidean
coordinates of the frozen pairing. It need not be smooth at the boundary;
`testPairing` is defined on these actual integrable tests as well. -/
def hmsosRectangleSineTest (U : CorrectionRectangle) (j : ℕ × ℕ)
    (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  U.window.indicator (U.sineMode j) (u 0, u 1)

/-- Smooth observations together with all rectangle spectral modes.
The latter prevent undetected rectangle-boundary data from being chosen
independently of the limiting random field. -/
abbrev HmsosFieldObservationTest := HmsosSmoothTest ⊕ (CorrectionRectangle × (ℕ × ℕ))

def hmsosFieldObservationFunction : HmsosFieldObservationTest →
    EuclideanSpace ℝ (Fin 2) → ℝ
  | .inl f => f.1
  | .inr (U, j) => hmsosRectangleSineTest U j

/-- The zero-integral test corresponding to the fixed representative. -/
def hmsosCenteredObservationTest (η : HmsosUnitTest) (f : HmsosFieldObservationTest)
    (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  hmsosFieldObservationFunction f u -
    (∫ v, hmsosFieldObservationFunction f v) * η.1.1 u

/-- A local `H^{-s}` field represented modulo constants by a fixed test.
The rectangle values are genuine Hilbert-space elements. Their
pairing with every smooth test supported in the interior of the rectangle
is the same as the global test pairing, through a summable sine expansion.
This is the usual compatible local spectral realization of a field. -/
structure HmsosLocalSobolevField (s : ℝ) (η : HmsosUnitTest) where
  pairing : HmsosSmoothTest → ℝ
  rectangle : ∀ U : CorrectionRectangle, HmsosRectangleSobolevField U s
  normalized : pairing η.1 = 0
  compatible : ∀ (U : CorrectionRectangle) (f : HmsosSmoothTest),
    tsupport (hmsosTestOnProduct f) ⊆ interior U.window →
      Summable (fun j : ℕ × ℕ =>
        HmsosRectangleSobolevField.coefficient (rectangle U) j *
          hmsosTestSineCoefficient U f j) ∧
      pairing f = ∑' j : ℕ × ℕ,
        HmsosRectangleSobolevField.coefficient (rectangle U) j *
          hmsosTestSineCoefficient U f j

/-- Simultaneous test and rectangle observations of the same field. -/
def hmsosLocalSobolevObservation {s : ℝ} {η : HmsosUnitTest}
    (g : HmsosLocalSobolevField s η) :
    (HmsosSmoothTest → ℝ) ×
      (∀ U : CorrectionRectangle, HmsosRectangleSobolevField U s) :=
  (g.pairing, g.rectangle)

/-- The joint topology of test pairings and local Sobolev norms. -/
instance (s : ℝ) (η : HmsosUnitTest) : TopologicalSpace (HmsosLocalSobolevField s η) :=
  TopologicalSpace.induced hmsosLocalSobolevObservation inferInstance

instance (s : ℝ) (η : HmsosUnitTest) : MeasurableSpace (HmsosLocalSobolevField s η) :=
  borel _

instance (s : ℝ) (η : HmsosUnitTest) : BorelSpace (HmsosLocalSobolevField s η) := ⟨rfl⟩

/-- Every smooth-test pairing is continuous in the joint field topology. -/
theorem continuous_hmsosLocalSobolevPairing (s : ℝ) (η : HmsosUnitTest)
    (f : HmsosSmoothTest) :
    Continuous (fun g : HmsosLocalSobolevField s η => g.pairing f) := by
  have hc : Continuous (@hmsosLocalSobolevObservation s η) := continuous_induced_dom
  exact (continuous_apply f).comp (continuous_fst.comp hc)

/-- Every rectangle spectral field is continuous in the same topology,
so field-valued convergence includes the norm topology. -/
theorem continuous_hmsosLocalSobolevRectangle (s : ℝ) (η : HmsosUnitTest)
    (U : CorrectionRectangle) :
    Continuous (fun g : HmsosLocalSobolevField s η => g.rectangle U) := by
  have hc : Continuous (@hmsosLocalSobolevObservation s η) := continuous_induced_dom
  exact (continuous_apply U).comp (continuous_snd.comp hc)

/-- A rescaled field realizes the frozen `eq:test-field` on *every* test,
with the printed representative modulo constants. Its spectral components
are tied to those same pairings by `compatible`. This predicate is used
as a conclusion when asserting existence of field realizations. -/
def HmsosRealizesTestPairing (μ : Measure (ℤ × ℤ → ℤ)) (k : ℕ+)
    (h : ℤ × ℤ → ℤ) {s : ℝ} {η : HmsosUnitTest}
    (g : HmsosLocalSobolevField s η) : Prop :=
  (∀ f : HmsosSmoothTest,
    g.pairing f = TiltedIsing.testPairing μ k f.1 h -
      (∫ u, f.1 u) * TiltedIsing.testPairing μ k η.1.1 h) ∧
  ∀ (U : CorrectionRectangle) (j : ℕ × ℕ),
    HmsosRectangleSobolevField.coefficient (g.rectangle U) j =
      TiltedIsing.testPairing μ k (hmsosRectangleSineTest U j) h -
        (∫ u, hmsosRectangleSineTest U j u) *
          TiltedIsing.testPairing μ k η.1.1 h

/-- On integral-zero tests the representative is precisely the frozen
test pairing, without any normalization term. -/
theorem hmsosRealizesTestPairing_integral_zero
    {μ : Measure (ℤ × ℤ → ℤ)} {k : ℕ+} {h : ℤ × ℤ → ℤ}
    {s : ℝ} {η : HmsosUnitTest} {g : HmsosLocalSobolevField s η}
    (hg : HmsosRealizesTestPairing μ k h g) (f : HmsosSmoothTest)
    (hf : ∫ u, f.1 u = 0) :
    g.pairing f = TiltedIsing.testPairing μ k f.1 h := by
  simpa only [hf, zero_mul, sub_zero] using hg.1 f

/-- Evaluation of either kind of observation on the same field. -/
def hmsosFieldObservationValue {s : ℝ} {η : HmsosUnitTest}
    (g : HmsosLocalSobolevField s η) : HmsosFieldObservationTest → ℝ
  | .inl f => g.pairing f
  | .inr (U, j) => HmsosRectangleSobolevField.coefficient (g.rectangle U) j

/-- The law of `σ GFF ∘ L` on the local spectral field space is specified
by its joint Gaussian laws on integral-zero smooth tests. The topology
is additional data and is not replaced by finite-test convergence. -/
def HmsosLocalSobolevGffLaw {s : ℝ} {η : HmsosUnitTest}
    (ν : ProbabilityMeasure (HmsosLocalSobolevField s η)) (σ : ℝ)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ (m : ℕ) (f : Fin m → HmsosFieldObservationTest),
      (Matrix.of fun i j => TiltedIsing.gffCovariance σ L
        (hmsosCenteredObservationTest η (f i)) (hmsosCenteredObservationTest η (f j))).PosSemidef ∧
      (ν : Measure (HmsosLocalSobolevField s η)).map
        (fun g => (WithLp.toLp 2 (fun j => hmsosFieldObservationValue g (f j)) :
          EuclideanSpace ℝ (Fin m))) =
      multivariateGaussian 0
        (Matrix.of fun i j => TiltedIsing.gffCovariance σ L
          (hmsosCenteredObservationTest η (f i)) (hmsosCenteredObservationTest η (f j)))

/-- Full GFF convergence jointly on tests and locally in `H^{-s}` modulo
constants for every `s > s₀` (§6.1 [`sec:quantitative-coordinate-change`]). Existence of the actual
field realizations is part of the assertion, not an added hypothesis.
Every smooth unit-integral choice of representative gives this limit. -/
def HmsosHasLocalSobolevGffLimit (μ : ProbabilityMeasure (ℤ × ℤ → ℤ))
    (σ : ℝ) (L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (s₀ : ℝ) : Prop :=
  TiltedIsing.HasGFFScalingLimit μ σ L ∧
  ∀ s : ℝ, s₀ < s → ∀ η : HmsosUnitTest,
    ∃ X : ℕ+ → (ℤ × ℤ → ℤ) → HmsosLocalSobolevField s η,
    ∃ ν : ProbabilityMeasure (HmsosLocalSobolevField s η),
      (∀ k h, HmsosRealizesTestPairing (μ : Measure (ℤ × ℤ → ℤ)) k h (X k h)) ∧
      HmsosLocalSobolevGffLaw ν σ L ∧
      TendstoInDistribution X atTop id
        (fun _ => (μ : Measure (ℤ × ℤ → ℤ)))
        (ν : Measure (HmsosLocalSobolevField s η))

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction helpers

§6.1 [`sec:quantitative-coordinate-change`]. The realization hypothesis is equality with the actual frozen pairing, for smooth tests and every full rectangle mode. The integral-zero clause removes only the printed representative-normalization term. Continuity uses the same joint induced topology for smooth tests and actual Hilbert fields.

Lean statements, verbatim:

```lean
theorem continuous_hmsosLocalSobolevPairing (s: ℝ) (η : HmsosUnitTest)
 (f: HmsosSmoothTest):
 Continuous (fun g: HmsosLocalSobolevField s η => g.pairing f)
```

```lean
theorem continuous_hmsosLocalSobolevRectangle (s: ℝ) (η : HmsosUnitTest)
 (U: CorrectionRectangle):
 Continuous (fun g: HmsosLocalSobolevField s η => g.rectangle U)
```

```lean
theorem hmsosRealizesTestPairing_integral_zero
 {μ : Measure (ℤ × ℤ → ℤ)} {k: ℕ+} {h: ℤ × ℤ → ℤ}
 {s: ℝ} {η : HmsosUnitTest} {g: HmsosLocalSobolevField s η}
 (hg: HmsosRealizesTestPairing μ k h g) (f: HmsosSmoothTest)
 (hf: ∫ u, f.1 u = 0):
 g.pairing f = TiltedIsing.testPairing μ k f.1 h
```
-/
