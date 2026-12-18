-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelMixingSwitching

import Mathlib.Tactic

/-! # Finite-gas covariance from switching

The event switching estimate controls bounded window observables independently of the number
of spin configurations. This module connects the finite-gas expectation to the mapped PMF
measure used by the joint-limit covariance API (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators
attribute [local instance] Classical.propDecidable

private theorem mixingCovarianceGasAllowedFamilyFinite {G : ContourGasCarrier}
    (S : Finset G.Carrier) :
    Finite (ContourGas.GasAllowedFamily (G := G) (S : Set G.Carrier)) := by
  let enc : ContourGas.GasAllowedFamily (G := G) (S : Set G.Carrier) → S.powerset :=
    fun F => ⟨F.val.val, Finset.mem_powerset.mpr F.property⟩
  have henc : Function.Injective enc := by
    intro X Y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun T : S.powerset => T.val) h
  exact Finite.of_injective enc henc

/-- Integrating a finite-gas observable against its mapped PMF is the same as taking its
normalized finite-gas expectation. -/
theorem finiteGasObservable_finiteLaw_integral_eq_expectation
    {G : ContourGasCarrier} {z : G.Carrier → NNReal} {S : Finset G.Carrier}
    (π : ContourGas.Law z (S : Set G.Carrier))
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace (ContourGas.GasAllowedFamily (G := G) (S : Set G.Carrier))]
    [MeasurableSingletonClass
      (ContourGas.GasAllowedFamily (G := G) (S : Set G.Carrier))]
    (obs : Finset G.Carrier → Ω) (f : Ω → ℝ)
    (hobs : Measurable (fun X : ContourGas.GasAllowedFamily
      (G := G) (S : Set G.Carrier) => obs X.val.val))
    (hf : Measurable f) :
    (∫ x, f x ∂(finiteGasObservablePMF π obs).toMeasure) =
      ContourGas.expectation π (fun X => f (obs X)) := by
  classical
  letI : Finite (ContourGas.GasAllowedFamily (G := G) (S : Set G.Carrier)) :=
    mixingCovarianceGasAllowedFamilyFinite S
  letI : Fintype (ContourGas.GasAllowedFamily (G := G) (S : Set G.Carrier)) :=
    Fintype.ofFinite _
  let p := ContourGas.lawPMF π
  let obs' : ContourGas.GasAllowedFamily (G := G) (S : Set G.Carrier) → Ω :=
    fun X => obs X.val.val
  have hmeas : Measurable obs' := hobs
  have hfmeas : Measurable f := hf
  have hmap : finiteGasObservablePMF π obs = p.map obs' := rfl
  calc
    (∫ x, f x ∂(finiteGasObservablePMF π obs).toMeasure) =
        ∫ x, f x ∂(p.map obs').toMeasure := by rw [hmap]
    _ = ∫ X, f (obs' X) ∂p.toMeasure := by
      rw [← PMF.toMeasure_map obs' p hmeas]
      exact MeasureTheory.integral_map hmeas.aemeasurable
        hfmeas.aestronglyMeasurable
    _ = ∑ X, (p X).toReal * f (obs' X) := by
      rw [PMF.integral_eq_sum]
      simp only [smul_eq_mul]
    _ = ContourGas.expectation π (fun X => f (obs X)) := by
      unfold ContourGas.expectation
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro X hX
      simp [p, obs', ContourGas.probability]

/- Statement — `finiteGasObservable_finiteLaw_integral_eq_expectation`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem finiteGasObservable_finiteLaw_integral_eq_expectation
    {G : ContourGasCarrier} {z : G.Carrier → NNReal} {S : Finset G.Carrier}
    (π : ContourGas.Law z (S : Set G.Carrier))
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace (ContourGas.GasAllowedFamily (G := G) (S : Set G.Carrier))]
    [MeasurableSingletonClass
      (ContourGas.GasAllowedFamily (G := G) (S : Set G.Carrier))]
    (obs : Finset G.Carrier → Ω) (f : Ω → ℝ)
    (hobs : Measurable (fun X : ContourGas.GasAllowedFamily
      (G := G) (S : Set G.Carrier) => obs X.val.val))
    (hf : Measurable f) :
    (∫ x, f x ∂(finiteGasObservablePMF π obs).toMeasure) =
      ContourGas.expectation π (fun X => f (obs X))
```

- `π` is a normalized finite gas law on the type set `S`.
- `obs` is the spin-window observable of a sampled contour family.
- `f` is measurable on the observable space, and the push-forward observable is measurable.
- The conclusion identifies that integral with the source gas expectation.
-/

/-- The event switching norm controls bounded expectations of finite-gas spin windows. -/
theorem matchingSectorFiniteGasWindow_expectation_sub_le
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (β : ℝ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (S T : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (f : (A → Bool) → ℝ) (B t : ℝ) (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ B) :
    let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)
    let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := contourBoltzmannActivity β
    let π := ContourGas.finiteLaw (G := G) z S
    let ρ := ContourGas.finiteLaw (G := G) z T
    contourWindowTV π ρ reference A ≤ t →
    |ContourGas.expectation π (fun X => f (contourWindowSpins reference A X)) -
      ContourGas.expectation ρ (fun X => f (contourWindowSpins reference A X))| ≤
        2 * B * t := by
  classical
  dsimp
  intro hTV
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := contourBoltzmannActivity β
  let π := ContourGas.finiteLaw (G := G) z S
  let ρ := ContourGas.finiteLaw (G := G) z T
  let obs : Finset (MatchingSectorContour n Θ₁ Θ₂ M) → A → Bool :=
    contourWindowSpins reference A
  letI : Fintype (A → Bool) := inferInstance
  letI : MeasurableSpace (A → Bool) := MeasurableSpace.pi
  letI : MeasurableSingletonClass (A → Bool) := inferInstance
  letI : DiscreteMeasurableSpace (A → Bool) := inferInstance
  let μ := (finiteGasObservablePMF π obs).toMeasure
  let ν := (finiteGasObservablePMF ρ obs).toMeasure
  letI : Finite (ContourGas.GasAllowedFamily
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M))
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))) := by
    exact mixingCovarianceGasAllowedFamilyFinite
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M)) S
  letI : Fintype (ContourGas.GasAllowedFamily
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M))
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))) := Fintype.ofFinite _
  letI : MeasurableSpace (ContourGas.GasAllowedFamily
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M))
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))) := ⊤
  letI : MeasurableSingletonClass (ContourGas.GasAllowedFamily
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M))
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))) :=
    inferInstance
  letI : Finite (ContourGas.GasAllowedFamily
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M))
      (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))) := by
    exact mixingCovarianceGasAllowedFamilyFinite
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M)) T
  letI : Fintype (ContourGas.GasAllowedFamily
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M))
      (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))) := Fintype.ofFinite _
  letI : MeasurableSpace (ContourGas.GasAllowedFamily
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M))
      (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))) := ⊤
  letI : MeasurableSingletonClass (ContourGas.GasAllowedFamily
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M))
      (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))) :=
    inferInstance
  have hobsS : Measurable (fun X : ContourGas.GasAllowedFamily
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M))
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)) => obs X.val.val) :=
    measurable_of_countable _
  have hobsT : Measurable (fun X : ContourGas.GasAllowedFamily
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M))
      (T : Set (MatchingSectorContour n Θ₁ Θ₂ M)) => obs X.val.val) :=
    measurable_of_countable _
  have hfmeas : Measurable f := measurable_of_countable _
  have hIntS := @finiteGasObservable_finiteLaw_integral_eq_expectation
    G z S π (A → Bool) (inferInstance : MeasurableSpace (A → Bool))
    (inferInstance : MeasurableSingletonClass (A → Bool))
    (inferInstance : MeasurableSpace (ContourGas.GasAllowedFamily
      (G := G) (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))))
    (inferInstance : MeasurableSingletonClass (ContourGas.GasAllowedFamily
      (G := G) (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))))
    obs f hobsS hfmeas
  have hIntT := @finiteGasObservable_finiteLaw_integral_eq_expectation
    G z T ρ (A → Bool) (inferInstance : MeasurableSpace (A → Bool))
    (inferInstance : MeasurableSingletonClass (A → Bool))
    (inferInstance : MeasurableSpace (ContourGas.GasAllowedFamily
      (G := G) (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))))
    (inferInstance : MeasurableSingletonClass (ContourGas.GasAllowedFamily
      (G := G) (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))))
    obs f hobsT hfmeas
  have hEvent : ∀ E : Set (A → Bool), |μ.real E - ν.real E| ≤ t := by
    intro E
    have h := matchingSectorFiniteGasWindow_event_le
      n Θ₁ Θ₂ M β reference A S T E
    simpa [G, z, π, ρ, obs, μ, ν] using h.trans (by
      exact hTV)
  have hIntegral := jointLimit_integral_sub_le_two_eventSup μ ν f B t hB hf hEvent
  rw [← hIntS, ← hIntT]
  simpa [μ, ν] using hIntegral

/- Statement — `matchingSectorFiniteGasWindow_expectation_sub_le`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorFiniteGasWindow_expectation_sub_le
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (β : ℝ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (S T : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (f : (A → Bool) → ℝ) (B t : ℝ) (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ B) :
    let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)
    let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := contourBoltzmannActivity β
    let π := ContourGas.finiteLaw (G := G) z S
    let ρ := ContourGas.finiteLaw (G := G) z T
    contourWindowTV π ρ reference A ≤ t →
    |ContourGas.expectation π (fun X => f (contourWindowSpins reference A X)) -
      ContourGas.expectation ρ (fun X => f (contourWindowSpins reference A X))| ≤
        2 * B * t
```

- The finite gas on `S` and the comparison gas on `T` are the two source laws.
- The spin window is `A`; `f` is bounded by `B`.
- The event-TV hypothesis is the switching error, and the conclusion is its expectation form.
-/

end TiltedIsing.Impl.Ising
end
