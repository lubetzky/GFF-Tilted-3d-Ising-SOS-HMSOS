-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelMixingGas
public import TiltedIsing.Impl.Ising.ContourKernelMixingGeometry
public import TiltedIsing.Impl.Probability.JointLimit

import Mathlib.Tactic

/-! # Event total variation controls bounded finite-window laws

On a finite discrete state space, the full `ℓ¹` distance is at most twice the supremum over
event-probability differences. This is the conversion needed to use the source switching
estimate for bounded observables without a factor exponential in the window size.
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

/-- On a finite discrete state space, event total variation controls the full `ℓ¹` distance. -/
theorem jointLimitTV_le_two_eventSup
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : ℝ)
    (hT : ∀ E : Set Ω, |μ.real E - ν.real E| ≤ T) :
    TiltedIsing.Impl.jointLimitTV μ ν ≤ 2 * T := by
  classical
  let d : Ω → ℝ := fun x => μ.real {x} - ν.real {x}
  let P : Finset Ω := Finset.univ.filter fun x => 0 ≤ d x
  let N : Finset Ω := Finset.univ.filter fun x => d x < 0
  have hdis : Disjoint P N := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hpx : 0 ≤ d x := (Finset.mem_filter.mp hx).2
    have hnx : d x < 0 := (Finset.mem_filter.mp hy).2
    exact (not_lt_of_ge hpx) hnx
  have hcover : P ∪ N = Finset.univ := by
    ext x
    by_cases hx : 0 ≤ d x
    · simp [P, N, hx]
    · simp [P, N, hx, lt_of_not_ge hx]
  have hmass (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
      (∑ x : Ω, ρ.real {x}) = 1 := by
    have hsingle : Pairwise (fun x y : Ω => Disjoint ({x} : Set Ω) {y}) := by
      intro x y hxy
      apply Set.disjoint_left.mpr
      intro z hz hz'
      simp only [Set.mem_singleton_iff] at hz hz'
      exact hxy (hz.symm.trans hz')
    have hunion : (⋃ x : Ω, ({x} : Set Ω)) = Set.univ := by
      ext x
      simp
    have h := measureReal_iUnion_fintype (μ := ρ) hsingle
      (fun x => measurableSet_singleton x)
    rw [hunion] at h
    simpa using h.symm
  have htotal : (∑ x : Ω, d x) = 0 := by
    dsimp [d]
    rw [Finset.sum_sub_distrib, hmass μ, hmass ν]
    ring
  have hpartitionSum :
      (∑ x ∈ P, d x) + (∑ x ∈ N, d x) = 0 := by
    calc
      _ = ∑ x ∈ P ∪ N, d x := by rw [Finset.sum_union hdis]
      _ = ∑ x : Ω, d x := by rw [hcover]
      _ = 0 := htotal
  have hPnonneg : 0 ≤ ∑ x ∈ P, d x :=
    Finset.sum_nonneg fun x hx => (Finset.mem_filter.mp hx).2
  have hPabs : (∑ x ∈ P, |d x|) = ∑ x ∈ P, d x := by
    apply Finset.sum_congr rfl
    intro x hx
    exact abs_of_nonneg (Finset.mem_filter.mp hx).2
  have hNabs : (∑ x ∈ N, |d x|) = ∑ x ∈ N, -d x := by
    apply Finset.sum_congr rfl
    intro x hx
    exact abs_of_neg (Finset.mem_filter.mp hx).2
  have habs : (∑ x : Ω, |d x|) = 2 * (∑ x ∈ P, d x) := by
    calc
      (∑ x : Ω, |d x|) =
          (∑ x ∈ P, |d x|) + (∑ x ∈ N, |d x|) := by
        rw [← hcover, Finset.sum_union hdis]
      _ = (∑ x ∈ P, d x) + (∑ x ∈ N, -d x) := by rw [hPabs, hNabs]
      _ = (∑ x ∈ P, d x) - (∑ x ∈ N, d x) := by
        rw [Finset.sum_neg_distrib]
        ring
      _ = 2 * (∑ x ∈ P, d x) := by linarith [hpartitionSum]
  have hμP : μ.real (P : Set Ω) = ∑ x ∈ P, μ.real {x} := by
    have hunion : (P : Set Ω) = ⋃ x ∈ P, ({x} : Set Ω) := by
      ext x
      simp
    have hsingle : Set.PairwiseDisjoint (P : Set Ω) (fun x : Ω => ({x} : Set Ω)) := by
      intro x hx y hy hxy
      apply Set.disjoint_left.mpr
      intro z hz hz'
      simp only [Set.mem_singleton_iff] at hz hz'
      exact hxy (hz.symm.trans hz')
    rw [hunion]
    exact measureReal_biUnion_finset hsingle
      (fun x hx => measurableSet_singleton x)
  have hνP : ν.real (P : Set Ω) = ∑ x ∈ P, ν.real {x} := by
    have hunion : (P : Set Ω) = ⋃ x ∈ P, ({x} : Set Ω) := by
      ext x
      simp
    have hsingle : Set.PairwiseDisjoint (P : Set Ω) (fun x : Ω => ({x} : Set Ω)) := by
      intro x hx y hy hxy
      apply Set.disjoint_left.mpr
      intro z hz hz'
      simp only [Set.mem_singleton_iff] at hz hz'
      exact hxy (hz.symm.trans hz')
    rw [hunion]
    exact measureReal_biUnion_finset hsingle
      (fun x hx => measurableSet_singleton x)
  have hPdiff : (∑ x ∈ P, d x) = μ.real (P : Set Ω) - ν.real (P : Set Ω) := by
    rw [hμP, hνP]
    dsimp [d]
    rw [Finset.sum_sub_distrib]
  have hPbound : (∑ x ∈ P, d x) ≤ T := by
    have h := hT (P : Set Ω)
    rw [← hPdiff, abs_of_nonneg hPnonneg] at h
    exact h
  unfold TiltedIsing.Impl.jointLimitTV
  rw [tsum_fintype]
  rw [show (fun x : Ω => |μ.real {x} - ν.real {x}|) = fun x => |d x| by
    funext x
    rfl, habs]
  nlinarith

/-- A bounded observable's expectation changes by at most twice its bound times the event-TV
distance on a finite discrete space. -/
theorem jointLimit_integral_sub_le_two_eventSup
    {Ω : Type*} [Fintype Ω] [Countable Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [DiscreteMeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω → ℝ) (B T : ℝ) (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ B)
    (hT : ∀ E : Set Ω, |μ.real E - ν.real E| ≤ T) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ 2 * B * T := by
  have htv := jointLimitTV_le_two_eventSup μ ν T hT
  calc
    _ ≤ B * TiltedIsing.Impl.jointLimitTV μ ν :=
      TiltedIsing.Impl.jointLimit_integral_sub_le_tv μ ν f hB hf
    _ ≤ B * (2 * T) := mul_le_mul_of_nonneg_left htv hB
    _ = 2 * B * T := by ring

/-- Event probabilities under a finite gas observable are the expectations of its event
indicators. -/
theorem finiteGasObservable_eventExpectation_eq_measure
    {G : ContourGasCarrier} {z : G.Carrier → NNReal} {L : Set G.Carrier}
    (π : ContourGas.Law z L)
    [Fintype (ContourGas.GasAllowedFamily (G := G) L)]
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (obs : Finset G.Carrier → Ω) (E : Set Ω) :
    ContourGas.expectation π (ContourGas.eventObservable
      (finiteGasObservableEvent obs E)) =
      (finiteGasObservablePMF π obs).toMeasure.real E := by
  classical
  let Efin : Finset Ω := Finset.univ.filter fun x => x ∈ E
  have hE : (Efin : Set Ω) = E := by
    ext x
    simp [Efin]
  have hdis : Set.PairwiseDisjoint (Efin : Set Ω) (fun x : Ω => ({x} : Set Ω)) := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro w hw hw'
    simp only [Set.mem_singleton_iff] at hw hw'
    exact hxy (hw.symm.trans hw')
  have hmeasure :
      (finiteGasObservablePMF π obs).toMeasure.real E =
        ∑ x ∈ Efin, (finiteGasObservablePMF π obs).toMeasure.real {x} := by
    have hUnion : (Efin : Set Ω) = ⋃ x ∈ Efin, ({x} : Set Ω) := by
      ext x
      simp
    rw [← hE, hUnion]
    exact measureReal_biUnion_finset
      (μ := (finiteGasObservablePMF π obs).toMeasure) hdis
      (fun x hx => measurableSet_singleton x)
      (fun x hx => by finiteness)
  have hpoint (F : ContourGas.GasAllowedFamily (G := G) L) :
      ContourGas.eventObservable (finiteGasObservableEvent obs E)
          F.val.val =
        ∑ x ∈ Efin, ContourGas.eventObservable
          (finiteGasObservableEvent obs {x}) F.val.val := by
    dsimp [ContourGas.eventObservable, finiteGasObservableEvent]
    by_cases h : obs F.val.val ∈ E
    · have hmem : obs F.val.val ∈ Efin := by simp [Efin, h]
      rw [Finset.sum_eq_single (obs F.val.val)]
      · simp [h]
      · intro y hy hne
        have hne' : obs F.val.val ≠ y := fun heq => hne heq.symm
        simp [hne']
      · intro hnot
        exact False.elim (hnot hmem)
    · simp [Efin, h]
  calc
    _ = ∑ F : ContourGas.GasAllowedFamily (G := G) L,
        ContourGas.probability π F *
          (∑ x ∈ Efin, ContourGas.eventObservable
            (finiteGasObservableEvent obs {x}) F.val.val) := by
      unfold ContourGas.expectation
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro F hF
      rw [hpoint F]
    _ = ∑ x ∈ Efin, ContourGas.expectation π
        (ContourGas.eventObservable (finiteGasObservableEvent obs {x})) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      unfold ContourGas.expectation
      rw [tsum_fintype]
    _ = ∑ x ∈ Efin, (finiteGasObservablePMF π obs).toMeasure.real {x} := by
      apply Finset.sum_congr rfl
      intro x hx
      symm
      exact finiteGasObservable_atom_eq_expectation π obs x
    _ = _ := hmeasure.symm

private theorem matchingMixing_gasAllowedFamilyFinite
    {G : ContourGasCarrier} (C : Finset G.Carrier) :
    Finite (ContourGas.GasAllowedFamily (G := G) (C : Set G.Carrier)) := by
  let enc : ContourGas.GasAllowedFamily (G := G) (C : Set G.Carrier) → C.powerset :=
    fun F => ⟨F.val.val, Finset.mem_powerset.mpr F.property⟩
  have henc : Function.Injective enc := by
    intro F H h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun X : C.powerset => X.val) h
  exact Finite.of_injective enc henc

/-- Event probabilities for the canonical gas on a finite family, with its finite sample
space supplied locally. -/
theorem finiteGasObservable_finiteLaw_eventExpectation_eq_measure
    {G : ContourGasCarrier} (z : G.Carrier → NNReal)
    (C : Finset G.Carrier) {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (obs : Finset G.Carrier → Ω) (E : Set Ω) :
    ContourGas.expectation (ContourGas.finiteLaw z C)
      (ContourGas.eventObservable (finiteGasObservableEvent obs E)) =
      (finiteGasObservablePMF (ContourGas.finiteLaw z C) obs).toMeasure.real E := by
  classical
  letI : Finite (ContourGas.GasAllowedFamily (G := G) (C : Set G.Carrier)) :=
    matchingMixing_gasAllowedFamilyFinite (G := G) (C := C)
  letI : Fintype (ContourGas.GasAllowedFamily (G := G) (C : Set G.Carrier)) :=
    Fintype.ofFinite _
  exact finiteGasObservable_eventExpectation_eq_measure
    (ContourGas.finiteLaw z C) obs E

/-- The switching event norm controls each event of the finite spin-window laws themselves. -/
theorem matchingSectorFiniteGasWindow_event_le
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (β : ℝ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (S T : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (E : Set (A → Bool)) :
    |(finiteGasObservablePMF
        (ContourGas.finiteLaw
          (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
            (contourSectorHeight n Θ₁ Θ₂ M))
          (contourBoltzmannActivity β) S)
        (contourWindowSpins reference A)).toMeasure.real E -
      (finiteGasObservablePMF
        (ContourGas.finiteLaw
          (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
            (contourSectorHeight n Θ₁ Θ₂ M))
          (contourBoltzmannActivity β) T)
        (contourWindowSpins reference A)).toMeasure.real E| ≤
      contourWindowTV
        (ContourGas.finiteLaw
          (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
            (contourSectorHeight n Θ₁ Θ₂ M))
          (contourBoltzmannActivity β) S)
        (ContourGas.finiteLaw
          (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
            (contourSectorHeight n Θ₁ Θ₂ M))
          (contourBoltzmannActivity β) T)
        reference A := by
  classical
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := contourBoltzmannActivity β
  let π := ContourGas.finiteLaw (G := G) z S
  let ρ := ContourGas.finiteLaw (G := G) z T
  change |(finiteGasObservablePMF π (contourWindowSpins reference A)).toMeasure.real E -
    (finiteGasObservablePMF ρ (contourWindowSpins reference A)).toMeasure.real E| ≤
      contourWindowTV π ρ reference A
  have hπ : ContourGas.expectation π (ContourGas.eventObservable
      (finiteGasObservableEvent (contourWindowSpins reference A) E)) =
      (finiteGasObservablePMF π (contourWindowSpins reference A)).toMeasure.real E :=
    finiteGasObservable_finiteLaw_eventExpectation_eq_measure
      (G := G) z S (contourWindowSpins reference A) E
  have hρ : ContourGas.expectation ρ (ContourGas.eventObservable
      (finiteGasObservableEvent (contourWindowSpins reference A) E)) =
      (finiteGasObservablePMF ρ (contourWindowSpins reference A)).toMeasure.real E :=
    finiteGasObservable_finiteLaw_eventExpectation_eq_measure
      (G := G) z T (contourWindowSpins reference A) E
  rw [← hπ, ← hρ]
  exact matchingSectorContourWindowTV_event_le π ρ reference A E

/-- The event switching estimate gives full `ℓ¹` distance with factor two and no dependence on
the number of spin configurations in the window. -/
theorem matchingSectorFiniteGasWindow_jointLimitTV_le
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (β : ℝ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (S T : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
    let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)
    let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := contourBoltzmannActivity β
    let π := ContourGas.finiteLaw (G := G) z S
    let ρ := ContourGas.finiteLaw (G := G) z T
    jointLimitTV
      (finiteGasObservablePMF π (contourWindowSpins reference A)).toMeasure
      (finiteGasObservablePMF ρ (contourWindowSpins reference A)).toMeasure ≤
        2 * contourWindowTV π ρ reference A := by
  classical
  dsimp
  apply jointLimitTV_le_two_eventSup
  intro E
  exact matchingSectorFiniteGasWindow_event_le n Θ₁ Θ₂ M β reference A S T E

/- Statement — `jointLimit_integral_sub_le_two_eventSup`.

Verbatim Lean statement:

```lean
theorem jointLimit_integral_sub_le_two_eventSup
    {Ω : Type*} [Fintype Ω] [Countable Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [DiscreteMeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω → ℝ) (B T : ℝ) (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ B)
    (hT : ∀ E : Set Ω, |μ.real E - ν.real E| ≤ T) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ 2 * B * T
```

- `B` bounds the observable uniformly.
- `T` bounds all event-probability differences.
- The expectation error is independent of the cardinality of `Ω`.
-/

/- Statement — `jointLimitTV_le_two_eventSup`.

Verbatim Lean statement:

```lean
theorem jointLimitTV_le_two_eventSup
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : ℝ)
    (hT : ∀ E : Set Ω, |μ.real E - ν.real E| ≤ T) :
    TiltedIsing.Impl.jointLimitTV μ ν ≤ 2 * T
```

- The state space `Ω` is the finite spin-window configuration space.
- `μ` and `ν` are probability laws on that space.
- `hT` bounds the difference on every event, hence in particular on the positive part of the
  signed atom differences.
- The conclusion is the full `ℓ¹` total-variation bound with factor `2`.
-/

end TiltedIsing.Impl.Ising
end
