-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelConcreteLimit
public import TiltedIsing.Impl.Ising.ContourKernelPathSeries
public import TiltedIsing.Impl.Ising.IsingContourKernelPathWeightNode

import Mathlib.Tactic

/-! # Finite contour-coordinate windows in the height exhaustion

The contour configuration in a finite coordinate window is the indicator of which contour
types occur in the sampled compatible family (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

namespace TiltedIsing.Impl.Ising

/-- The contour-indicator pattern of a finite gas family on a finite set of contour types. -/
@[expose] def contourFamilyIndicatorWindow {α : Type*}
    (A : Finset α) (F : Finset α) : A → Bool :=
  fun γ => decide (γ.val ∈ F)

/-- Push a contour-gas law to the indicators of a finite set of contour types. -/
@[expose] def contourGasIndicatorWindowPMF {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {S : Set G.Carrier}
    (π : Law z S) (A : Finset G.Carrier) : PMF (A → Bool) :=
  finiteGasObservablePMF π (contourFamilyIndicatorWindow A)

/-- The finite cutoff contour-window law on the matching cylinder. -/
@[expose] def matchingSectorCutoffContourWindowPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) : PMF (A → Bool) := by
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := contourBoltzmannActivity β
  exact contourGasIndicatorWindowPMF
    (ContourGas.finiteLaw (G := G) z
      (matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference)) A

/-- Convert a finite contour-window PMF to its probability measure. -/
@[expose] def matchingSectorCutoffContourWindowMeasure
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) : Measure (A → Bool) :=
  (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure

instance matchingSectorCutoffContourWindowMeasure_probability
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
    IsProbabilityMeasure
      (matchingSectorCutoffContourWindowMeasure β n Θ₁ Θ₂ M m reference A) := by
  classical
  letI : Fintype A := Fintype.ofFinite _
  letI : MeasurableSpace (A → Bool) := MeasurableSpace.pi
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let Sfin := matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference
  let S : Set (MatchingSectorContour n Θ₁ Θ₂ M) := Sfin
  let f : GasAllowedFamily (G := G) S → Sfin.powerset := fun F =>
    ⟨F.val.val, Finset.mem_powerset.mpr (by
      intro γ hγ
      exact F.property hγ)⟩
  have hf : Function.Injective f := by
    intro F H he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun X : Sfin.powerset => X.val) he
  letI : Finite (GasAllowedFamily (G := G) S) := Finite.of_injective f hf
  letI : Fintype (GasAllowedFamily (G := G) S) := Fintype.ofFinite _
  unfold matchingSectorCutoffContourWindowMeasure matchingSectorCutoffContourWindowPMF
    contourGasIndicatorWindowPMF
  exact PMF.toMeasure.isProbabilityMeasure _

/-- Every contour has at least one cube in its zero-end filling. -/
theorem contour_filling_support_nonempty {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : CubeClass L → ℝ} (γ : Contour L height) :
    ∃ v, filling γ v = true := by
  obtain ⟨q, hq⟩ := γ.property.1
  let x := Classical.choose (QuotientAddGroup.mk_surjective q.1)
  have hx : QuotientAddGroup.mk x = q.1 :=
    Classical.choose_spec (QuotientAddGroup.mk_surjective q.1)
  let b : Bond := (x, q.2)
  have hb : MatchingCylinder.project L b = q := by
    cases q
    simp [MatchingCylinder.project, b, x, hx]
  have hdis : filling γ (QuotientAddGroup.mk x) ≠
      filling γ (QuotientAddGroup.mk (x + TiltedIsing.unitVec q.2)) := by
    apply (filling_spec γ).2 b |>.2
    simpa [hb] using hq
  by_cases hfirst : filling γ (QuotientAddGroup.mk x) = true
  · exact ⟨QuotientAddGroup.mk x, hfirst⟩
  · have hfirst' : filling γ (QuotientAddGroup.mk x) = false := by
      cases h : filling γ (QuotientAddGroup.mk x) <;> simp_all
    have hsecond : filling γ (QuotientAddGroup.mk (x + TiltedIsing.unitVec q.2)) = true := by
      cases h : filling γ (QuotientAddGroup.mk (x + TiltedIsing.unitVec q.2)) with
      | false => exact False.elim (hdis (by rw [hfirst', h]))
      | true => rfl
    exact ⟨QuotientAddGroup.mk (x + TiltedIsing.unitVec q.2), hsecond⟩

/-- Choose one filled cube for each contour in a finite coordinate set. -/
@[expose] def contourWindowRootCubes {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : CubeClass L → ℝ} (A : Finset (Contour L height)) :
    Finset (CubeClass L) :=
  A.image fun γ => Classical.choose (contour_filling_support_nonempty γ)

/-- Every queried contour is among the contour types rooted at the selected cubes. -/
theorem contour_mem_windowTypes_rootCubes {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : CubeClass L → ℝ} (A : Finset (Contour L height)) {γ : Contour L height}
    (hγ : γ ∈ A) : γ ∈ contourWindowTypes (contourWindowRootCubes A) := by
  refine ⟨Classical.choose (contour_filling_support_nonempty γ), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨γ, hγ, rfl⟩
  · exact Classical.choose_spec (contour_filling_support_nonempty γ)

theorem contourWindowDistanceWithin_triangle
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    {P : PeriodicHoneycombMatching L}
    {x y z : MatchingCylinderCube P} {r s : ℕ}
    (hxy : matchingCylinderDistanceWithin x y r)
    (hyz : matchingCylinderDistanceWithin y z s) :
    matchingCylinderDistanceWithin x z (r + s) := by
  rcases hxy with ⟨d, hd, hdx, hdy, hdz⟩
  rcases hyz with ⟨e, he, hex, hey, hez⟩
  refine ⟨d + e, ?_, ?_, ?_, ?_⟩
  · calc
      QuotientAddGroup.mk (d + e) = QuotientAddGroup.mk d + QuotientAddGroup.mk e :=
        by rw [QuotientAddGroup.mk_add]
      _ = (x - y) + (y - z) := by rw [hd, he]
      _ = x - z := by abel
  · change |d.1 + e.1| ≤ ((r + s : ℕ) : ℤ)
    calc
      |d.1 + e.1| ≤ |d.1| + |e.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hdx hex
      _ = ((r + s : ℕ) : ℤ) := by simp
  · change |d.2.1 + e.2.1| ≤ ((r + s : ℕ) : ℤ)
    calc
      |d.2.1 + e.2.1| ≤ |d.2.1| + |e.2.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hdy hey
      _ = ((r + s : ℕ) : ℤ) := by simp
  · change |d.2.2 + e.2.2| ≤ ((r + s : ℕ) : ℤ)
    calc
      |d.2.2 + e.2.2| ≤ |d.2.2| + |e.2.2| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hdz hez
      _ = ((r + s : ℕ) : ℤ) := by simp

/-- A finite set of contour coordinates is contained in a finite local contour family around
one chosen filled cube per contour. The radius is the maximum of the source filling-diameter
bounds (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorContourFinset_subset_localContours
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
    (A : Set (MatchingSectorContour n Θ₁ Θ₂ M)) ⊆
      matchingSectorLocalContours n Θ₁ Θ₂ M (contourWindowRootCubes A)
        (A.sup fun γ => 12 * mass γ + 1) := by
  classical
  intro γ hγ x hx
  obtain ⟨y, hy, hxy⟩ := hx
  let v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) :=
    Classical.choose (contour_filling_support_nonempty γ)
  have hv : filling γ v = true :=
    Classical.choose_spec (contour_filling_support_nonempty γ)
  have hvRegion : v ∈ matchingCylinderContourRegion
      (matchingSectorGeometricContour n Θ₁ Θ₂ M γ) := Or.inl hv
  have hdiam := matchingCylinderContourRegion_diameter n Θ₁ Θ₂ M
    (matchingSectorGeometricContour n Θ₁ Θ₂ M γ) y hy v hvRegion
  have hdiam' : matchingCylinderDistanceWithin y v (12 * mass γ) := by
    simpa only [matchingSectorGeometricContour_size] using hdiam
  have hdist := contourWindowDistanceWithin_triangle hxy hdiam'
  have hrad : 12 * mass γ + 1 ≤ A.sup (fun δ => 12 * mass δ + 1) :=
    Finset.le_sup (f := fun δ => 12 * mass δ + 1) hγ
  have hrad' : 1 + 12 * mass γ ≤ A.sup (fun δ => 12 * mass δ + 1) := by omega
  have hradInt : ((1 + 12 * mass γ : ℕ) : ℤ) ≤
      ((A.sup (fun δ => 12 * mass δ + 1) : ℕ) : ℤ) := by exact_mod_cast hrad'
  rcases hdist with ⟨d, hd, hx, hy, hz⟩
  have hdist' : matchingCylinderDistanceWithin x v
      (A.sup fun δ => 12 * mass δ + 1) :=
    ⟨d, hd, hx.trans hradInt, hy.trans hradInt, hz.trans hradInt⟩
  refine ⟨v, ?_, hdist'⟩
  exact Finset.mem_image.mpr ⟨γ, hγ, rfl⟩

/-- An indicator event on a finite contour-coordinate set depends only on those contour types. -/
theorem contourIndicatorEvent_observableOn {G : ContourGasCarrier}
    (A : Finset G.Carrier) (η : A → Bool) :
    ContourGas.ObservableOn (A : Set G.Carrier)
      (ContourGas.eventObservable
        {X : Finset G.Carrier | contourFamilyIndicatorWindow A X = η}) := by
  intro X Y hXY
  have hindicator : contourFamilyIndicatorWindow A X = contourFamilyIndicatorWindow A Y := by
    funext γ
    have hmem : γ.val ∈ X ↔ γ.val ∈ Y := by
      have h := congrArg (fun U : Set G.Carrier => γ.val ∈ U) hXY
      simpa [Set.mem_inter_iff, γ.property] using h
    simp only [contourFamilyIndicatorWindow]
    by_cases hx : γ.val ∈ X <;> by_cases hy : γ.val ∈ Y <;> simp_all
  simp [ContourGas.eventObservable, hindicator]

/-- Switching bounds a finite contour-coordinate atom by the probability of a removed
component reaching one of the queried contour types. -/
theorem contourIndicatorEvent_difference_le_removedComponent
    {G : ContourGasCarrier} {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (hML : M ⊆ L) (π : Law z L) (ρ : Law z M)
    (A : Finset G.Carrier) (η : A → Bool) :
    |expectation π (eventObservable
        {X : Finset G.Carrier | contourFamilyIndicatorWindow A X = η}) -
      expectation ρ (eventObservable
        {X : Finset G.Carrier | contourFamilyIndicatorWindow A X = η})| ≤
      ∑' p : GasAllowedPair (G := G) L M,
        if removedComponentEvent L M (A : Set G.Carrier) p then pairProbability π ρ p else 0 := by
  have h := eventDifference_le_exceptionalProbability π ρ (A : Set G.Carrier)
    {X : Finset G.Carrier | contourFamilyIndicatorWindow A X = η}
    (contourIndicatorEvent_observableOn A η)
  have hsum :
      (∑' p : GasAllowedPair (G := G) L M,
        if gasSwitchExceptional (G := G) (A : Set G.Carrier) p then
          pairProbability π ρ p else 0) =
      ∑' p : GasAllowedPair (G := G) L M,
        if removedComponentEvent L M (A : Set G.Carrier) p then
          pairProbability π ρ p else 0 := by
    apply tsum_congr
    intro p
    rw [← exceptional_iff_removedComponent hML (A : Set G.Carrier) p]
  exact h.trans_eq hsum

/-- Total-variation distance between the finite contour-indicator laws. -/
@[expose] def contourGasIndicatorWindowTV {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {S T : Set G.Carrier}
    (π : Law z S) (ρ : Law z T) (A : Finset G.Carrier) : ℝ := by
  classical
  exact jointLimitTV (contourGasIndicatorWindowPMF π A).toMeasure
    (contourGasIndicatorWindowPMF ρ A).toMeasure

/-- The full finite-state contour-coordinate distance is bounded by the number of states times
the largest removed-component event probability. -/
theorem contourGasIndicatorWindowTV_le_removedComponent
    {G : ContourGasCarrier} {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (hML : M ⊆ L) (π : Law z L) (ρ : Law z M) (A : Finset G.Carrier) :
    contourGasIndicatorWindowTV π ρ A ≤
      (Fintype.card (A → Bool) : ℝ) *
        ∑' p : GasAllowedPair (G := G) L M,
          if removedComponentEvent L M (A : Set G.Carrier) p then
            pairProbability π ρ p else 0 := by
  classical
  have hAtom (η : A → Bool) :
      |(contourGasIndicatorWindowPMF π A).toMeasure.real {η} -
        (contourGasIndicatorWindowPMF ρ A).toMeasure.real {η}| ≤
        ∑' p : GasAllowedPair (G := G) L M,
          if removedComponentEvent L M (A : Set G.Carrier) p then
            pairProbability π ρ p else 0 := by
    change |(finiteGasObservablePMF π (contourFamilyIndicatorWindow A)).toMeasure.real {η} -
      (finiteGasObservablePMF ρ (contourFamilyIndicatorWindow A)).toMeasure.real {η}| ≤ _
    rw [finiteGasObservable_atom_eq_expectation π (contourFamilyIndicatorWindow A) η,
      finiteGasObservable_atom_eq_expectation ρ (contourFamilyIndicatorWindow A) η]
    exact contourIndicatorEvent_difference_le_removedComponent hML π ρ A η
  unfold contourGasIndicatorWindowTV jointLimitTV
  rw [tsum_fintype]
  let E : ℝ := ∑' p : GasAllowedPair (G := G) L M,
    if removedComponentEvent L M (A : Set G.Carrier) p then
      pairProbability π ρ p else 0
  have hsum : (∑ _η : A → Bool, E) = (Fintype.card (A → Bool) : ℝ) * E := by
    simp [E]
  change (∑ η : A → Bool,
        |(contourGasIndicatorWindowPMF π A).toMeasure.real {η} -
          (contourGasIndicatorWindowPMF ρ A).toMeasure.real {η}|) ≤
      (Fintype.card (A → Bool) : ℝ) * E
  exact (Finset.sum_le_sum fun η hη => hAtom η).trans_eq hsum

/-- An indicator on A is observable on any larger root set R. -/
theorem contourIndicatorEvent_observableOn_of_root_cover {G : ContourGasCarrier}
    (A : Finset G.Carrier) (R : Set G.Carrier)
    (hAR : (A : Set G.Carrier) ⊆ R) (η : A → Bool) :
    ContourGas.ObservableOn R
      (ContourGas.eventObservable
        {X : Finset G.Carrier | contourFamilyIndicatorWindow A X = η}) := by
  intro X Y hXY
  have hindicator : contourFamilyIndicatorWindow A X = contourFamilyIndicatorWindow A Y := by
    funext γ
    have hγR : γ.val ∈ R := hAR γ.property
    have hmem : γ.val ∈ X ↔ γ.val ∈ Y := by
      have h := congrArg (fun U : Set G.Carrier => γ.val ∈ U) hXY
      simpa [Set.mem_inter_iff, hγR] using h
    simp only [contourFamilyIndicatorWindow]
    by_cases hx : γ.val ∈ X <;> by_cases hy : γ.val ∈ Y <;> simp_all
  simp [ContourGas.eventObservable, hindicator]

/-- The contour-indicator atom estimate with a possibly larger root set. -/
theorem contourIndicatorEvent_difference_le_removedComponent_of_root_cover
    {G : ContourGasCarrier} {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (hML : M ⊆ L) (π : Law z L) (ρ : Law z M)
    (A : Finset G.Carrier) (R : Set G.Carrier)
    (hAR : (A : Set G.Carrier) ⊆ R) (η : A → Bool) :
    |expectation π (eventObservable
        {X : Finset G.Carrier | contourFamilyIndicatorWindow A X = η}) -
      expectation ρ (eventObservable
        {X : Finset G.Carrier | contourFamilyIndicatorWindow A X = η})| ≤
      ∑' p : GasAllowedPair (G := G) L M,
        if removedComponentEvent L M R p then pairProbability π ρ p else 0 := by
  have h := eventDifference_le_exceptionalProbability π ρ R
    {X : Finset G.Carrier | contourFamilyIndicatorWindow A X = η}
    (contourIndicatorEvent_observableOn_of_root_cover A R hAR η)
  have hsum :
      (∑' p : GasAllowedPair (G := G) L M,
        if gasSwitchExceptional (G := G) R p then pairProbability π ρ p else 0) =
      ∑' p : GasAllowedPair (G := G) L M,
        if removedComponentEvent L M R p then pairProbability π ρ p else 0 := by
    apply tsum_congr
    intro p
    rw [← exceptional_iff_removedComponent hML R p]
  exact h.trans_eq hsum

/-- The finite contour-coordinate TV estimate rooted at an arbitrary set containing the queried
types (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem contourGasIndicatorWindowTV_le_root_cover
    {G : ContourGasCarrier} {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (hML : M ⊆ L) (π : Law z L) (ρ : Law z M)
    (A : Finset G.Carrier) (R : Set G.Carrier)
    (hAR : (A : Set G.Carrier) ⊆ R) :
    contourGasIndicatorWindowTV π ρ A ≤
      (Fintype.card (A → Bool) : ℝ) *
        ∑' p : GasAllowedPair (G := G) L M,
          if removedComponentEvent L M R p then pairProbability π ρ p else 0 := by
  classical
  have hAtom (η : A → Bool) :
      |(contourGasIndicatorWindowPMF π A).toMeasure.real {η} -
        (contourGasIndicatorWindowPMF ρ A).toMeasure.real {η}| ≤
        ∑' p : GasAllowedPair (G := G) L M,
          if removedComponentEvent L M R p then pairProbability π ρ p else 0 := by
    change |(finiteGasObservablePMF π (contourFamilyIndicatorWindow A)).toMeasure.real {η} -
      (finiteGasObservablePMF ρ (contourFamilyIndicatorWindow A)).toMeasure.real {η}| ≤ _
    rw [finiteGasObservable_atom_eq_expectation π (contourFamilyIndicatorWindow A) η,
      finiteGasObservable_atom_eq_expectation ρ (contourFamilyIndicatorWindow A) η]
    exact contourIndicatorEvent_difference_le_removedComponent_of_root_cover
      hML π ρ A R hAR η
  unfold contourGasIndicatorWindowTV jointLimitTV
  rw [tsum_fintype]
  let E : ℝ := ∑' p : GasAllowedPair (G := G) L M,
    if removedComponentEvent L M R p then pairProbability π ρ p else 0
  have hsum : (∑ _η : A → Bool, E) = (Fintype.card (A → Bool) : ℝ) * E := by
    simp [E]
  change (∑ η : A → Bool,
      |(contourGasIndicatorWindowPMF π A).toMeasure.real {η} -
        (contourGasIndicatorWindowPMF ρ A).toMeasure.real {η}|) ≤
    (Fintype.card (A → Bool) : ℝ) * E
  exact (Finset.sum_le_sum fun η hη => hAtom η).trans_eq hsum

/-- The atom probabilities of the contour-window law are the gas probabilities of the
corresponding indicator event. -/
theorem contourGasIndicatorWindowPMF_apply {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {S : Set G.Carrier}
    (π : Law z S) (A : Finset G.Carrier) (η : A → Bool) :
    (contourGasIndicatorWindowPMF π A).toMeasure.real {η} =
      expectation π (eventObservable
        (finiteGasObservableEvent (contourFamilyIndicatorWindow A) {η})) := by
  exact finiteGasObservable_atom_eq_expectation π (contourFamilyIndicatorWindow A) η

/- Statement — `contourGasIndicatorWindowPMF_apply`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem contourGasIndicatorWindowPMF_apply {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {S : Set G.Carrier}
    (π : Law z S) (A : Finset G.Carrier) (η : A → Bool) :
    (contourGasIndicatorWindowPMF π A).toMeasure.real {η} =
      expectation π (eventObservable
        (finiteGasObservableEvent (contourFamilyIndicatorWindow A) {η}))
```

- `A` is the finite list of contour types being observed.
- The event is that the contour indicators on `A` equal `η`.
- Its expectation is exactly the singleton mass of the mapped contour-window law. -/

end TiltedIsing.Impl.Ising
end
