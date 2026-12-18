-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelLocalContoursLimit
public import TiltedIsing.Impl.Ising.ContourKernelConcreteLimit

import Mathlib.Tactic

/-! # Filling tails under the limiting contour field

The finite filling-activity estimate transfers to finite contour windows of the local limit
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

namespace TiltedIsing.Impl.Ising

/-- The matching-cylinder filling budget, transferred to the support-based contour carrier. -/
theorem matchingSectorFillingTailActivity_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (β : ℝ), 1000000 ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) (k : ℕ),
          (∑' γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M //
              MatchingCylinder.filling γ v = true ∧
                k < MatchingCylinder.mass γ},
            (contourBoltzmannActivity β γ.val : ENNReal)) ≤
              ENNReal.ofReal (C * Real.exp (-c * (k : ℝ) * β)) := by
  obtain ⟨C, c, hC, hc, htail⟩ := matchingCylinderFillingTail_activity_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M v k
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let E := matchingCylinderContourEquiv n Θ₁ Θ₂ M
  let vC : MatchingCylinderCube P := by
    simpa [MatchingCylinderCube, P, contourSectorLattice] using v
  have hvC : vC = v := by rfl
  let S : Set (MatchingSectorContour n Θ₁ Θ₂ M) :=
    {γ | MatchingCylinder.filling γ v = true ∧ k < MatchingCylinder.mass γ}
  let T : Set (MatchingCylinderContour P) :=
    {δ | δ.filling vC = true ∧ k < matchingCylinderContourSize δ}
  let e : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ S} ≃ T := {
    toFun := fun γ => ⟨E γ.1, by
      rcases γ.2 with ⟨hfill, hmass⟩
      constructor
      · change MatchingCylinder.filling γ.1 vC = true
        rw [hvC]
        exact hfill
      · change k < matchingCylinderContourSize
          (matchingSectorGeometricContour n Θ₁ Θ₂ M γ.1)
        rw [matchingSectorGeometricContour_size]
        exact hmass⟩
    invFun := fun δ => ⟨E.symm δ.1, by
      rcases δ.2 with ⟨hfill, hmass⟩
      constructor
      · change MatchingCylinder.filling
          (matchingCylinderSupportContour n Θ₁ Θ₂ M δ.1) v = true
        rw [matchingCylinderSupportContour_filling]
        rw [← hvC]
        exact hfill
      · change k < MatchingCylinder.mass
          (matchingCylinderSupportContour n Θ₁ Θ₂ M δ.1)
        rw [matchingCylinderSupportContour_mass]
        exact hmass⟩
    left_inv := by intro γ; apply Subtype.ext; exact E.left_inv γ.1
    right_inv := by intro δ; apply Subtype.ext; exact E.right_inv δ.1 }
  have hactivity (γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ S}) :
      (contourBoltzmannActivity β γ.1 : ENNReal) =
        ENNReal.ofReal (matchingCylinderContourActivity β (E γ.1)) := by
    have hreal : activity β γ.1 = matchingCylinderContourActivity β (E γ.1) := by
      calc
        activity β γ.1 = activity β (E.symm (E γ.1)) :=
          congrArg (activity β) (E.left_inv γ.1).symm
        _ = matchingCylinderContourActivity β (E γ.1) :=
          matchingCylinderSupportContour_activity n Θ₁ Θ₂ M β (E γ.1)
    rw [ENNReal.coe_nnreal_eq]
    change ENNReal.ofReal (activity β γ.1) = _
    exact congrArg ENNReal.ofReal hreal
  let V : Set (MatchingCylinderContour P) := {δ | δ.filling vC = true}
  have hsub : T ⊆ V := by
    intro δ hδ
    exact hδ.1
  have hsum :
      (∑' γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ S},
        (contourBoltzmannActivity β γ.1 : ENNReal)) ≤
        ∑' δ : V, if k < matchingCylinderContourSize δ.1 then
          ENNReal.ofReal (matchingCylinderContourActivity β δ.1) else 0 := by
    calc
      _ = ∑' γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ S},
          ENNReal.ofReal (matchingCylinderContourActivity β (E γ.1)) := by
        apply tsum_congr
        intro γ
        exact hactivity γ
      _ = ∑' δ : T, ENNReal.ofReal (matchingCylinderContourActivity β δ.1) := by
        exact e.tsum_eq fun δ => ENNReal.ofReal (matchingCylinderContourActivity β δ.1)
      _ = ∑' δ : T, if k < matchingCylinderContourSize δ.1 then
          ENNReal.ofReal (matchingCylinderContourActivity β δ.1) else 0 := by
        apply tsum_congr
        intro δ
        simp [T, δ.2.2]
      _ ≤ ∑' δ : V, if k < matchingCylinderContourSize δ.1 then
          ENNReal.ofReal (matchingCylinderContourActivity β δ.1) else 0 :=
        ENNReal.tsum_mono_subtype (fun δ : MatchingCylinderContour P =>
          if k < matchingCylinderContourSize δ then
            ENNReal.ofReal (matchingCylinderContourActivity β δ) else 0) hsub
  have htail' := htail n Θ₁ Θ₂ M β hβ vC k
  change (∑' δ : V, if k < matchingCylinderContourSize δ.1 then
      ENNReal.ofReal (matchingCylinderContourActivity β δ.1) else 0) ≤ _ at htail'
  exact hsum.trans htail'

/-- Total variation bounds the probability difference of any event in a finite state space. -/
theorem jointLimitTV_finiteEvent_le
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : Set X) :
    |μ.real E - ν.real E| ≤ jointLimitTV μ ν := by
  classical
  let F : Finset X := Finset.univ.filter fun x => x ∈ E
  have hsum (ρ : Measure X) [IsProbabilityMeasure ρ] :
      ρ.real E = ∑ x ∈ F, ρ.real {x} := by
    have hE : E = ⋃ x ∈ F, ({x} : Set X) := by
      ext x
      simp [F]
    rw [hE]
    simpa using (MeasureTheory.measureReal_biUnion_finset
      (μ := ρ) (s := F) (f := fun x => ({x} : Set X))
      (by
        intro x hx y hy hxy
        exact Set.disjoint_singleton.mpr hxy)
      (by
        intro x hx
        exact measurableSet_singleton x))
  rw [hsum μ, hsum ν, ← Finset.sum_sub_distrib]
  calc
    |∑ x ∈ F, (μ.real {x} - ν.real {x})| ≤
        ∑ x ∈ F, |μ.real {x} - ν.real {x}| := by
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑' x : X, |μ.real {x} - ν.real {x}| := by
      let f : X → ℝ := fun x => |μ.real {x} - ν.real {x}|
      have hmu : HasSum (fun x : X => μ.real {x}) 1 := by
        have h := ENNReal.hasSum_toReal μ.toPMF.tsum_coe_ne_top
        rw [← ENNReal.tsum_toReal_eq (fun x => μ.toPMF.apply_ne_top x),
          μ.toPMF.tsum_coe] at h
        simpa [Measure.real, Measure.toPMF_apply] using h
      have hnu : HasSum (fun x : X => ν.real {x}) 1 := by
        have h := ENNReal.hasSum_toReal ν.toPMF.tsum_coe_ne_top
        rw [← ENNReal.tsum_toReal_eq (fun x => ν.toPMF.apply_ne_top x),
          ν.toPMF.tsum_coe] at h
        simpa [Measure.real, Measure.toPMF_apply] using h
      have hf : Summable f := ((hmu.summable.sub hnu.summable).abs)
      exact hf.sum_le_tsum F (fun x hx => abs_nonneg _)
    _ = jointLimitTV μ ν := by rfl

/-- A uniform bound on a finite-state event passes to a total-variation limit
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem jointLimitTV_limit_event_le
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : ℕ → Measure α) (ν : Measure α)
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (hTV : Tendsto (fun n => jointLimitTV (μ n) ν) atTop (𝓝 0))
    (E : Set α) (B : ℝ) (hbound : ∀ n, (μ n).real E ≤ B) :
    ν.real E ≤ B := by
  have hconv : Tendsto (fun n => (μ n).real E) atTop (𝓝 (ν.real E)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hTV ε hε] with n hn
    have h := jointLimitTV_finiteEvent_le (μ n) ν E
    have hnonneg : 0 ≤ jointLimitTV (μ n) ν := by
      unfold jointLimitTV
      exact tsum_nonneg fun _ => abs_nonneg _
    have hn' : jointLimitTV (μ n) ν < ε := by
      simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hn
    rw [Real.dist_eq]
    exact lt_of_le_of_lt h hn'
  exact le_of_tendsto_of_tendsto' hconv tendsto_const_nhds hbound

/- Statement — `jointLimitTV_limit_event_le`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem jointLimitTV_limit_event_le
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : ℕ → Measure α) (ν : Measure α)
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (hTV : Tendsto (fun n => jointLimitTV (μ n) ν) atTop (𝓝 0))
    (E : Set α) (B : ℝ) (hbound : ∀ n, (μ n).real E ≤ B) :
    ν.real E ≤ B
```

- Probability laws: `μ`, `ν`, and their probability instances.
- Total-variation convergence: `hTV`.
- Event and uniform bound: `E`, `B`, and `hbound`.
- Conclusion: the limit event probability is at most `B`. -/

/-- A finite gas contour window assigns an event probability equal to the corresponding gas
family event mass. -/
theorem contourGasIndicatorWindowPMF_eventMass {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {S : Set G.Carrier}
    (π : Law z S) (A : Finset G.Carrier) (P : G.Carrier → Prop) :
    letI : Fintype A := Fintype.ofFinite _
    letI : MeasurableSpace (A → Bool) := MeasurableSpace.pi
    letI : MeasurableSpace (GasAllowedFamily (G := G) S) := ⊤
    letI : MeasurableSingletonClass (GasAllowedFamily (G := G) S) := inferInstance
    (hf : Measurable (fun F : GasAllowedFamily (G := G) S =>
      contourFamilyIndicatorWindow A F.val.val)) →
    (contourGasIndicatorWindowPMF π A).toMeasure
      {η | ∃ γ : A, P γ.val ∧ η γ = true} =
        contourFamilyEventMass π (fun F => ∃ γ ∈ A, P γ ∧ γ ∈ F.val.val) := by
  classical
  letI : Fintype A := Fintype.ofFinite _
  letI : MeasurableSpace (A → Bool) := MeasurableSpace.pi
  letI : MeasurableSpace (GasAllowedFamily (G := G) S) := ⊤
  letI : MeasurableSingletonClass (GasAllowedFamily (G := G) S) := inferInstance
  intro hmeas
  let E : Set (A → Bool) := {η | ∃ γ : A, P γ.val ∧ η γ = true}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  rw [contourGasIndicatorWindowPMF, finiteGasObservablePMF,
    PMF.toMeasure_map_apply (p := lawPMF π) (f := fun F : GasAllowedFamily (G := G) S =>
      contourFamilyIndicatorWindow A F.val.val) (s := E) hmeas hE]
  have hpre : (fun F : GasAllowedFamily (G := G) S =>
      contourFamilyIndicatorWindow A F.val.val) ⁻¹' E =
      {F | ∃ γ ∈ A, P γ ∧ γ ∈ F.val.val} := by
    ext F
    constructor
    · rintro ⟨γ, hP, hγF⟩
      exact ⟨γ.val, γ.property, hP, by
        simpa [contourFamilyIndicatorWindow] using hγF⟩
    · rintro ⟨γ, hγA, hP, hγF⟩
      exact ⟨⟨γ, hγA⟩, hP, by
        simpa [contourFamilyIndicatorWindow] using hγF⟩
  rw [hpre, PMF.toMeasure_apply (lawPMF π) (by simp)]
  unfold contourFamilyEventMass
  simp [Set.indicator, Set.mem_setOf_eq]

/-- The probability that a finite window contains a contour filling a fixed cube with mass
greater than `k` is bounded by the sum of its activities. -/
theorem contourGasIndicatorWindow_largeFilling_le_activitySum
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (β : ℝ) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) (k : ℕ) :
    let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)
    let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := contourBoltzmannActivity β
    let π := ContourGas.finiteLaw (G := G) z
      (matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference)
    (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
      {η | ∃ γ : A, (MatchingCylinder.filling γ.val v = true ∧
        k < MatchingCylinder.mass γ.val) ∧ η γ = true} ≤
      ∑' γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M //
        γ ∈ A ∧ MatchingCylinder.filling γ v = true ∧ k < MatchingCylinder.mass γ},
        (contourBoltzmannActivity β γ.val : ENNReal) := by
  classical
  change (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
      {η | ∃ γ : A,
        (MatchingCylinder.filling γ.val v = true ∧
          k < MatchingCylinder.mass γ.val) ∧ η γ = true} ≤
    ∑' γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M //
        γ ∈ A ∧ MatchingCylinder.filling γ v = true ∧
          k < MatchingCylinder.mass γ},
      (contourBoltzmannActivity β γ.val : ENNReal)
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := contourBoltzmannActivity β
  let S := matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference
  let π := ContourGas.finiteLaw (G := G) z S
  let Q : MatchingSectorContour n Θ₁ Θ₂ M → Prop := fun γ =>
    MatchingCylinder.filling γ v = true ∧ k < MatchingCylinder.mass γ
  let U := matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference
  let f : GasAllowedFamily (G := G) (U : Set (MatchingSectorContour n Θ₁ Θ₂ M)) →
      U.powerset := fun F => ⟨F.val.val, Finset.mem_powerset.mpr F.property⟩
  have hf : Function.Injective f := by
    intro F H h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun s : U.powerset => s.val) h
  letI : Finite (GasAllowedFamily (G := G) (U : Set (MatchingSectorContour n Θ₁ Θ₂ M))) :=
    Finite.of_injective f hf
  letI : MeasurableSpace
      (GasAllowedFamily (G := G) (U : Set (MatchingSectorContour n Θ₁ Θ₂ M))) := ⊤
  letI : MeasurableSingletonClass
      (GasAllowedFamily (G := G) (U : Set (MatchingSectorContour n Θ₁ Θ₂ M))) := inferInstance
  have hmap : Measurable (fun F : GasAllowedFamily (G := G)
      (U : Set (MatchingSectorContour n Θ₁ Θ₂ M)) =>
      contourFamilyIndicatorWindow A F.val.val) := measurable_of_countable _
  have hmass := ContourGas.contourFamilyEventMass_exists_property_le_sum
    (π := π) A Q
  have hwindow : matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A =
      contourGasIndicatorWindowPMF π A := by rfl
  have hEvent0 := contourGasIndicatorWindowPMF_eventMass π A Q hmap
  have hEvent :
      (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
        {η | ∃ γ : A, (MatchingCylinder.filling γ.val v = true ∧
          k < MatchingCylinder.mass γ.val) ∧ η γ = true} =
        ContourGas.contourFamilyEventMass π
          (fun F => ∃ γ ∈ A, (MatchingCylinder.filling γ v = true ∧
            k < MatchingCylinder.mass γ) ∧ γ ∈ F.val.val) := by
    rw [hwindow]
    change (contourGasIndicatorWindowPMF π A).toMeasure
        {η | ∃ γ : A, Q γ.val ∧ η γ = true} =
      ContourGas.contourFamilyEventMass π
        (fun F => ∃ γ ∈ A, Q γ ∧ γ ∈ F.val.val)
    exact hEvent0
  calc
    _ = ContourGas.contourFamilyEventMass π
        (fun F => ∃ γ ∈ A, Q γ ∧ γ ∈ F.val.val) := by
          simpa only [Q] using hEvent
    _ ≤ _ := hmass

end TiltedIsing.Impl.Ising
end
