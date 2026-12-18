-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgHeightLaw
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationTransport
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmPatch
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # From rooted-height cylinders to local matching convergence

Theorem 5.1 [`thm:coefficient-rg`]; §6.3.1 [`sec:hmsos-reconstruction`]. Rooted height cylinders determine
the matching law and induce weak convergence on its compact carrier.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge
open MeasureTheory Filter Topology
open scoped Classical ENNReal
noncomputable section

private theorem finThree_eq_of_zero_one (i j : Fin 3) (h₀ : i = 0 ↔ j = 0)
    (h₁ : i = 1 ↔ j = 1) : i = j := by
  fin_cases i <;> fin_cases j <;> simp_all

private theorem matchingHeight_injective :
    Function.Injective (fun M : PlaneHoneycombMatching => matchingHeight M) := by
  intro M N h
  have he (p : HexCoord) : matchingEastStep M p = matchingEastStep N p := by
    have hm := matchingHeight_east M p
    have hn := matchingHeight_east N p
    change matchingHeight M = matchingHeight N at h
    rw [show matchingHeight M = matchingHeight N from h] at hm
    exact add_left_cancel (hm.symm.trans hn)
  have hn (p : HexCoord) : matchingNorthStep M p = matchingNorthStep N p := by
    have hm := matchingHeight_north M p
    have hn := matchingHeight_north N p
    rw [show matchingHeight M = matchingHeight N from h] at hm
    exact add_left_cancel (hm.symm.trans hn)
  have hblack (p : HexCoord) : M.val (blackVertex p) = N.val (blackVertex p) := by
    have h₀ : M.val (blackVertex p) = 0 ↔ N.val (blackVertex p) = 0 := by
      have hh := he p
      unfold matchingEastStep at hh
      split_ifs at hh <;> simp_all
    have h₁w : M.val (whiteVertex (p+(1,0))) = 1 ↔ N.val (whiteVertex (p+(1,0))) = 1 := by
      have hh := hn (p+(1,0))
      unfold matchingNorthStep at hh
      split_ifs at hh <;> simp_all
    have pair (A : PlaneHoneycombMatching) :
        A.val (whiteVertex (p+(1,0))) = 1 ↔ A.val (blackVertex p) = 1 := by
      simpa [lozengeNeighbor, honeycombNeighborCoord, blackVertex, whiteVertex] using
        A.choice_neighbor_iff (blackVertex p) 1
    have h₁ := (pair M).symm.trans (h₁w.trans (pair N))
    exact finThree_eq_of_zero_one _ _ h₀ h₁
  apply hmsosRawMatchingObservation_injective
  funext e
  change decide (e ∈ surfacePlaquetteImage (matchingSurface M)) =
    decide (e ∈ surfacePlaquetteImage (matchingSurface N))
  have hm (p : HexCoord) : M.mate (blackVertex p) = N.mate (blackVertex p) :=
    congrArg (lozengeNeighbor (blackVertex p)) (hblack p)
  rw [matchingSurface_image, matchingSurface_image]
  simp_rw [hm]

private theorem heightCylinder_isClopen (A : Finset HexCoord) (η : HexCoord → ℤ) :
    IsClopen {h : HexCoord → ℤ | ∀ x ∈ A, h x = η x} := by
  have he : {h : HexCoord → ℤ | ∀ x ∈ A, h x = η x} =
      ⋂ x : A, (fun h : HexCoord → ℤ => h x.1) ⁻¹' {η x.1} := by
    ext h
    simp
  rw [he]
  exact isClopen_iInter_of_finite fun x =>
    (isClopen_discrete _).preimage (continuous_apply x.1)

private theorem heightMeasure_ext
    (μ ν : Measure (HexCoord → ℤ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ A : Finset HexCoord, ∀ η : HexCoord → ℤ,
      μ {g | ∀ x ∈ A, g x = η x} = ν {g | ∀ x ∈ A, g x = η x}) : μ = ν := by
  refine ext_of_generate_finite (measurableCylinders (fun _ : HexCoord => ℤ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by simp)
  intro E hE
  obtain ⟨A, S, hS, rfl⟩ := (mem_measurableCylinders E).mp hE
  let r (g : HexCoord → ℤ) : A → ℤ := fun x => g x.1
  have hr : Measurable r := Measurable.of_eval (fun x => measurable_pi_apply x.1)
  have he : μ.map r = ν.map r := by
    apply Measure.ext_of_singleton
    intro y
    let η (x : HexCoord) : ℤ := if hx : x ∈ A then y ⟨x,hx⟩ else 0
    have hset : r ⁻¹' {y} = {g | ∀ x ∈ A, g x = η x} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, funext_iff]
      constructor
      · intro h' x hx
        simpa [r, η, hx] using h' ⟨x,hx⟩
      · intro h' x
        simpa [r, η, x.2] using h' x.1 x.2
    rw [Measure.map_apply hr (measurableSet_singleton _),
      Measure.map_apply hr (measurableSet_singleton _), hset]
    exact h A η
  change μ (r ⁻¹' S) = ν (r ⁻¹' S)
  rw [← Measure.map_apply hr hS, ← Measure.map_apply hr hS, he]

/-- For honest matching probability laws, convergence on rooted-height
cylinders entails weak convergence of the matching laws. -/
theorem hmsosMatchingLaw_tendsto_of_heightCylinders
    {ι : Type*} {l : Filter ι} (P : ι → ProbabilityMeasure PlaneHoneycombMatching)
    (ν : ProbabilityMeasure PlaneHoneycombMatching)
    (h : ∀ A : Finset HexCoord, ∀ η : HexCoord → ℤ,
      Tendsto (fun k => (P k : Measure PlaneHoneycombMatching)
        {M | ∀ x ∈ A, matchingHeight M x = η x}) l
        (𝓝 ((ν : Measure PlaneHoneycombMatching) {M | ∀ x ∈ A, matchingHeight M x = η x}))) :
    Tendsto P l (𝓝 ν) := by
  have hraw := hmsosRawMatchingObservation_isClosedEmbedding
  letI : TopologicalSpace.PseudoMetrizableSpace PlaneHoneycombMatching :=
    hraw.isEmbedding.isInducing.pseudoMetrizableSpace
  letI : CompactSpace PlaneHoneycombMatching := ⟨hraw.isEmbedding.isCompact_iff.mpr (by
    rw [Set.image_univ]
    exact hraw.isClosed_range.isCompact)⟩
  have hc : Continuous (fun M : PlaneHoneycombMatching => matchingHeight M) :=
    continuous_pi fun z => hmsosMatchingHeight_continuous z
  have hμ : MeasurableEmbedding (fun M : PlaneHoneycombMatching => matchingHeight M) :=
    (hc.isClosedEmbedding matchingHeight_injective).measurableEmbedding
  let f (μ : ProbabilityMeasure PlaneHoneycombMatching)
      (a : Finset HexCoord × (HexCoord → ℤ)) : ENNReal :=
    (μ : Measure PlaneHoneycombMatching) {M | ∀ x ∈ a.1, matchingHeight M x = a.2 x}
  have hf : Continuous f := by
    apply continuous_pi
    intro a
    apply continuous_iff_continuousAt.mpr
    intro μ
    let E : Set PlaneHoneycombMatching := {M | ∀ x ∈ a.1, matchingHeight M x = a.2 x}
    have hE : IsClopen E := (heightCylinder_isClopen a.1 a.2).preimage hc
    have he := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
      (μ := μ) (μs := id) tendsto_id hE
    change Tendsto (fun ρ : ProbabilityMeasure PlaneHoneycombMatching => (ρ : Measure _) E)
      (𝓝 μ) (𝓝 ((μ : Measure _) E))
    have hEq (ρ : ProbabilityMeasure PlaneHoneycombMatching) :
        (↑(ρ E) : ENNReal) = (ρ : Measure _) E :=
      ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure _ _
    rw [← hEq μ]
    exact ((ENNReal.continuous_coe.tendsto _).comp he).congr'
      (Eventually.of_forall hEq)
  have hi : Function.Injective f := by
    intro μ ν he
    apply Subtype.ext
    apply hμ.map_injective
    have hprob (ρ : ProbabilityMeasure PlaneHoneycombMatching) :
        IsProbabilityMeasure ((ρ : Measure PlaneHoneycombMatching).map
          (fun M : PlaneHoneycombMatching => matchingHeight M)) := by
      constructor
      rw [Measure.map_apply hc.measurable MeasurableSet.univ, Set.preimage_univ]
      exact ρ.prop.measure_univ
    refine @heightMeasure_ext _ _ (hprob μ) (hprob ν) ?_
    intro A η
    rw [Measure.map_apply hc.measurable (heightCylinder_isClopen A η).2.measurableSet,
      Measure.map_apply hc.measurable (heightCylinder_isClopen A η).2.measurableSet]
    exact congrFun he (A,η)
  apply (hf.isClosedEmbedding hi).tendsto_nhds_iff.mpr
  exact tendsto_pi_nhds.mpr fun a => h a.1 a.2

end
end TiltedIsing.Impl.Transfer
end
