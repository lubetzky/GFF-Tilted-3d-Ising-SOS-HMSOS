-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input3DlrTorus

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Tactic

/-!
# Route B, (iii): the limit of the free torus laws is a dimer Gibbs measure

Let `μ` be a weak subsequential limit of the free torus laws (`Input3Existence`).  For a finite
set `S`, an assignment `ξ` on `S` and an exterior cylinder `E`, the finite identity
`torus_dlr_identity` holds for every torus of large side; both integrands are continuous on the
compact space of plane matchings, so it passes to the limit (`integral_dlr_limit`).  Two finite
measures on the product `{v // v ∉ S} → Fin 3` agree on the square cylinders, hence everywhere
(`ext_of_generate_finite`), and a measurable event that is invariant under changes inside `S` is
the preimage of a measurable subset of this product (`exists_res_preimage_eq`).  This gives the
frozen `IsDimerGibbsMeasure` (`isDimerGibbsMeasure_of_tendsto`).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators Topology Classical ENNReal
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

theorem input3Event_isClopen (S : Finset HexVertex) (s : Finset {v // v ∉ S})
    (t : {v // v ∉ S} → Set (Fin 3)) : IsClopen (input3Event S s t) := by
  have he : input3Event S s t =
      (fun N : PlaneHoneycombMatching => fun i : s => N.val i.1.1) ⁻¹' {x | ∀ i, x i ∈ t i.1} := by
    ext N
    simp [input3Event]
  rw [he]
  exact (isClopen_discrete _).preimage (continuous_pi fun i =>
    (continuous_apply i.1.1).comp continuous_subtype_val)

theorem input3Cyl_isClopen (S : Finset HexVertex) (ξ : S → Fin 3) :
    IsClopen (input3Cyl S ξ) :=
  input3Cylinder_isClopen S ξ

/-- Integrals against the free torus law are finite sums. -/
theorem integral_freeSquareTorusMeasure (n : ℕ) (w : LiquidHoneycombWeights)
    (g : PlaneHoneycombMatching → ℝ) (hg : Measurable g) :
    ∫ N, g N ∂(freeSquareTorusMeasure n w) =
      ∑ M : SquareTorusOrientationMatching n,
        ((freeSquareTorusPMF n w) M).toReal * g (squareTorusPlaneLift n M) := by
  have hι : Measurable (squareTorusPlaneLift n) := measurable_of_finite _
  rw [freeSquareTorusMeasure_eq_planeLift, ← PMF.toMeasure_map _ _ hι,
    integral_map hι.aemeasurable hg.aestronglyMeasurable, PMF.integral_eq_sum]
  simp only [smul_eq_mul]

/-- The finite DLR identity in integral form. -/
theorem integral_dlr_torus (n : ℕ) (w : LiquidHoneycombWeights) (S : Finset HexVertex)
    (ξ : S → Fin 3) (s : Finset {v // v ∉ S}) (t : {v // v ∉ S} → Set (Fin 3))
    (hinj : Set.InjOn (quotientHex (squareHoneycombPeriod n))
      ((input3Nbhd (input3Nbhd S) ∪ s.image Subtype.val : Finset HexVertex) : Set HexVertex)) :
    ∫ N, (input3Event S s t ∩ input3Cyl S ξ).indicator (fun _ => (1 : ℝ)) N
        ∂(freeSquareTorusMeasure n w) =
      ∫ N, (input3Event S s t).indicator (fun N => input3Density w S ξ N.val) N
        ∂(freeSquareTorusMeasure n w) := by
  have hEv := (input3Event_isClopen S s t).2.measurableSet
  have hCy := (input3Cyl_isClopen S ξ).2.measurableSet
  rw [integral_freeSquareTorusMeasure n w _ (measurable_const.indicator (hEv.inter hCy)),
    integral_freeSquareTorusMeasure n w _
      ((continuous_input3Density w S ξ).measurable.indicator hEv)]
  exact torus_dlr_identity n w S ξ s t hinj

/-- **DLR identity for exterior cylinders in the limit.** -/
theorem integral_dlr_limit (w : LiquidHoneycombWeights) {μ : ProbabilityMeasure
    PlaneHoneycombMatching} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k => freeSquareTorusProb (φ k) w) atTop (𝓝 μ))
    (S : Finset HexVertex) (ξ : S → Fin 3) (s : Finset {v // v ∉ S})
    (t : {v // v ∉ S} → Set (Fin 3)) :
    ∫ N, (input3Event S s t ∩ input3Cyl S ξ).indicator (fun _ => (1 : ℝ)) N
        ∂(μ : Measure PlaneHoneycombMatching) =
      ∫ N, (input3Event S s t).indicator (fun N => input3Density w S ξ N.val) N
        ∂(μ : Measure PlaneHoneycombMatching) := by
  have := input3PlaneCompact
  have hEv := input3Event_isClopen S s t
  have hCy := input3Cyl_isClopen S ξ
  have hc1 : Continuous ((input3Event S s t ∩ input3Cyl S ξ).indicator (fun _ => (1 : ℝ))) :=
    (hEv.inter hCy).continuous_indicator continuous_const
  have hc2 : Continuous ((input3Event S s t).indicator
      (fun N : PlaneHoneycombMatching => input3Density w S ξ N.val)) :=
    hEv.continuous_indicator (continuous_input3Density w S ξ)
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim
    (BoundedContinuousFunction.mkOfCompact ⟨_, hc1⟩)
  have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim
    (BoundedContinuousFunction.mkOfCompact ⟨_, hc2⟩)
  obtain ⟨n₀, hn₀⟩ := exists_injOn_quotientHex (input3Nbhd (input3Nbhd S) ∪ s.image Subtype.val)
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
  filter_upwards [eventually_ge_atTop n₀] with k hk
  exact integral_dlr_torus (φ k) w S ξ s t (hn₀ _ (hk.trans (hφ.id_le k)))

/-! ### Extension to events invariant under changes inside `S` -/

/-- The restriction of a plane matching to the triangles outside `S`. -/
def input3Res (S : Finset HexVertex) (N : PlaneHoneycombMatching) :
    {v // v ∉ S} → Fin 3 :=
  fun i => N.val i.1

theorem measurable_input3Res (S : Finset HexVertex) : Measurable (input3Res S) :=
  Measurable.of_eval fun i => (measurable_pi_apply i.1).comp measurable_subtype_coe

/-- `ξ` written into `S` and `x` outside `S`. -/
def input3Glue (S : Finset HexVertex) (x : {v // v ∉ S} → Fin 3) (ξ : S → Fin 3) :
    HexVertex → Fin 3 :=
  fun v => if h : v ∈ S then ξ ⟨v, h⟩ else x ⟨v, h⟩

theorem measurableSet_matchingFn :
    MeasurableSet {y : HexVertex → Fin 3 | ∀ v, y (lozengeNeighbor v (y v)) = y v} := by
  have h : {y : HexVertex → Fin 3 | ∀ v, y (lozengeNeighbor v (y v)) = y v} =
      ⋂ v : HexVertex, ⋂ i : Fin 3, ({y : HexVertex → Fin 3 | y v = i}ᶜ ∪
        {y : HexVertex → Fin 3 | y (lozengeNeighbor v i) = i}) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
    constructor
    · intro hy v i
      by_cases h : y v = i
      · exact Or.inr (by simpa only [h] using hy v)
      · exact Or.inl h
    · intro hy v
      exact (hy v (y v)).resolve_left (not_not.mpr rfl)
  rw [h]
  refine MeasurableSet.iInter fun v => MeasurableSet.iInter fun i => ?_
  have hc : ∀ (u : HexVertex) (j : Fin 3), MeasurableSet {y : HexVertex → Fin 3 | y u = j} :=
    fun u j => measurable_pi_apply (X := fun _ : HexVertex => Fin 3) u (measurableSet_singleton j)
  exact (hc v i).compl.union (hc (lozengeNeighbor v i) i)

/-- A measurable event invariant under changes inside `S` depends only on the orientations
outside `S`. -/
theorem exists_input3Res_preimage_eq (S : Finset HexVertex) (A : Set PlaneHoneycombMatching)
    (hA : MeasurableSet A)
    (hinv : ∀ M N : PlaneHoneycombMatching, (∀ v, v ∉ S → M.val v = N.val v) →
      (M ∈ A ↔ N ∈ A)) :
    ∃ D : Set ({v // v ∉ S} → Fin 3), MeasurableSet D ∧ A = input3Res S ⁻¹' D := by
  obtain ⟨B₀, hB₀, hAB⟩ := hA
  have hmem : ∀ N : PlaneHoneycombMatching, N ∈ A ↔ N.val ∈ B₀ := fun N => by
    rw [← hAB]
    rfl
  have hglue : ∀ ξ : S → Fin 3, Measurable (fun x => input3Glue S x ξ) := fun ξ =>
    Measurable.of_eval fun v => by
      by_cases hv : v ∈ S
      · simp only [input3Glue, hv, dite_true]
        exact measurable_const
      · simp only [input3Glue, hv, dite_false]
        exact measurable_pi_apply _
  refine ⟨⋃ ξ : S → Fin 3, {x | input3Glue S x ξ ∈ B₀} ∩
    {x | ∀ v, input3Glue S x ξ (lozengeNeighbor v (input3Glue S x ξ v)) = input3Glue S x ξ v},
    MeasurableSet.iUnion fun ξ => ((hglue ξ) hB₀).inter ((hglue ξ) measurableSet_matchingFn),
    ?_⟩
  ext N
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · intro hN
    refine ⟨fun v => N.val v.1, ?_, ?_⟩
    · have : input3Glue S (input3Res S N) (fun v => N.val v.1) = N.val := by
        funext v
        by_cases hv : v ∈ S <;> simp [input3Glue, input3Res, hv]
      rw [this]
      exact (hmem N).1 hN
    · have : input3Glue S (input3Res S N) (fun v => N.val v.1) = N.val := by
        funext v
        by_cases hv : v ∈ S <;> simp [input3Glue, input3Res, hv]
      rw [this]
      exact N.property.2
  · rintro ⟨ξ, hB, hmatch⟩
    let N' : PlaneHoneycombMatching := input3MkMatching _ hmatch
    have hN' : N' ∈ A := (hmem N').2 hB
    refine (hinv N' N fun v hv => ?_).1 hN'
    simp [N', input3MkMatching, input3Glue, input3Res, hv]

/-- **DLR identity for invariant measurable events in the limit.** -/
theorem dlr_indicator_of_tendsto (w : LiquidHoneycombWeights) {μ : ProbabilityMeasure
    PlaneHoneycombMatching} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k => freeSquareTorusProb (φ k) w) atTop (𝓝 μ))
    (S : Finset HexVertex) (ξ : S → Fin 3) (A : Set PlaneHoneycombMatching)
    (hA : MeasurableSet A)
    (hinv : ∀ M N : PlaneHoneycombMatching, (∀ v, v ∉ S → M.val v = N.val v) →
      (M ∈ A ↔ N ∈ A)) :
    (μ : Measure PlaneHoneycombMatching).real (A ∩ input3Cyl S ξ) =
      ∫ N in A, input3Density w S ξ N.val ∂(μ : Measure PlaneHoneycombMatching) := by
  have := input3PlaneCompact
  set ν : Measure PlaneHoneycombMatching := (μ : Measure PlaneHoneycombMatching) with hν
  have hdc := continuous_input3Density w S ξ
  have hint : Integrable (fun N : PlaneHoneycombMatching => input3Density w S ξ N.val) ν :=
    (BoundedContinuousFunction.mkOfCompact ⟨_, hdc⟩).integrable ν
  have hnn : 0 ≤ᵐ[ν] fun N : PlaneHoneycombMatching => input3Density w S ξ N.val :=
    Filter.Eventually.of_forall fun N => input3Density_nonneg w S ξ N.val
  have : IsFiniteMeasure (ν.withDensity fun N => ENNReal.ofReal (input3Density w S ξ N.val)) :=
    isFiniteMeasure_withDensity_ofReal hint.2
  let m₁ : Measure ({v // v ∉ S} → Fin 3) :=
    (ν.restrict (input3Cyl S ξ)).map (input3Res S)
  let m₂ : Measure ({v // v ∉ S} → Fin 3) :=
    (ν.withDensity fun N => ENNReal.ofReal (input3Density w S ξ N.val)).map (input3Res S)
  have hres := measurable_input3Res S
  have key : ∀ B ∈ MeasureTheory.squareCylinders
      (fun _ : {v // v ∉ S} => {s : Set (Fin 3) | MeasurableSet s}), m₁ B = m₂ B := by
    rintro B ⟨s, t, -, rfl⟩
    have hBm : MeasurableSet ((s : Set {v // v ∉ S}).pi t) :=
      MeasurableSet.pi s.countable_toSet fun i _ => (Set.toFinite _).measurableSet
    have hpre : input3Res S ⁻¹' ((s : Set {v // v ∉ S}).pi t) = input3Event S s t := by
      ext N
      simp [input3Res, input3Event, Set.mem_pi]
    have hEv := (input3Event_isClopen S s t).2.measurableSet
    simp only [m₁, m₂]
    rw [Measure.map_apply hres hBm, Measure.map_apply hres hBm, hpre,
      Measure.restrict_apply hEv, withDensity_apply _ hEv]
    have hI := integral_dlr_limit w hφ hlim S ξ s t
    rw [integral_indicator_const _ (hEv.inter (input3Cyl_isClopen S ξ).2.measurableSet),
      integral_indicator hEv, smul_eq_mul, mul_one] at hI
    rw [← ofReal_measureReal (μ := ν) (s := input3Event S s t ∩ input3Cyl S ξ)
      (measure_ne_top _ _), hI,
      ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_restrict_of_ae hnn)]
  have hall : m₁ = m₂ := by
    refine MeasureTheory.ext_of_generate_finite _ MeasureTheory.generateFrom_squareCylinders.symm
      (MeasureTheory.isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
        (fun _ => by simp)) key ?_
    exact key Set.univ ⟨∅, fun _ => Set.univ, fun _ _ => by simp, by simp⟩
  obtain ⟨D, hD, rfl⟩ := exists_input3Res_preimage_eq S A hA hinv
  have hAm : MeasurableSet (input3Res S ⁻¹' D) := hres hD
  have h1 := congrArg (fun m => m D) hall
  simp only [m₁, m₂] at h1
  rw [Measure.map_apply hres hD, Measure.map_apply hres hD, Measure.restrict_apply hAm,
    withDensity_apply _ hAm,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_restrict_of_ae hnn)] at h1
  rw [measureReal_def, h1, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg hAm fun N _ => input3Density_nonneg w S ξ N.val

/-- **The weak limit of the free torus laws satisfies the dimer DLR condition.** -/
theorem isDimerGibbsMeasure_of_tendsto (w : LiquidHoneycombWeights) {μ : ProbabilityMeasure
    PlaneHoneycombMatching} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k => freeSquareTorusProb (φ k) w) atTop (𝓝 μ)) :
    IsDimerGibbsMeasure w (μ : Measure PlaneHoneycombMatching) := by
  have := input3PlaneCompact
  intro S f A hA hinv
  set ν : Measure PlaneHoneycombMatching := (μ : Measure PlaneHoneycombMatching) with hν
  have hpt : ∀ M : PlaneHoneycombMatching,
      (∑' N : PlaneHoneycombMatching,
          if ∀ v, v ∉ S → N.val v = M.val v then
            planeMatchingLocalWeight w S N * f (fun v => N.val v.1) else 0) /
        (∑' N : PlaneHoneycombMatching,
          if ∀ v, v ∉ S → N.val v = M.val v then planeMatchingLocalWeight w S N else 0) =
        ∑ ξ : S → Fin 3, f ξ * input3Density w S ξ M.val := by
    intro M
    have hden : (∑' N : PlaneHoneycombMatching,
          if ∀ v, v ∉ S → N.val v = M.val v then planeMatchingLocalWeight w S N else 0) =
        input3Partition w S M.val := by
      have := input3_tsum_eq w S M (fun _ => 1)
      unfold input3Partition
      simpa only [mul_one] using this
    rw [input3_tsum_eq w S M f, hden, Finset.sum_div]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    unfold input3Density
    split_ifs
    · ring
    · simp
  have hCy : ∀ ξ : S → Fin 3, MeasurableSet (input3Cyl S ξ) := fun ξ =>
    (input3Cyl_isClopen S ξ).2.measurableSet
  have hdint : ∀ ξ : S → Fin 3,
      Integrable (fun N : PlaneHoneycombMatching => input3Density w S ξ N.val) ν := fun ξ =>
    (BoundedContinuousFunction.mkOfCompact ⟨_, continuous_input3Density w S ξ⟩).integrable ν
  have hf : ∀ M : PlaneHoneycombMatching, f (fun v => M.val v.1) =
      ∑ ξ : S → Fin 3, f ξ * (input3Cyl S ξ).indicator (fun _ => (1 : ℝ)) M := by
    intro M
    rw [Finset.sum_eq_single (fun v => M.val v.1)]
    · have : M ∈ input3Cyl S (fun v => M.val v.1) := fun v => rfl
      simp [Set.indicator_of_mem this]
    · intro ξ _ hne
      have : M ∉ input3Cyl S ξ := fun h => hne (funext fun v => (h v).symm)
      simp [Set.indicator_of_notMem this]
    · simp
  have hrhs : ∫ M in A,
      (∑' N : PlaneHoneycombMatching,
          if ∀ v, v ∉ S → N.val v = M.val v then
            planeMatchingLocalWeight w S N * f (fun v => N.val v.1) else 0) /
        (∑' N : PlaneHoneycombMatching,
          if ∀ v, v ∉ S → N.val v = M.val v then planeMatchingLocalWeight w S N else 0) ∂ν =
      ∫ M in A, ∑ ξ : S → Fin 3, f ξ * input3Density w S ξ M.val ∂ν :=
    setIntegral_congr_fun hA fun M _ => hpt M
  refine Eq.trans ?_ hrhs.symm
  simp only [hf]
  rw [integral_finsetSum _ fun ξ _ =>
      (((integrable_const (1 : ℝ)).indicator (hCy ξ)).const_mul (f ξ)).integrableOn,
    integral_finsetSum _ fun ξ _ => ((hdint ξ).const_mul (f ξ)).integrableOn]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [integral_const_mul, integral_const_mul]
  congr 1
  rw [setIntegral_indicator (hCy ξ), setIntegral_const, smul_eq_mul, mul_one]
  exact dlr_indicator_of_tendsto w hφ hlim S ξ A hA hinv

/-- **Routes (i)–(iii).** For every liquid weight there is a probability measure on plane matchings
that is a full-sequence local limit of the free torus laws, a dimer Gibbs measure and translation
invariant. -/
theorem exists_freeLiquid_measure (w : LiquidHoneycombWeights) :
    ∃ μ : Measure PlaneHoneycombMatching, IsProbabilityMeasure μ ∧ IsFreeTorusLocalLimit w μ ∧
      IsDimerGibbsMeasure w μ ∧ IsTranslationInvariant μ := by
  obtain ⟨μ, φ, hφ, hlim, hloc, hinv⟩ := exists_freeSquareTorusProb_subseq w
  exact ⟨(μ : Measure PlaneHoneycombMatching), inferInstance, hloc,
    isDimerGibbsMeasure_of_tendsto w hφ hlim, hinv⟩

end TiltedIsing.Impl.Dimers

end
