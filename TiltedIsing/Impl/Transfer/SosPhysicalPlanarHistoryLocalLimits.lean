-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryBaseWindows
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelSequence
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance
import TiltedIsing.Impl.RG.PeriodicLocalityOutputChart

/-! # Winding-independent SOS joint window laws -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.RG
open scoped Classical ENNReal NNReal
noncomputable section

local notation "Edge" => HexVertex × HexVertex
local notation "Obs" => SosPlanarHistoryObservation
local instance sosHistoryLocalLimitsInstance1 (n a b : ℕ+) : Fintype (QuotientHexVertex (diagonalLattice n a b)) := Fintype.ofFinite _
local instance sosHistoryLocalLimitsInstance2 {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Grow the radius until the whole query lies in its planar half-ball.
The projection then lies in the torus half-ball at every period. -/
theorem sosHistoryQuery_eventually_in_halfBall (A : Finset HexVertex) (o : DiagonalPoint) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (∀ x ∈ A, periodDistance true (triangleCenter x) o ≤ (r : ℝ) + 1) ∧
      ∀ n a b : ℕ+,
        A.image (quotientHex (diagonalLattice n a b)) ⊆
          sosTriangleBall n a b (flatTorusProjection n a b o) (r / (2 : ℝ)) := by
  choose f hf using fun x : HexVertex =>
    exists_nat_gt (2 * (periodDistance true (triangleCenter x) o + 4))
  refine ⟨A.sup f, fun r hr => ⟨?_, ?_⟩⟩
  · intro x hx
    have h := (hf x).trans_le (show (f x : ℝ) ≤ r by exact_mod_cast
      ((Finset.le_sup (f := f) hx).trans hr))
    have hd : 0 ≤ periodDistance true (triangleCenter x) o := by
      rw [periodDistance_eq_orthonormal_dist]
      exact dist_nonneg
    linarith
  · intro n a b v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    unfold sosTriangleBall
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [quotientTriangleRegion_projection]
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨y, o, rfl, rfl, ?_⟩
    have h₁ := triangleRegion_anchor_dist_le_two x hy
    have h₂ := triangleRegion_anchor_dist_le_two x (triangleCenter_mem_region x)
    have h₃ := dist_triangle (diagonalEuclidean y) (diagonalEuclidean (latticePoint x.1))
      (diagonalEuclidean (triangleCenter x))
    rw [dist_comm (diagonalEuclidean (latticePoint x.1)) (diagonalEuclidean (triangleCenter x))] at h₃
    have h₄ := dist_triangle (diagonalEuclidean y) (diagonalEuclidean (triangleCenter x))
      (diagonalEuclidean o)
    have hd := hf x
    rw [periodDistance_eq_orthonormal_dist] at hd ⊢
    simp only [diagonalEuclideanEquiv_apply] at hd ⊢
    have h := hd.trans_le (show (f x : ℝ) ≤ r by exact_mod_cast
      ((Finset.le_sup (f := f) hx).trans hr))
    linarith

/-- A joint window of the actual periodic image and its coded complete
history list. The cutoff comes from the same volume-selected charts. -/
def sosHistoryVolumeWindowLaw {n a b : ℕ+} (β : ℝ) (hβ : 0 < β) (o : DiagonalPoint)
    (A : Finset HexVertex) (C : Finset Edge) : Measure ((C → Bool) × Obs) :=
  (sosPhysicalDiagonalLaw β hβ
    (fun q => sosPhysicalHistoryVolumeObservation β o ((sosPhysicalDiagonalHistoryEquiv n a b).symm q) A) :
      Measure (PhysicalPalmDiagonalData Obs)).map (fun x => (C.restrict x.1, x.2))

instance {n a b : ℕ+} (β : ℝ) (hβ : 0 < β) (o : DiagonalPoint)
    (A : Finset HexVertex) (C : Finset Edge) :
    IsProbabilityMeasure (sosHistoryVolumeWindowLaw (n := n) (a := a) (b := b) β hβ o A C) :=
  (Measure.isProbabilityMeasure_map_iff (((Finset.measurable_restrict C).comp
    measurable_fst).prodMk measurable_snd).aemeasurable).mpr inferInstance

/-- The cutoff kernel with the source limiting reference window as its
base. The finite record contains both the requested reference edges
and all edges needed by the kernel. -/
def sosHistoryLimitCutoffLaw {n a b : ℕ+} {β : ℝ}
    (hβ : sosPlanarKernelThreshold ≤ β) (B : SosEnlargedCoefficientScales n a b β)
    (L : StationaryErgodicLozengeLaw) (o : DiagonalPoint) (ρ : ℝ)
    (A : Finset HexVertex) (C : Finset Edge) : Measure ((C → Bool) × Obs) :=
  let D := sosPlanarRadiusTiles o ρ
  let E := C ∪ D
  sosHistoryPatchMixture (sosHistoryReferenceWindowLimit L E) (fun x =>
    (sosHistoryPatchKernel hβ B D A (Finset.restrict₂ (π := fun _ => Bool) (show D ⊆ E from Finset.subset_union_right) x)).map
      (fun d => (Finset.restrict₂ (π := fun _ => Bool) (show C ⊆ E from Finset.subset_union_left) x, d)))

/-- Finite-window error against a common limiting cutoff. The first
annealed term compares the actual growing chart to the fixed chart,
and the second compares the fixed chart to its restricted kernel. -/
theorem sosHistoryVolumeWindow_error {n a b n' a' b' : ℕ+} {β ρ : ℝ} {o : DiagonalPoint}
    (hβpos : 0 < β) (hβ : sosPlanarKernelThreshold ≤ β)
    (hβ' : sosKernelTemperatureThreshold ≤ β)
    (B : SosEnlargedCoefficientScales n a b β)
    (hB' : Nonempty (SosEnlargedCoefficientScales n' a' b' β))
    (L : StationaryErgodicLozengeLaw)
    (charts : SosPhysicalHistoryChartSystem n' a' b' β ρ o)
    (hC : Nonempty (SosPhysicalHistoryChartSystem n' a' b' β
      (sosPhysicalHistoryVolumeRadius n' a' b' β o) o))
    (hρ : ρ ≤ (sosPhysicalHistoryVolumeRadius n' a' b' β o : ℝ))
    (A : Finset HexVertex) (hA : ∀ x ∈ A, periodDistance true (triangleCenter x) o ≤ ρ+1)
    (C : Finset Edge) (U : Set ((C → Bool) × Obs)) :
    let E := C ∪ sosPlanarRadiusTiles o ρ
    |(sosHistoryVolumeWindowLaw (n := n') (a := a') (b := b') β hβpos o A C).real U -
      (sosHistoryLimitCutoffLaw hβ B L o ρ A C).real U| ≤
      2 * sosImageExpectation β (sosPhysicalImageLocalTV hB'.some hβ'
        (A.image (quotientHex (diagonalLattice n' a' b'))) (flatTorusProjection n' a' b' o) ρ) +
        ∑ x, |(sosHistoryReferenceWindowLaw (n := n') (a := a') (b := b') β hβpos E).real {x} -
          (sosHistoryReferenceWindowLimit L E).real {x}| := by
  dsimp only
  let D := sosPlanarRadiusTiles o ρ
  let E := C ∪ D
  let read : PhysicalPalmDiagonalData Obs → (C → Bool) × Obs := fun p => (C.restrict p.1, p.2)
  have hread : Measurable read :=
    ((Finset.measurable_restrict C).comp measurable_fst).prodMk measurable_snd
  let V := read ⁻¹' U
  have hV : MeasurableSet V := hread MeasurableSet.of_discrete
  let hist (p : SosPhysicalDiagonalHistory n' a' b') :=
    (charts p.1).completeObservation (sosPhysicalImageReference_monotone p.1) hB'.some A p.2
  let P := sosPhysicalDiagonalMeasure β (hist ∘ (sosPhysicalDiagonalHistoryEquiv n' a' b').symm)
  let δ := sosImageExpectation β (sosPhysicalImageLocalTV hB'.some hβ'
    (A.image (quotientHex (diagonalLattice n' a' b'))) (flatTorusProjection n' a' b' o) ρ)
  let K (x : E → Bool) :=
    (sosHistoryPatchKernel hβ B D A (Finset.restrict₂ (π := fun _ => Bool) (show D ⊆ E from Finset.subset_union_right) x)).map
      (fun d => (Finset.restrict₂ (π := fun _ => Bool) (show C ⊆ E from Finset.subset_union_left) x, d))
  let ν := sosHistoryReferenceWindowLimit L E
  let μ := sosHistoryReferenceWindowLaw (n := n') (a := a') (b := b') β hβpos E
  have hvol := sosPhysicalHistoryVolume_windowError hβpos hB' hC hρ charts A hA V hV
  have hfail := sosPhysicalDiagonalHistoryKernel_failure hB'.some charts hβpos hβ hβ' A hA
  have hcomp := sosPhysicalDiagonalHistoryKernel_annealedError hB'.some charts hβpos hβ hβ' A hA V hV
  have he :
      (sosHistoryPatchMixture μ K).real U =
        sosImageExpectation β (fun M : RootingVolumeTorusTiling n' a' b' =>
          (sosPlanarNormalizedHistoryKernel hβ hB'.some (charts M).tiles
            ⟨planarHistory_reference (sosPhysicalImageReference M)
              (sosPhysicalImageReference_monotone M), (charts M).inReference⟩ A).toMeasure.real
            {d | (hmsosPhysicalReferenceEdgeField M, d) ∈ V}) := by
    rw [sosHistoryPatchMixture_real]
    rw [← sosHistoryReferenceWindow_expectation hB'.some hβpos hβ' E]
    congr 1
    funext M
    unfold K
    have hk := sosHistoryPatchKernel_eq_on_reference hβ B hB'.some M (charts M) A
    change sosHistoryPatchKernel hβ B D A (D.restrict (hmsosPhysicalReferenceEdgeField M)) = _ at hk
    rw [show Finset.restrict₂ (π := fun _ => Bool) (show D ⊆ E from Finset.subset_union_right) (E.restrict (hmsosPhysicalReferenceEdgeField M)) =
      D.restrict (hmsosPhysicalReferenceEdgeField M) from rfl, hk]
    rw [Measure.real, PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) MeasurableSet.of_discrete]
    rfl
  have hv : |P.real V - (sosHistoryVolumeWindowLaw (n := n') (a := a') (b := b') β hβpos o A C).real U| ≤ δ := by
    unfold sosHistoryVolumeWindowLaw
    rw [map_measureReal_apply hread MeasurableSet.of_discrete]
    exact hvol.trans hfail
  dsimp only at hcomp
  rw [← he] at hcomp
  have hmix := sosHistoryPatchMixture_error μ ν K U
  change |_ - (sosHistoryPatchMixture ν K).real U| ≤ _
  have h₁ := abs_sub_le ((sosHistoryVolumeWindowLaw (n := n') (a := a') (b := b') β hβpos o A C).real U)
    (P.real V) ((sosHistoryPatchMixture ν K).real U)
  have h₂ := abs_sub_le (P.real V) ((sosHistoryPatchMixture μ K).real U)
    ((sosHistoryPatchMixture ν K).real U)
  rw [abs_sub_comm] at hv
  linarith

/-- The observation from the selected volume chart has failure mass
bounded by twice the fixed-cutoff annealed error. -/
theorem sosHistoryVolumeWindow_failure
    {n a b : ℕ+} {β ρ : ℝ} {o : DiagonalPoint} (hβpos : 0 < β)
    (hβ : sosPlanarKernelThreshold ≤ β) (hβ' : sosKernelTemperatureThreshold ≤ β)
    (hB : Nonempty (SosEnlargedCoefficientScales n a b β))
    (hC : Nonempty (SosPhysicalHistoryChartSystem n a b β
      (sosPhysicalHistoryVolumeRadius n a b β o) o))
    (hρ : ρ ≤ (sosPhysicalHistoryVolumeRadius n a b β o : ℝ))
    (charts : SosPhysicalHistoryChartSystem n a b β ρ o)
    (A : Finset HexVertex) (hA : ∀ x ∈ A, periodDistance true (triangleCenter x) o ≤ ρ+1)
    (C : Finset Edge) :
    (sosHistoryVolumeWindowLaw (n := n) (a := a) (b := b) β hβpos o A C).real
      (Set.univ ×ˢ {SosPlanarHistoryObservation.failed}) ≤
      2 * sosImageExpectation β (sosPhysicalImageLocalTV hB.some hβ'
        (A.image (quotientHex (diagonalLattice n a b))) (flatTorusProjection n a b o) ρ) := by
  let E : Set (PhysicalPalmDiagonalData Obs) := Set.univ ×ˢ {SosPlanarHistoryObservation.failed}
  let f : PhysicalPalmDiagonalData Obs → (C → Bool) × Obs := fun x => (C.restrict x.1, x.2)
  have hf : Measurable f := ((Finset.measurable_restrict C).comp measurable_fst).prodMk measurable_snd
  have he : f ⁻¹' (Set.univ ×ˢ {SosPlanarHistoryObservation.failed}) = E := by
    ext x
    simp [f, E]
  unfold sosHistoryVolumeWindowLaw
  rw [map_measureReal_apply hf (MeasurableSet.univ.prod (measurableSet_singleton _)), he]
  have hc := sosPhysicalHistoryVolume_windowError hβpos hB hC hρ charts A hA E
    (MeasurableSet.univ.prod (measurableSet_singleton _))
  have hfail := sosPhysicalDiagonalHistoryKernel_failure hB.some charts hβpos hβ hβ' A hA
  dsimp only at hc hfail
  let e := sosPhysicalDiagonalHistoryEquiv n a b
  let P := sosPhysicalDiagonalMeasure β
    ((fun p : SosPhysicalDiagonalHistory n a b => (charts p.1).completeObservation
      (sosPhysicalImageReference_monotone p.1) hB.some A p.2) ∘ e.symm)
  let Q := sosPhysicalDiagonalMeasure β
    ((fun p => sosPhysicalHistoryVolumeObservation β o p A) ∘ e.symm)
  change |P.real E - Q.real E| ≤ P.real E at hc
  change P.real E ≤ _ at hfail
  change Q.real E ≤ _
  linarith [(abs_le.mp hc).1]

/-- The source annealed error goes to zero after fixing the inverse
temperature and the observed window. -/
theorem sosHistoryRadiusError_tendsto (β C c : ℝ) (hβ : 0 < β) (hc : 0 < c)
    (A : Finset HexVertex) (R : ℕ) :
    Tendsto (fun r : ℕ => 2 * (C * A.card * (Real.exp (-c * β ^ (3/10 : ℝ) * (r + R : ℕ)) +
      Real.exp (-c * historyRadius β * (r + R : ℕ))))) atTop (𝓝 0) := by
  have hr : Tendsto (fun r : ℕ => ((r + R : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat R)
  have he (t : ℝ) (ht : 0 < t) :
      Tendsto (fun r : ℕ => Real.exp (-t * (r + R : ℕ))) atTop (𝓝 0) := by
    have hh : Tendsto (fun r : ℕ => t * ((r + R : ℕ) : ℝ)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos ht).mpr hr
    simp only [neg_mul]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hh
  have h₁ := he (c * β ^ (3/10 : ℝ)) (mul_pos hc (Real.rpow_pos_of_pos hβ _))
  have h₂ := he (c * historyRadius β) (mul_pos hc (by unfold historyRadius; positivity))
  simpa only [neg_mul, zero_add, mul_zero] using
    (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := C * A.card)).mul (h₁.add h₂))

/-- Conditional on the source SOS locality estimates and the image
limit, every joint reference/history window of the actual finite law
has one probability limit in total variation along all windings. -/
theorem sosHistoryVolumeWindowLimits_of_source
    (hlocal : SosConditionalLocalityStatement)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β ≥ β₀, ∀ (hβ : 0 < β)
      (L : StationaryErgodicLozengeLaw), SosDiagonalReferenceLimit β θ₁ θ₂ L →
      ∀ (o : DiagonalPoint) (A : Finset HexVertex) (C : Finset Edge),
      ∃! ν : Measure ((C → Bool) × Obs), IsProbabilityMeasure ν ∧
        ν.real (Set.univ ×ˢ {SosPlanarHistoryObservation.failed}) = 0 ∧
        ∀ n a b : ℕ → ℕ+, HmsosWindingsConverge n a b θ₁ θ₂ →
          Tendsto (fun k => jointLimitTV (sosHistoryVolumeWindowLaw
            (n := n k) (a := a k) (b := b k) β hβ o A C) ν) atTop (𝓝 0) := by
  obtain ⟨K, hK, _, hwK⟩ := hmsosWindings_eventually_mem_compactPositiveSlopes hθ₁ hθ₂
  obtain ⟨C₀, c, βa, hC₀, hc, ha⟩ := hlocal.annealedTV K hK
  obtain ⟨βs, hs⟩ := eventually_atTop.mp hlocal.scalesAvailable
  let β₀ := max (max βa βs) (max sosPlanarKernelThreshold 1)
  refine ⟨β₀, zero_lt_one.trans_le (le_max_of_le_right (le_max_right _ _)), ?_⟩
  intro β hβ₀ hβ L hL o A C
  have hβp : sosPlanarKernelThreshold ≤ β :=
    (le_max_of_le_right (le_max_left _ _)).trans hβ₀
  obtain ⟨N, hN⟩ := hs β ((le_max_of_le_left (le_max_right _ _)).trans hβ₀)
  obtain ⟨hβk, N', ha'⟩ := ha β ((le_max_of_le_left (le_max_left _ _)).trans hβ₀)
  let m : ℕ+ := ⟨N + 1, Nat.zero_lt_succ N⟩
  let B := (hN m 1 1 (Nat.le_succ _)).some
  obtain ⟨R, hR⟩ := sosHistoryQuery_eventually_in_halfBall A o
  let S := {p : (ℕ → ℕ+) × (ℕ → ℕ+) × (ℕ → ℕ+) //
      HmsosWindingsConverge p.1 p.2.1 p.2.2 θ₁ θ₂}
  obtain ⟨n, a, b, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  let : Nonempty S := ⟨⟨(n,a,b), hw⟩⟩
  let P (s : S) (k : ℕ) : Measure ((C → Bool) × Obs) := sosHistoryVolumeWindowLaw
    (n := s.val.1 k) (a := s.val.2.1 k) (b := s.val.2.2 k) β hβ o A C
  let : ∀ s k, IsProbabilityMeasure (P s k) := fun s k => inferInstanceAs
    (IsProbabilityMeasure (sosHistoryVolumeWindowLaw (n := s.val.1 k)
      (a := s.val.2.1 k) (b := s.val.2.2 k) β hβ o A C))
  let cut (r : ℕ) := sosHistoryLimitCutoffLaw hβp B L o (r+R : ℕ) A C
  let δ (r : ℕ) := 2 * (C₀ * A.card * (Real.exp (-c * β ^ (3/10 : ℝ) * (r+R : ℕ)) +
    Real.exp (-c * historyRadius β * (r+R : ℕ))))
  have ht : Tendsto δ atTop (𝓝 0) := sosHistoryRadiusError_tendsto β C₀ c hβ hc A R
  let F : Set ((C → Bool) × Obs) := Set.univ ×ˢ {SosPlanarHistoryObservation.failed}
  have hbound : ∀ s r ε, 0 < ε → ∀ᶠ k in atTop,
      (∀ U : Set ((C → Bool) × Obs), |(P s k).real U - (cut r).real U| ≤ δ r + ε) ∧
        (P s k).real F ≤ δ r := by
    intro ⟨⟨n,a,b⟩, hw⟩ r ε hε
    let t := r + R
    have hRt : R ≤ t := Nat.le_add_left _ _
    obtain ⟨Nt, hNt⟩ := sosPhysicalHistoryVolumeRadius_eventually K hK β t o
    obtain ⟨Nf, hNf⟩ := sosPhysicalRadiusHistoryChart_eventually K hK β t (Nat.cast_nonneg t)
    let E := C ∪ sosPlanarRadiusTiles o t
    have hfin := (sosHistoryReferenceWindow_tendsto hβ L hL n a b hw E).eventually
      (Iio_mem_nhds hε)
    filter_upwards [hwK n a b hw, hw.1.eventually_ge_atTop N, hw.1.eventually_ge_atTop N',
      hw.1.eventually_ge_atTop Nt, hw.1.eventually_ge_atTop Nf, hfin]
      with k hk hks hka hkt hkf hf
    obtain ⟨hvol, hcharts⟩ := hNt (n k) (a k) (b k) hkt hk
    let B' := hN (n k) (a k) (b k) hks
    let charts : SosPhysicalHistoryChartSystem (n k) (a k) (b k) β t o :=
      fun M => (hNf (n k) (a k) (b k) hkf hk (sosPhysicalImageReference M)
        (sosPhysicalImageReference_monotone M) o).some
    have hrad : (t : ℝ) ≤ sosPhysicalHistoryVolumeRadius (n k) (a k) (b k) β o := by
      exact_mod_cast hvol
    have ha := ha' (n k) (a k) (b k) hka hk B'.some
      (A.image (quotientHex (diagonalLattice (n k) (a k) (b k))))
      (flatTorusProjection (n k) (a k) (b k) o) (t : ℝ≥0) ((hR t hRt).2 (n k) (a k) (b k))
    have hδ : 2 * sosImageExpectation β (sosPhysicalImageLocalTV B'.some hβk
        (A.image (quotientHex (diagonalLattice (n k) (a k) (b k))))
        (flatTorusProjection (n k) (a k) (b k) o) t) ≤ δ r := by
      rw [NNReal.coe_natCast] at ha
      apply mul_le_mul_of_nonneg_left (ha.trans ?_) (by norm_num)
      have hcard : ((A.image (quotientHex (diagonalLattice (n k) (a k) (b k)))).card : ℝ) ≤ A.card := by
        exact_mod_cast Finset.card_image_le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hC₀.le) (by positivity)
    refine ⟨fun U => ?_, ?_⟩
    · have he := sosHistoryVolumeWindow_error hβ hβp hβk B B' L charts hcharts
        hrad A (hR t hRt).1 C U
      dsimp only at he
      exact he.trans (add_le_add hδ hf.le)
    · exact (sosHistoryVolumeWindow_failure hβ hβp hβk B' hcharts hrad charts A
        (hR t hRt).1 C).trans hδ
  obtain ⟨ν, hν, hh⟩ := sosHistoryWindowLimit_of_eventBounds P cut δ ht
    (fun s r ε hε => (hbound s r ε hε).mono fun _ h => h.1)
  let s : S := ⟨(n,a,b), hw⟩
  let := hν
  have hνF (r : ℕ) : ν.real F ≤ δ r :=
    le_of_tendsto (sosHistoryRealEvent_tendsto_of_tv (P s) ν (hh s) F)
      ((hbound s r 1 zero_lt_one).mono fun _ h => h.2)
  have hzero : ν.real F = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hνF) measureReal_nonneg
  refine ⟨ν, ⟨hν, hzero, fun n a b hw => hh ⟨(n,a,b), hw⟩⟩, ?_⟩
  intro ξ hξ
  let := hξ.1
  exact jointLimit_unique_of_tv (P s) ξ ν (hξ.2.2 n a b hw) (hh s)

end
end TiltedIsing.Impl.Transfer
end
