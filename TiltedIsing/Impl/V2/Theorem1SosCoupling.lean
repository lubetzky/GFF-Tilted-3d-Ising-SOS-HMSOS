-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.Theorem1ModelsReduction
import all TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryJointLaw
import all TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryLimitAssembly
import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryLocalLimits
import all TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryMixingLimit
import all TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryStationaryLimit
import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistorySeparation
import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryJoint
import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryPalmErgodic
import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitStationarity
import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitJoint
import TiltedIsing.Impl.Transfer.SosPhysicalComponentTailProof
import TiltedIsing.Impl.Transfer.SosPhysicalGffTransfer
import TiltedIsing.Impl.Transfer.SosPhysicalPalmReferenceLimit
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRootedMarginal
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance
import TiltedIsing.Impl.Transfer.HmsosPalmReferenceHeightIntegrable
import TiltedIsing.Impl.Sos.SosMixedEnvelopesLocalityProof
import TiltedIsing.Impl.RG.PeriodicLocalityOutputChart

/-! # SOS physical coupling on a compact positive slope window -/

namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.RG
open scoped Classical ENNReal NNReal
noncomputable section

local notation "Edge" => HexVertex × HexVertex
local notation "Obs" => SosPlanarHistoryObservation
local notation "Data" => PhysicalPalmDiagonalData SosPlanarHistoryObservation

local instance (n a b : ℕ+) : Fintype (QuotientHexVertex (diagonalLattice n a b)) :=
  Fintype.ofFinite _
local instance {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

private theorem windingSlopes_eventually_mem {K : Set (ℝ × ℝ)} {θ₁ θ₂ : ℝ}
    (hK : K ∈ 𝓝 (θ₁, θ₂)) (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂) :
    ∀ᶠ k in atTop, ((a k : ℝ) / (n k : ℝ), (b k : ℝ) / (n k : ℝ)) ∈ K :=
  (hw.2.1.prodMk_nhds hw.2.2).eventually hK

private theorem sosHistoryVolumeWindowLimits_on_compactSlopes
    (hlocal : SosConditionalLocalityStatement)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β ≥ β₀, ∀ (hβ : 0 < β)
      (θ₁ θ₂ : ℝ), K ∈ 𝓝 (θ₁, θ₂) →
      ∀ (L : StationaryErgodicLozengeLaw), SosDiagonalReferenceLimit β θ₁ θ₂ L →
      ∀ (o : DiagonalPoint) (A : Finset HexVertex) (C : Finset Edge),
      ∃! ν : Measure ((C → Bool) × Obs), IsProbabilityMeasure ν ∧
        ν.real (Set.univ ×ˢ {SosPlanarHistoryObservation.failed}) = 0 ∧
        ∀ n a b : ℕ → ℕ+, HmsosWindingsConverge n a b θ₁ θ₂ →
          Tendsto (fun k => jointLimitTV (sosHistoryVolumeWindowLaw
            (n := n k) (a := a k) (b := b k) β hβ o A C) ν) atTop (𝓝 0) := by
  obtain ⟨C₀, c, βa, hC₀, hc, ha⟩ := hlocal.annealedTV K hK
  obtain ⟨βs, hs⟩ := eventually_atTop.mp hlocal.scalesAvailable
  let β₀ := max (max βa βs) (max sosPlanarKernelThreshold 1)
  refine ⟨β₀, zero_lt_one.trans_le (le_max_of_le_right (le_max_right _ _)), ?_⟩
  intro β hβ₀ hβ θ₁ θ₂ hneigh L hL o A C
  obtain ⟨hθ₁, hθ₂⟩ := hK.2 _ (mem_of_mem_nhds hneigh)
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
    filter_upwards [windingSlopes_eventually_mem hneigh n a b hw, hw.1.eventually_ge_atTop N, hw.1.eventually_ge_atTop N',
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

private theorem sosHistoryVolumeJointLimit_on_compactSlopes
    (hlocal : SosConditionalLocalityStatement)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β ≥ β₀, ∀ (hβ : 0 < β)
      (θ₁ θ₂ : ℝ), K ∈ 𝓝 (θ₁, θ₂) →
      ∀ (L : StationaryErgodicLozengeLaw), SosDiagonalReferenceLimit β θ₁ θ₂ L →
      ∀ o : DiagonalPoint,
      ∃! Q : Measure SosHistoryJointRecord, IsProbabilityMeasure Q ∧
        ∀ n a b : ℕ → ℕ+, HmsosWindingsConverge n a b θ₁ θ₂ →
          ∀ I : Finset SosHistoryJointIndex,
            Tendsto (fun k => jointLimitTV (((sosHistoryVolumeJointLaw
              (n := n k) (a := a k) (b := b k) β hβ o : Measure SosHistoryJointRecord)).map I.restrict)
              (Q.map I.restrict)) atTop (𝓝 0) := by
  obtain ⟨β₀, hβ₀, hwindow⟩ := sosHistoryVolumeWindowLimits_on_compactSlopes hlocal K hK
  refine ⟨β₀, hβ₀, fun β hβge hβ θ₁ θ₂ hneigh L hL o => ?_⟩
  obtain ⟨hθ₁, hθ₂⟩ := hK.2 _ (mem_of_mem_nhds hneigh)
  let S := {p : (ℕ → ℕ+) × (ℕ → ℕ+) × (ℕ → ℕ+) //
      HmsosWindingsConverge p.1 p.2.1 p.2.2 θ₁ θ₂}
  obtain ⟨n, a, b, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  let : Nonempty S := ⟨⟨(n,a,b), hw⟩⟩
  let P (s : S) (k : ℕ) : Measure SosHistoryJointRecord := sosHistoryVolumeJointLaw
    (n := s.val.1 k) (a := s.val.2.1 k) (b := s.val.2.2 k) β hβ o
  let : ∀ s k, IsProbabilityMeasure (P s k) := fun s k =>
    (sosHistoryVolumeJointLaw (n := s.val.1 k) (a := s.val.2.1 k) (b := s.val.2.2 k) β hβ o).property
  have hmarg : ∀ I : Finset SosHistoryJointIndex,
      ∃ M : Measure (∀ i : I, SosHistoryJointValue i.val), IsProbabilityMeasure M ∧
        ∀ s, Tendsto (fun k => jointLimitTV ((P s k).map I.restrict) M) atTop (𝓝 0) := by
    intro I
    let A := unionQuery I
    obtain ⟨ν, ⟨hν, hsuccess, hlim⟩, _⟩ := hwindow β hβge hβ θ₁ θ₂ hneigh L hL o A I.toLeft
    let f := readJointWindow I
    have hf : Measurable f := measurable_of_countable _
    let := hν
    let : IsProbabilityMeasure (ν.map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr hν
    refine ⟨ν.map f, inferInstance, ?_⟩
    rintro ⟨⟨n,a,b⟩,hw⟩
    let N (k : ℕ) := sosHistoryVolumeWindowLaw (n := n k) (a := a k) (b := b k) β hβ o A I.toLeft
    have hn := hlim n a b hw
    let : ∀ k, IsProbabilityMeasure ((P ⟨(n,a,b), hw⟩ k).map I.restrict) := fun k =>
      (Measure.isProbabilityMeasure_map_iff (Finset.measurable_restrict I).aemeasurable).mpr inferInstance
    apply jointLimitTV_tendsto_of_atoms
    intro x
    apply (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) (measure_ne_top _ _)).mp
    have hp : Tendsto (fun k => ((N k).map f).real {x}) atTop (𝓝 ((ν.map f).real {x})) := by
      simp only [map_measureReal_apply hf (measurableSet_singleton x)]
      exact sosHistoryRealEvent_tendsto_of_tv N ν hn (f ⁻¹' {x})
    have hbad : Tendsto (fun k => (N k).real (Set.univ ×ˢ {SosPlanarHistoryObservation.failed}))
        atTop (𝓝 0) := by
      rw [← hsuccess]
      exact sosHistoryRealEvent_tendsto_of_tv N ν hn _
    have he : Tendsto (fun k => (((P ⟨(n,a,b), hw⟩ k).map I.restrict).real {x} -
        ((N k).map f).real {x})) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (fun k => by
          rw [Real.dist_eq, sub_zero]
          exact sosHistoryVolumeJointWindow_error (n := n k) (a := a k) (b := b k) β hβ o I {x}) hbad)
    change Tendsto (fun k => ((P ⟨(n,a,b), hw⟩ k).map I.restrict).real {x}) atTop
      (𝓝 ((ν.map f).real {x}))
    simpa only [sub_add_cancel, zero_add] using he.add hp
  obtain ⟨Q, hQ, hu⟩ := sosHistoryCodeLimit_of_marginalLimits P hmarg
  exact ⟨Q, ⟨hQ.1, fun n a b hw => hQ.2 ⟨(n,a,b), hw⟩⟩,
    fun R hR => hu R ⟨hR.1, fun s => hR.2 s.val.1 s.val.2.1 s.val.2.2 s.property⟩⟩

private theorem sosHistoryJointPalmLimit_on_compactSlopes
    (hlocal : SosConditionalLocalityStatement)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β ≥ β₀, ∀ (hβ : 0 < β)
      (θ₁ θ₂ : ℝ), K ∈ 𝓝 (θ₁, θ₂) →
      ∀ (L : StationaryErgodicLozengeLaw), SosDiagonalReferenceLimit β θ₁ θ₂ L →
      ∀ o : DiagonalPoint,
      ∃! Q : ProbabilityMeasure SosHistoryJointRecord, SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q := by
  obtain ⟨βj, hβj, hj⟩ := sosHistoryVolumeJointLimit_on_compactSlopes hlocal K hK
  obtain ⟨βw, _, hwindow⟩ := sosHistoryVolumeWindowLimits_on_compactSlopes hlocal K hK
  refine ⟨max βj βw, hβj.trans_le (le_max_left _ _), fun β hβge hβ θ₁ θ₂ hneigh L hL o => ?_⟩
  obtain ⟨hθ₁, hθ₂⟩ := hK.2 _ (mem_of_mem_nhds hneigh)
  obtain ⟨μ, ⟨hμ, htv⟩, hu⟩ := hj β ((le_max_left _ _).trans hβge) hβ θ₁ θ₂ hneigh L hL o
  let Q : ProbabilityMeasure SosHistoryJointRecord := ⟨μ, hμ⟩
  obtain ⟨n, a, b, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  refine ⟨Q, sosHistoryJointPalmLimitAt_of_convergence hβ L hL o Q n a b hw htv ?_, ?_⟩
  · intro A
    obtain ⟨ν, ⟨hν, hz, ht⟩, _⟩ := hwindow β ((le_max_right _ _).trans hβge) hβ θ₁ θ₂ hneigh L hL o A ∅
    let := hν
    rw [← hz]
    exact sosHistoryRealEvent_tendsto_of_tv _ ν (ht n a b hw) _
  · intro R hR
    apply Subtype.ext
    exact hu (R : Measure SosHistoryJointRecord) ⟨R.property, hR.localTV⟩

private theorem sosHistoryJoint_stationary_on_compactSlopes
    (hlocal : SosConditionalLocalityStatement)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (hβ : 0 < β)
      (θ₁ θ₂ : ℝ), K ∈ 𝓝 (θ₁, θ₂) →
      ∀ (L : StationaryErgodicLozengeLaw) (o : DiagonalPoint)
      (Q : ProbabilityMeasure SosHistoryJointRecord),
      SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q →
        ∀ u : HexCoord, MeasurePreserving (sosHistoryJointSpatialShift u)
          (Q : Measure SosHistoryJointRecord) Q := by
  obtain ⟨C₀, c, βa, hC₀, hc, ha⟩ := hlocal.annealedTV K hK
  obtain ⟨βs, hs⟩ := eventually_atTop.mp hlocal.scalesAvailable
  let β₀ := max (max βa βs) sosPlanarKernelThreshold
  refine ⟨β₀, ?_⟩
  intro β hβ₀ hβ θ₁ θ₂ hneigh L o Q hQ u
  obtain ⟨hθ₁, hθ₂⟩ := hK.2 _ (mem_of_mem_nhds hneigh)
  have hβp : sosPlanarKernelThreshold ≤ β := (le_max_right _ _).trans hβ₀
  obtain ⟨N, hN⟩ := hs β ((le_max_of_le_left (le_max_right _ _)).trans hβ₀)
  obtain ⟨hβk, N', ha'⟩ := ha β ((le_max_of_le_left (le_max_left _ _)).trans hβ₀)
  obtain ⟨n, a, b, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  apply sosHistoryJoint_stationary_of_windowDifference hβ o n a b Q (hQ.localTV n a b hw) u
  intro I y
  let E : Set SosHistoryJointRecord := I.restrict ⁻¹' {y}
  let τ := sosHistoryJointSpatialShift u
  let U : Finset HexVertex := I.toRight.biUnion id
  let W := U.image (translateHex u)
  let p := o + realHex (-u)
  have hE : MeasurableSet E := (Finset.measurable_restrict I) (measurableSet_singleton y)
  have hτ := (sosHistoryJointSpatialShift_continuous u).measurable
  have he : SosHistoryEventSupportedOn E U := by
    intro x z htil hhist
    have h : I.restrict x = I.restrict z := by
      funext i
      obtain ⟨i, hi⟩ := i
      cases i with
      | inl a => exact htil a
      | inr A =>
        exact hhist A (fun t ht => Finset.mem_biUnion.mpr ⟨A, Finset.mem_toRight.mpr hi, ht⟩)
    change I.restrict x ∈ ({y} : Set _) ↔ I.restrict z ∈ ({y} : Set _)
    rw [h]
  have he' : SosHistoryEventSupportedOn (τ ⁻¹' E) W := by
    intro x z htil hhist
    apply he (τ x) (τ z)
    · exact fun e => htil (translatedEdge u e)
    · intro A hA
      change Option.map _ (x (Sum.inr (A.image (translateHex u)))) =
        Option.map _ (z (Sum.inr (A.image (translateHex u))))
      rw [hhist _ (Finset.image_subset_image hA)]
  obtain ⟨R₁, hR₁⟩ := sosHistoryQuery_eventually_in_halfBall W o
  obtain ⟨R₂, hR₂⟩ := sosHistoryQuery_eventually_in_halfBall U p
  obtain ⟨R₃, hR₃⟩ := sosHistoryQuery_eventually_in_halfBall U o
  let R := max R₁ R₂
  let δ (A : Finset HexVertex) (r : ℕ) :=
    2 * (C₀ * A.card * (Real.exp (-c * β ^ (3/10 : ℝ) * (r+R : ℕ)) +
      Real.exp (-c * historyRadius β * (r+R : ℕ))))
  have hs δA := sosHistoryRadiusError_tendsto β C₀ c hβ hc δA R
  have hδ : Tendsto (fun r => δ W r + δ U r) atTop (𝓝 0) := by
    simpa only [add_zero] using (hs W).add (hs U)
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨r, hr⟩ := (hδ.eventually (Iio_mem_nhds hε)).exists
  let t := r + R
  have ht₁ : R₁ ≤ t := (le_max_left _ _).trans (Nat.le_add_left _ _)
  have ht₂ : R₂ ≤ t := (le_max_right _ _).trans (Nat.le_add_left _ _)
  obtain ⟨m, hm⟩ := exists_nat_ge ((t : ℝ) + max 0 (periodDistance true p o))
  let M := max m R₃
  obtain ⟨Nvol, hvol⟩ := sosPhysicalHistoryVolumeRadius_eventually K hK β M o
  obtain ⟨Nsmall, hsmall⟩ := sosPhysicalRadiusHistoryChart_eventually K hK β t (Nat.cast_nonneg t)
  filter_upwards [windingSlopes_eventually_mem hneigh n a b hw, hw.1.eventually_ge_atTop N, hw.1.eventually_ge_atTop N',
    hw.1.eventually_ge_atTop Nvol, hw.1.eventually_ge_atTop Nsmall]
    with k hk hks hka hkv hkf
  let B := hN (n k) (a k) (b k) hks
  let chart (z : DiagonalPoint) : SosPhysicalHistoryChartSystem (n k) (a k) (b k) β t z :=
    fun m => (hsmall (n k) (a k) (b k) hkf hk (sosPhysicalImageReference m)
      (sosPhysicalImageReference_monotone m) z).some
  obtain ⟨hR, hC⟩ := hvol (n k) (a k) (b k) hkv hk
  let Rvol := sosPhysicalHistoryVolumeRadius (n k) (a k) (b k) β o
  have hV : (M : ℝ) ≤ (Rvol : ℝ) := by exact_mod_cast hR
  have hmV : (m : ℝ) ≤ (Rvol : ℝ) :=
    (show (m : ℝ) ≤ (M : ℝ) by exact_mod_cast le_max_left m R₃).trans hV
  have hrad : (t : ℝ) ≤ (Rvol : ℝ) := by linarith [le_max_left 0 (periodDistance true p o)]
  have hrad' : (t : ℝ) + periodDistance true p o ≤ (Rvol : ℝ) := by
    linarith [le_max_right 0 (periodDistance true p o)]
  have hUbig := (hR₃ Rvol ((le_max_right _ _).trans hR)).1
  have hWbig : ∀ x ∈ W, periodDistance true (triangleCenter x) o ≤ (Rvol : ℝ) + 1 :=
    fun x hx => ((hR₁ t ht₁).1 x hx).trans (by linarith)
  have hWsmall := (hR₁ t ht₁).1
  have hUsmall := (hR₂ t ht₂).1
  let P : Measure SosHistoryJointRecord :=
    sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ o
  let C : Measure SosHistoryJointRecord := sosHistoryChartRecordLaw hβ B.some (chart o)
  let D : Measure SosHistoryJointRecord := sosHistoryChartRecordLaw hβ B.some (chart p)
  have hcross : C.real (τ ⁻¹' E) = D.real E := by
    rw [← map_measureReal_apply hτ hE, sosHistoryChartRecordLaw_map_shift hβ B.some u (chart o) (chart p)]
  have hCF := sosHistoryChartRecordLaw_eventError hβ B hC (chart o)
    (by simpa [periodDistance_eq_orthonormal_dist] using hrad) W hWbig hWsmall (τ ⁻¹' E) (hτ hE) he'
  have hDF := sosHistoryChartRecordLaw_eventError hβ B hC (chart p)
    hrad' U hUbig hUsmall E hE he
  dsimp only at hCF hDF
  have hτC := sosHistoryChartRecordLaw_failure hβ hβp hβk B.some (chart o) W hWsmall
  have hτD := sosHistoryChartRecordLaw_failure hβ hβp hβk B.some (chart p) U hUsmall
  have hbound (A : Finset HexVertex) (z : DiagonalPoint)
      (hz : A.image (quotientHex (diagonalLattice (n k) (a k) (b k))) ⊆
        sosTriangleBall (n k) (a k) (b k) (flatTorusProjection (n k) (a k) (b k) z) (t / (2 : ℝ))) :
      sosImageExpectation β (sosPhysicalImageLocalTV B.some hβk
        (A.image (quotientHex (diagonalLattice (n k) (a k) (b k))))
        (flatTorusProjection (n k) (a k) (b k) z) t) ≤ δ A r := by
    have hb := ha' (n k) (a k) (b k) hka hk B.some
      (A.image (quotientHex (diagonalLattice (n k) (a k) (b k))))
      (flatTorusProjection (n k) (a k) (b k) z) (t : ℝ≥0) hz
    rw [NNReal.coe_natCast] at hb
    have hcard : ((A.image (quotientHex (diagonalLattice (n k) (a k) (b k)))).card : ℝ) ≤ A.card := by
      exact_mod_cast Finset.card_image_le
    apply hb.trans
    change _ ≤ 2 * (C₀ * A.card * (Real.exp (-c * β ^ (3/10 : ℝ) * (t : ℝ)) +
      Real.exp (-c * historyRadius β * (t : ℝ))))
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hC₀.le)
      (show 0 ≤ Real.exp (-c * β ^ (3/10 : ℝ) * (t : ℝ)) +
         Real.exp (-c * historyRadius β * (t : ℝ)) by positivity)
    have hn : 0 ≤ C₀ * A.card * (Real.exp (-c * β ^ (3/10 : ℝ) * (t : ℝ)) +
        Real.exp (-c * historyRadius β * (t : ℝ))) := by positivity
    linarith
  have hCW := hCF.trans (hτC.trans (hbound W o ((hR₁ t ht₁).2 _ _ _)))
  have hDU := hDF.trans (hτD.trans (hbound U p ((hR₂ t ht₂).2 _ _ _)))
  change |C.real (τ ⁻¹' E) - P.real (τ ⁻¹' E)| ≤ δ W r at hCW
  change |D.real E - P.real E| ≤ δ U r at hDU
  change dist |P.real (τ ⁻¹' E) - P.real E| 0 < ε
  rw [Real.dist_eq, sub_zero, abs_abs]
  rw [abs_sub_comm] at hCW
  rw [hcross] at hCW
  exact (abs_sub_le (P.real (τ ⁻¹' E)) (D.real E) (P.real E)).trans_lt
    ((add_le_add hCW hDU).trans_lt hr)

private theorem sosHistoryJoint_mixing_on_compactSlopes
    (hlocal : SosConditionalLocalityStatement)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (hβ : 0 < β)
      (θ₁ θ₂ : ℝ), K ∈ 𝓝 (θ₁, θ₂) →
      ∀ (L : StationaryErgodicLozengeLaw) (o : DiagonalPoint)
      (Q : ProbabilityMeasure SosHistoryJointRecord),
      SosDiagonalReferenceLimit β θ₁ θ₂ L → HmsosMixingLozengeLaw L →
      SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q →
      (∀ u : HexCoord, MeasurePreserving (sosHistoryJointSpatialShift u)
        (Q : Measure SosHistoryJointRecord) Q) →
      SosHistoryJointMixing Q := by
  obtain ⟨C, c, βa, hC, hc, ha⟩ := hlocal.annealedTV K hK
  obtain ⟨C', c', βc, hC', hc', hcov⟩ := sosHistoryVolumeJoint_covariance_of_source hlocal K hK
  obtain ⟨βs, hs⟩ := eventually_atTop.mp hlocal.scalesAvailable
  let β₀ := max (max βa βc) (max βs sosPlanarKernelThreshold)
  refine ⟨β₀, ?_⟩
  intro β hβ₀ hβ θ₁ θ₂ hneigh L o Q hL hmix hQ hstat
  obtain ⟨hθ₁, hθ₂⟩ := hK.2 _ (mem_of_mem_nhds hneigh)
  have hβp : sosPlanarKernelThreshold ≤ β :=
    ((le_max_right βs sosPlanarKernelThreshold).trans (le_max_right _ _)).trans hβ₀
  obtain ⟨Nscale, hscale⟩ := hs β (((le_max_left βs sosPlanarKernelThreshold).trans
    (le_max_right _ _)).trans hβ₀)
  obtain ⟨hβk, Na, ha'⟩ := ha β (((le_max_left βa βc).trans (le_max_left _ _)).trans hβ₀)
  obtain ⟨hβk', Nc, hcov'⟩ := hcov β (((le_max_right βa βc).trans
    (le_max_left _ _)).trans hβ₀) hβ
  obtain ⟨n,a,b,hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  have hsc : ∀ᶠ j in atTop, Nonempty (SosEnlargedCoefficientScales (n j) (a j) (b j) β) :=
    (hw.1.eventually_ge_atTop Nscale).mono fun j hj => hscale _ _ _ hj
  obtain ⟨j₀, hB₀⟩ := hsc.exists
  let B₀ := hB₀.some
  apply sosHistoryJointMixing_of_completeWindow_events β Q hQ.coherent hstat
  intro A W I J S T
  dsimp only
  let E : Set Data := (fun p : Data => (I.restrict p.1,p.2)) ⁻¹' S
  let F : Set Data := (fun p : Data => (J.restrict p.1,p.2)) ⁻¹' T
  let E' := sosHistoryRecordQuery A ⁻¹' E
  let F' := sosHistoryRecordQuery W ⁻¹' F
  have hE : MeasurableSet E :=
    ((Finset.measurable_restrict I).comp measurable_fst |>.prodMk measurable_snd) MeasurableSet.of_discrete
  have hF : MeasurableSet F :=
    ((Finset.measurable_restrict J).comp measurable_fst |>.prodMk measurable_snd) MeasurableSet.of_discrete
  let μQ : Measure SosHistoryJointRecord := Q
  let μ := μQ.map sosHistoryRecordEdgeField
  let P (j : ℕ) := sosHistoryVolumeJointLaw (n := n j) (a := a j) (b := b j) β hβ o
  have hweak : Tendsto P atTop (𝓝 Q) := sosHistoryCode_tendsto_of_cylinderTV (hQ.localTV n a b hw)
  have hEc : IsClopen E' := windowEvent_clopen A I S
  have hFc : IsClopen F' := windowEvent_clopen W J T
  change Tendsto (fun u : HexCoord => μQ.real (E' ∩ sosHistoryJointSpatialShift u ⁻¹' F'))
    cofinite (𝓝 (μQ.real E' * μQ.real F'))
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε / 8
  have hδ : 0 < δ := by positivity
  obtain ⟨RA,hRA⟩ := sosHistoryQuery_eventually_in_halfBall A o
  obtain ⟨RW,hRW⟩ := sosHistoryQuery_eventually_in_halfBall W o
  let R := max RA RW
  have hd := (radiusError_tendsto β C c hβ hc A R).add
    (radiusError_tendsto β C c hβ hc W R)
  rw [add_zero] at hd
  obtain ⟨r, hr⟩ := (hd.eventually (Iio_mem_nhds hδ)).exists
  let t := r + R
  have hAt := hRA t ((le_max_left _ _).trans (Nat.le_add_left _ _))
  have hWt := hRW t ((le_max_right _ _).trans (Nat.le_add_left _ _))
  obtain ⟨s, hs⟩ := ((radiusError_tendsto β C' c' hβ hc' A 0).eventually (Iio_mem_nhds hδ)).exists
  rw [Nat.add_zero] at hs
  let f := sosHistoryCutoffEventMean hβp B₀ o t A I S
  let g := sosHistoryCutoffEventMean hβp B₀ o t W J T
  have hm := sosHistoryCutoffEventMean_mixing_of_source hθ₁ hθ₂ L hL hmix hQ
    hβp B₀ o o t t A W I J S T
  change Tendsto (fun u : HexCoord => jointLimitCovariance μ f.eval
    (fun x => g.eval (x ∘ translatedEdge u))) cofinite (𝓝 0) at hm
  filter_upwards [(Metric.tendsto_nhds.1 hm) δ hδ, sosWindows_eventually_separated A W s] with u hu hsep
  let X := W.image (translateHex u)
  let G := sosHistoryWindowSpatialShift u ⁻¹' F
  let G' := sosHistoryRecordQuery X ⁻¹' G
  let p := o - realHex (-u)
  have hp : p + realHex (-u) = o := sub_add_cancel _ _
  have hG : MeasurableSet G := (sosHistoryWindowSpatialShift_continuous u).measurable hF
  have hpre : G' = sosHistoryJointSpatialShift u ⁻¹' F' := rfl
  have hGc : IsClopen G' := by
    rw [hpre]
    exact hFc.preimage (sosHistoryJointSpatialShift_continuous u)
  have hpres : μQ.real G' = μQ.real F' := by
    rw [hpre, ← map_measureReal_apply (hstat u).measurable hFc.2.measurableSet, (hstat u).map_eq]
  let g₁ := g.reindex (translatedEdge u)
  let avg (k : JointLimitCylinder Edge Bool) (j : ℕ) :=
    sosImageExpectation β (fun M : RootingVolumeTorusTiling (n j) (a j) (b j) =>
      k.eval (hmsosPhysicalReferenceEdgeField M))
  have hv (f' : JointLimitCylinder Edge Bool) :=
    sosHistoryReferenceCylinder_average_tendsto hβ L hL hQ n a b hw f' hsc hβk
  have href : Tendsto (fun j => |avg (f.mul g₁) j - avg f j * avg g₁ j|) atTop
      (𝓝 |jointLimitCovariance μ f.eval (fun x => g.eval (x ∘ translatedEdge u))|) := by
    simpa only [avg, g₁, μ, μQ, jointLimitCovariance, JointLimitCylinder.mul_eval,
      JointLimitCylinder.reindex_eval] using ((hv (f.mul g₁)).sub ((hv f).mul (hv g₁))).abs
  have hprob := ((eventReal_tendsto hweak (E' ∩ G') (hEc.inter hGc)).sub
    ((eventReal_tendsto hweak E' hEc).mul (eventReal_tendsto hweak G' hGc))).abs
  have hsep' := sosProjectedWindows_eventually_separated A X s n a b hw.1 hsep
  obtain ⟨NX, hNX⟩ := sosHistoryQuery_eventually_in_halfBall X o
  obtain ⟨m,hm⟩ := exists_nat_ge ((t : ℝ) + max 0 (periodDistance true p o))
  let M₀ := max (max t NX) m
  obtain ⟨Nvol,hvol⟩ := sosPhysicalHistoryVolumeRadius_eventually K hK β M₀ o
  obtain ⟨Nchart,hchart⟩ := sosPhysicalRadiusHistoryChart_eventually K hK β t (Nat.cast_nonneg _)
  have hbound : ∀ᶠ j in atTop,
      |(P j : Measure SosHistoryJointRecord).real (E' ∩ G') - (P j : Measure SosHistoryJointRecord).real E' *
        (P j : Measure SosHistoryJointRecord).real G'| ≤
      radiusError β C' c' A s + 2 * (radiusError β C c A t + radiusError β C c W t) +
        |avg (f.mul g₁) j - avg f j * avg g₁ j| := by
    filter_upwards [hsc, windingSlopes_eventually_mem hneigh n a b hw, hw.1.eventually_ge_atTop Na, hw.1.eventually_ge_atTop Nc,
      hw.1.eventually_ge_atTop Nvol, hw.1.eventually_ge_atTop Nchart, hsep'] with j hB hj hja hjc hjv hjchart hsepj
    obtain ⟨hR,hV⟩ := hvol (n j) (a j) (b j) hjv hj
    let B := hB.some
    let chart (q : DiagonalPoint) : SosPhysicalHistoryChartSystem (n j) (a j) (b j) β t q :=
      fun m => (hchart (n j) (a j) (b j) hjchart hj (sosPhysicalImageReference m)
        (sosPhysicalImageReference_monotone m) q).some
    let v := sosPhysicalHistoryVolumeRadius (n j) (a j) (b j) β o
    have htv : t ≤ v := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
    have hXv : NX ≤ v := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
    have hmv : (m : ℝ) ≤ (v : ℝ) := by
      exact_mod_cast (le_max_right (max t NX) m).trans hR
    have hpv : (t : ℝ) + periodDistance true p o ≤ (v : ℝ) := by
      linarith [le_max_right (0 : ℝ) (periodDistance true p o)]
    have hov : (t : ℝ) + periodDistance true o o ≤ (v : ℝ) := by
      simpa [periodDistance_eq_orthonormal_dist] using (show (t : ℝ) ≤ (v : ℝ) by exact_mod_cast htv)
    have hAv := (hRA v (((le_max_left _ _).trans (Nat.le_add_left _ _)).trans htv)).1
    have hX := (hNX v hXv).1
    let D : SosPhysicalHistoryChartSystem (n j) (a j) (b j) β t (p + realHex (-u)) :=
      hp.symm ▸ chart o
    have hD : ∀ x ∈ W, periodDistance true (triangleCenter x) (p + realHex (-u)) ≤ (t : ℝ) + 1 :=
      hp.symm ▸ hWt.1
    let mean (U : Finset HexVertex) (V : Set Data) (M : RootingVolumeTorusTiling (n j) (a j) (b j)) :=
      ((sosCompleteHistoryPMF B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M)
        hβk).map (fun h => sosPhysicalHistoryVolumeObservation β o ⟨M,h⟩ U)).toMeasure.real
        {d | (hmsosPhysicalReferenceEdgeField M,d) ∈ V}
    let a₁ (M : RootingVolumeTorusTiling (n j) (a j) (b j)) := f.eval (hmsosPhysicalReferenceEdgeField M)
    let b₁ (M : RootingVolumeTorusTiling (n j) (a j) (b j)) := g₁.eval (hmsosPhysicalReferenceEdgeField M)
    have hfa := sosPhysicalHistoryVolumeKernel_annealedMeanError hB hV (chart o) hβ hβp hβk
      A hAt.1 hov hAv (fun M => {d | (hmsosPhysicalReferenceEdgeField M,d) ∈ E})
    have hgb := sosHistoryVolumeShiftedMean_error_le hβ hβp hβk B₀ hB hV u (chart p) D W J T hpv hD hX
    have hta (U : Finset HexVertex)
        (hU : U.image (quotientHex (diagonalLattice (n j) (a j) (b j))) ⊆
          sosTriangleBall (n j) (a j) (b j) (flatTorusProjection (n j) (a j) (b j) o) (t / (2 : ℝ))) :
        2 * sosImageExpectation β (sosPhysicalImageLocalTV B hβk
          (U.image (quotientHex (diagonalLattice (n j) (a j) (b j))))
          (flatTorusProjection (n j) (a j) (b j) o) t) ≤ radiusError β C c U t := by
      have he := ha' (n j) (a j) (b j) hja hj B
        (U.image (quotientHex (diagonalLattice (n j) (a j) (b j))))
        (flatTorusProjection (n j) (a j) (b j) o) (t : ℝ≥0) hU
      rw [NNReal.coe_natCast] at he
      unfold radiusError
      refine (mul_le_mul_of_nonneg_left he (by norm_num)).trans ?_
      gcongr
      exact_mod_cast Finset.card_image_le
    have hf' : sosImageExpectation β (fun M => |mean A E M - a₁ M|) ≤ radiusError β C c A t := by
      have he (M : RootingVolumeTorusTiling (n j) (a j) (b j)) :=
        sosHistoryCutoffEventMean_eval_on_reference hβp B₀ B M (chart o M) A I S
      simp only [a₁, f, he]
      exact hfa.trans (hta A (hAt.2 _ _ _))
    have hg' : sosImageExpectation β (fun M => |mean X G M - b₁ M|) ≤ radiusError β C c W t := by
      dsimp only at hgb
      rw [hp] at hgb
      exact hgb.trans (hta W (hWt.2 _ _ _))
    have hmeanB (M : RootingVolumeTorusTiling (n j) (a j) (b j)) : |mean A E M| ≤ 1 := by
      unfold mean
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have hb₁ (M : RootingVolumeTorusTiling (n j) (a j) (b j)) : |b₁ M| ≤ 1 :=
      g.eval_bound (hmsosPhysicalReferenceEdgeField M ∘ translatedEdge u)
    have hErr := sosImageCovariance_error_le hβ (mean A E) (mean X G) a₁ b₁ hmeanB hb₁
    dsimp only at hErr
    have he := hcov' (n j) (a j) (b j) hjc hj hB o hV A X (s : ℝ≥0) hAv hX hsepj E G hE hG
    dsimp only at he
    rw [NNReal.coe_natCast] at he
    change |(P j : Measure SosHistoryJointRecord).real (E' ∩ G') -
      (P j : Measure SosHistoryJointRecord).real E' * (P j : Measure SosHistoryJointRecord).real G'| ≤
      _ + |sosImageExpectation β (fun M => mean A E M * mean X G M) -
        sosImageExpectation β (mean A E) * sosImageExpectation β (mean X G)| at he
    have htri := abs_sub_le
      (sosImageExpectation β (fun M => mean A E M * mean X G M) -
        sosImageExpectation β (mean A E) * sosImageExpectation β (mean X G))
      (avg (f.mul g₁) j - avg f j * avg g₁ j) 0
    rw [sub_zero, sub_zero] at htri
    have hfin := htri.trans (add_le_add
      (hErr.trans (mul_le_mul_of_nonneg_left (add_le_add hf' hg') (by norm_num))) le_rfl)
    have hsepBound :
        C' * A.card * (Real.exp (-c' * β ^ (3/10 : ℝ) * (s : ℝ)) +
          Real.exp (-c' * historyRadius β * (s : ℝ))) ≤ radiusError β C' c' A s := by
      unfold radiusError
      have hh : 0 ≤ C' * A.card * (Real.exp (-c' * β ^ (3/10 : ℝ) * (s : ℝ)) +
        Real.exp (-c' * historyRadius β * (s : ℝ))) := by positivity
      linarith
    exact (he.trans (add_le_add hsepBound hfin)).trans_eq (by ring)
  have hlim : |μQ.real (E' ∩ G') - μQ.real E' * μQ.real G'| ≤
      radiusError β C' c' A s + 2 * (radiusError β C c A t + radiusError β C c W t) +
        |jointLimitCovariance μ f.eval (fun x => g.eval (x ∘ translatedEdge u))| :=
    le_of_tendsto_of_tendsto hprob (tendsto_const_nhds.add href) hbound
  rw [Real.dist_eq, sub_zero] at hu
  change radiusError β C c A t + radiusError β C c W t < δ at hr
  change radiusError β C' c' A s < δ at hs
  rw [hpres] at hlim
  rw [Real.dist_eq, ← hpre]
  dsimp only [δ] at *
  linarith

end
end TiltedIsing.Impl.Transfer

public section

namespace TiltedIsing.V2

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical ENNReal

/-- The SOS Palm history supplies one stationary physical coupling for every admissible
winding, with a cold threshold uniform on each compact slope box. -/
theorem sosUniformPhysicalCoupling :
    UniformPhysicalHeightCouplingStatement SosDiagonalReferenceLimit
      SosInteractingWitnessTailStatement (fun β Θ n ↦ sosLaw β n (Θ n).1 (Θ n).2) := by
  intro htail δ hδ _
  let K : Set (ℝ × ℝ) := Set.Icc (δ / 2) (δ⁻¹ + 1) ×ˢ Set.Icc (δ / 2) (δ⁻¹ + 1)
  have hK : CompactPositiveSlopes K :=
    ⟨isCompact_Icc.prod isCompact_Icc, fun _ hp =>
      ⟨(half_pos hδ).trans_le hp.1.1, (half_pos hδ).trans_le hp.2.1⟩⟩
  let hlocal := sosConditionalLocality_of_mixedEnvelopes sosMixedEnvelopes_statement_node htail
  obtain ⟨bp, _, hpalm⟩ := sosHistoryJointPalmLimit_on_compactSlopes hlocal K hK
  obtain ⟨bs, hstationary⟩ := sosHistoryJoint_stationary_on_compactSlopes hlocal K hK
  obtain ⟨bm, hmixing⟩ := sosHistoryJoint_mixing_on_compactSlopes hlocal K hK
  obtain ⟨be, hscale⟩ := eventually_atTop.mp hlocal.scalesAvailable
  obtain ⟨C, c, hC, hc, htailK⟩ :=
    sosPhysicalDisplacementTail_of_componentTail (sosComponentTail_of_interactingWitnessTail htail) K hK
  obtain ⟨bt, htailK⟩ := eventually_atTop.mp htailK
  refine ⟨max (max bp bs) (max bm (max be (max bt 1))), ?_⟩
  intro β hβ hb θ₁ θ₂ hθ₁ hθ₂ L hL hmix
  have hbps := (le_max_left (max bp bs) _).trans hb
  have hbme := (le_max_right (max bp bs) _).trans hb
  have hbet := (le_max_right bm _).trans hbme
  have hbt1 := (le_max_right be _).trans hbet
  have hneigh : K ∈ 𝓝 (θ₁, θ₂) := by
    rw [nhds_prod_eq]
    exact prod_mem_prod (Icc_mem_nhds (by linarith [hθ₁.1]) (by linarith [hθ₁.2]))
      (Icc_mem_nhds (by linarith [hθ₂.1]) (by linarith [hθ₂.2]))
  have hpos₁ := hδ.trans_le hθ₁.1
  have hpos₂ := hδ.trans_le hθ₂.1
  obtain ⟨P, hP, _⟩ := hpalm β ((le_max_left bp bs).trans hbps) hβ θ₁ θ₂ hneigh L hL 0
  have hPstat := hstationary β ((le_max_right bp bs).trans hbps) hβ θ₁ θ₂ hneigh L 0 P hP
  have hPmix := hmixing β ((le_max_left bm _).trans hbme) hβ θ₁ θ₂ hneigh L 0 P hL hmix hP hPstat
  obtain ⟨N, hN⟩ := hscale β ((le_max_left be _).trans hbet)
  obtain ⟨Nt, hNt⟩ := htailK β ((le_max_left bt 1).trans hbt1)
  obtain ⟨n, a, b, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hpos₁ hpos₂
  obtain ⟨j, hj⟩ := (hw.1.eventually_ge_atTop N).exists
  have hR := (hN (n j) (a j) (b j) hj).some.radiusLower
  let μ := sosHistoryPalmTripleLaw P
  have hμ := sosHistoryPalmTripleLaw_localLimit hR hpos₁ hpos₂ hL hP ⟨N, hN⟩
  have herg := sosHistoryPalmTripleLaw_ergodic_of_mixing hR hL hP hPstat hPmix n a b hw
  have hstat := sosPhysicalTripleLocalLimit_stationary β θ₁ θ₂ hβ n a b hw μ hμ
  have hfinite : ∀ᶠ k in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 1 * (n k : ℕ) →
      sosPhysicalTripleMeasure β (n k) (a k) (b k) (sosPhysicalDisplacementTailEvent 0 r) ≤
        ENNReal.ofReal (sosPhysicalDisplacementTailBound β C c r) := by
    filter_upwards [hw.1.eventually_ge_atTop Nt, hw.1.eventually_ge_atTop N,
      windingSlopes_eventually_mem hneigh n a b hw] with k hkt hk hks r hr hrn
    have hrn' : r ≤ (n k : ℕ) := by
      exact_mod_cast (show (r : ℝ) ≤ (n k : ℕ) by simpa using hrn)
    exact hNt (n k) (a k) (b k) hkt hks (hN _ _ _ hk).some r hr hrn'
  obtain ⟨_, _, hmoment⟩ :=
    sosPhysicalJoint_of_localLimit_and_finiteTail θ₁ θ₂ C c 1 hpos₁ hpos₂ hC hc zero_lt_one
  have hm := (hmoment β ((le_max_right bt 1).trans hbt1) n a b hw hfinite μ hμ).2.2 2 (by norm_num)
  let Q := μ.map sosPhysicalReferenceFinal
  have hmap : (Q : Measure _) = (μ : Measure _).map sosPhysicalReferenceFinal := rfl
  have hf := sosPhysicalReferenceFinal_measurable
  have hPalm : (Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map Prod.fst =
      (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight := by
    rw [hmap, Measure.map_map measurable_fst hf]
    exact sosPhysicalTripleLocalLimit_referenceLaw hβ hpos₁ hpos₂ μ hμ L hL
  have hQstat (v : ℤ × ℤ) : MeasurePreserving (hmsosPhysicalPairShift v) (Q : Measure _) Q := by
    have hv := (hmsosPhysicalPairShift_continuous v).measurable
    refine ⟨hv, ?_⟩
    rw [hmap, Measure.map_map hv hf]
    change (μ : Measure _).map (sosPhysicalReferenceFinal ∘ sosPhysicalTripleShift v) = _
    rw [← Measure.map_map hf (hstat v).measurable, (hstat v).map_eq]
  have hsq := sosPhysicalReferenceFinal_square_integrable μ (by
    simpa only [Real.rpow_two] using hm.1)
  refine ⟨Q, hPalm, hQstat, sosPhysicalReferenceFinal_stationaryErgodicDisplacement μ hstat herg,
    hsq, ?_, ?_⟩
  · let d (p : (ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)) : ℝ := hmsosTransferDisplacement p 0
    have hdmeas : Measurable d := by unfold d hmsosTransferDisplacement; fun_prop
    have hd0 : Integrable d (Q : Measure _) := by
      refine (hsq.add (integrable_const 1)).mono' hdmeas.aestronglyMeasurable ?_
      filter_upwards with p
      change ‖d p‖ ≤ d p ^ 2 + 1
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|d p| - 1), sq_abs (d p)]
    intro z
    have hΔ := (hQstat z).integrable_comp_of_integrable hd0
    have heval : Measurable (fun h : ℤ × ℤ → ℤ => (h z : ℝ)) := by fun_prop
    have href := hmsosPalmReferenceHeight_integrable L z
    rw [← hPalm] at href
    have hrefQ := (integrable_map_measure heval.aestronglyMeasurable measurable_fst.aemeasurable).mp href
    refine (hrefQ.add hΔ).congr (Filter.Eventually.of_forall fun p => ?_)
    simp [d, hmsosTransferDisplacement, hmsosPhysicalPairShift, Function.comp_def, Int.cast_sub]
  · intro Θ hΘ
    have hroot : Q.map hmsosPhysicalRootedHeight = μ.map sosPhysicalSelfRoot := by
      apply Subtype.ext
      change ((Q : Measure _).map hmsosPhysicalRootedHeight) = (μ : Measure _).map sosPhysicalSelfRoot
      rw [hmap, Measure.map_map hmsosPhysicalRootedHeight_continuous.measurable hf]
      rfl
    rw [hroot]
    exact sosPhysicalRootedLocalLimit_convergesLocally β θ₁ θ₂ hβ Θ hΘ μ hμ

end TiltedIsing.V2

end
