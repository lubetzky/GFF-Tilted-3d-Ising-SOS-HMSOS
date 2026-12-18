-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosCoefficientRgObligations
import TiltedIsing.Impl.Transfer.SosNativeSectorWeights
import TiltedIsing.Impl.RG.InterfaceSectorHeightIdentification
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgHeightLaw
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgLocalConvergence
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmPatch
import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryPalmAveraging

/-! # Prescribed-sector identification for the native SOS family -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing Lozenge Transfer Sos MeasureTheory Filter Topology
open scoped Classical ENNReal

noncomputable section

private abbrev sosPhysicalPlaneMatching {n a b : ℕ+} (M : RootingVolumeTorusTiling n a b) :
    PlaneHoneycombMatching :=
  hmsosMatchingForgetPeriods (physicalMatchingEquiv n a b M.1)

private abbrev sosSectorPlaneMatching {T : RGTorusShape} {n a b : ℕ+}
    (hL : rgPeriodLattice T.basis = diagonalLattice n a b)
    (M : RGTorusPerfectEdgeMatching T) : PlaneHoneycombMatching :=
  hmsosMatchingForgetPeriods
    (physicalMatchingEquiv n a b (coefficientRgPhysicalMatchingEquiv n a b hL M))

private def sosSectorMatchingLaw
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    {n a b : ℕ+} {T : RGTorusShape} (hT : T ∈ F.tori)
    (hL : rgPeriodLattice T.basis = diagonalLattice n a b)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M = coefficientRgDiagonalCounts n a b) :
    ProbabilityMeasure PlaneHoneycombMatching :=
  ⟨((coefficientRgSectorLaw F hβ hξ T hT (coefficientRgDiagonalCounts n a b) hk).map
    (sosSectorPlaneMatching hL)).toMeasure, inferInstance⟩

private theorem sosSectorMatchingLaw_height
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    {n a b : ℕ+} {T : RGTorusShape} (hT : T ∈ F.tori)
    (hL : rgPeriodLattice T.basis = diagonalLattice n a b)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M = coefficientRgDiagonalCounts n a b) :
    (sosSectorMatchingLaw F hβ hξ hT hL hk : Measure PlaneHoneycombMatching).map
        (fun M => matchingHeight M) =
      coefficientRgDiagonalSectorHeightMeasure F hβ hξ n a b T hT hL hk := by
  have hm : Measurable (fun M : PlaneHoneycombMatching => matchingHeight M) :=
    (continuous_pi fun z => hmsosMatchingHeight_continuous z).measurable
  have hi : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v) := by
    rw [hL]
    exact quotientNeighbor_injective_positive n a b
  let Q := coefficientRgSectorLaw F hβ hξ T hT (coefficientRgDiagonalCounts n a b) hk
  change (Q.map (sosSectorPlaneMatching hL)).toMeasure.map
      (fun M : PlaneHoneycombMatching => matchingHeight M) =
    (Q.map (fun M => rgTorusPerfectMatchingRootedHeight M hi)).toMeasure
  rw [PMF.toMeasure_map _ _ hm, PMF.map_comp]
  apply congrArg (fun f => (Q.map f).toMeasure)
  funext M
  exact (coefficientRgPhysicalMatchingEquiv_rootedHeight n a b hL M hi).symm

private theorem sosHistoryPartition_ofReal {n a b : ℕ+} {β : ℝ} (hβ : 0 < β)
    (M : RootingVolumeTorusTiling n a b) :
    (∑' h : twoStepHistory n a b (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M), ENNReal.ofReal (Real.exp (-β * h.excess))) =
      ENNReal.ofReal (physicalSosMatchingPartition β M) := by
  let e := sosPhysicalMatchingFiberHistoryEquiv M
  let w := fun S : PhysicalSosMatchingFiber n a b M => physicalSosHeightWeight β S.1
  have hw (h : twoStepHistory n a b (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M)) : w (e h) = Real.exp (-β * h.excess) :=
    sosPhysicalMatchingFiberOfHistory_weight M β h
  simp_rw [← hw]
  rw [e.tsum_eq (fun S => ENNReal.ofReal (w S)),
    ← ENNReal.ofReal_tsum_of_nonneg (fun S => show 0 ≤ w S from Real.exp_nonneg _)
      ((physicalSos_partition_ratio β hβ n a b).1 M)]
  rfl

private theorem sosPhysicalDiagonalMeasure_apply {n a b : ℕ+} {β : ℝ}
    (hβ : 0 < β) (E : Set (PhysicalPalmDiagonalData PUnit.{1})) (hE : MeasurableSet E) :
    sosPhysicalDiagonalMeasure β (fun _ : PhysicalSosDiagonalOrbit n a b => PUnit.unit) E =
      (ENNReal.ofReal (physicalSosDiagonalPartition β n a b))⁻¹ *
        ∑' M : RootingVolumeTorusTiling n a b,
          ENNReal.ofReal (physicalSosMatchingPartition β M) *
            E.indicator 1 (hmsosDiagonalMatchingObservation (sosPhysicalPlaneMatching M)) := by
  let e := sosPhysicalDiagonalHistoryEquiv n a b
  unfold sosPhysicalDiagonalMeasure
  rw [← Measure.sum_comp_equiv e, Measure.smul_apply, Measure.sum_apply _ hE]
  simp only [Function.comp_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE]
  rw [ENNReal.tsum_sigma']
  congr 1
  apply tsum_congr
  intro M
  have hobs (h : twoStepHistory n a b (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M)) :
      sosPhysicalDiagonalObservation (fun _ => PUnit.unit) (e ⟨M,h⟩) =
        hmsosDiagonalMatchingObservation (sosPhysicalPlaneMatching M) :=
    Prod.ext (sosHistoryEdgeField (fun _ => PUnit.unit) ⟨M,h⟩) (Subsingleton.elim _ _)
  calc
    _ = ∑' h : twoStepHistory n a b (sosPhysicalImageReference M)
        (sosPhysicalImageReference_monotone M),
        ENNReal.ofReal (Real.exp (-β * h.excess)) *
          E.indicator 1 (hmsosDiagonalMatchingObservation (sosPhysicalPlaneMatching M)) := by
      apply tsum_congr
      intro h
      rw [hobs h, sosPhysicalDiagonalHistoryEquiv_weight β ⟨M,h⟩]
    _ = _ := by rw [ENNReal.tsum_mul_right, sosHistoryPartition_ofReal hβ M]

private theorem sosSectorMatchingLaw_observation_of_weight
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hb : β ∈ F.betaRange) (hβ : 0 < β)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    {n a b : ℕ+} {T : RGTorusShape} (hT : T ∈ F.tori)
    (hL : rgPeriodLattice T.basis = diagonalLattice n a b)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M = coefficientRgDiagonalCounts n a b)
    (hw : ∀ M : RootingVolumeTorusTiling n a b,
      rgTorusPatternCompletion (F.torusCoefficient β ξ T hT)
        (coefficientRgPhysicalSectorEquiv n a b hL M).1.1 = physicalSosMatchingPartition β M) :
    (sosSectorMatchingLaw F hb hξ hT hL hk).map
        (hmsosDiagonalMatchingObservation : _ → PhysicalPalmDiagonalData PUnit.{1}) =
      sosPhysicalDiagonalLaw β hβ (fun _ : PhysicalSosDiagonalOrbit n a b => PUnit.unit) := by
  let k := coefficientRgDiagonalCounts n a b
  let S : Set (RGTorusPerfectEdgeMatching T) :=
    {M | rgTorusPerfectMatchingOrientationCounts M = physicalTorusOrientationCounts n a b}
  let e : RootingVolumeTorusTiling n a b ≃ S := coefficientRgPhysicalSectorEquiv n a b hL
  let w (M : RGTorusPerfectEdgeMatching T) :=
    ENNReal.ofReal (rgTorusPatternCompletion (F.torusCoefficient β ξ T hT) M.1)
  let v (M : RootingVolumeTorusTiling n a b) := ENNReal.ofReal (physicalSosMatchingPartition β M)
  let Q := coefficientRgSectorLaw F hb hξ T hT k hk
  let o : RGTorusPerfectEdgeMatching T → PhysicalPalmDiagonalData PUnit.{1} :=
    hmsosDiagonalMatchingObservation ∘ sosSectorPlaneMatching hL
  have hweight : coefficientRgSectorWeight F hb hξ T hT k = S.indicator w := by
    funext M
    simp only [coefficientRgSectorWeight, k, coefficientRgDiagonalCounts_eq_physical,
      Set.indicator_apply]
    rfl
  have hw' (M : RootingVolumeTorusTiling n a b) : w (e M).1 = v M :=
    congrArg ENNReal.ofReal (hw M)
  have hZ : (∑' M : RGTorusPerfectEdgeMatching T, S.indicator w M) =
      ENNReal.ofReal (physicalSosDiagonalPartition β n a b) := by
    rw [← tsum_subtype S w, ← e.tsum_eq (fun M : S => w M.1),
      sosDiagonal_normalizer_eq_matchingSum β hβ]
    simp_rw [hw']
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun M => tsum_nonneg fun _ => Real.exp_nonneg _)
      (physicalSos_partition_ratio β hβ n a b).2.1).symm
  have hview (M : RootingVolumeTorusTiling n a b) :
      o (e M).1 = hmsosDiagonalMatchingObservation (sosPhysicalPlaneMatching M) := by
    have hMe : coefficientRgPhysicalMatchingEquiv n a b hL (e M).1 = M.1 :=
      (coefficientRgPhysicalMatchingEquiv n a b hL).apply_symm_apply M.1
    exact congrArg (fun m => hmsosDiagonalMatchingObservation
      (hmsosMatchingForgetPeriods (physicalMatchingEquiv n a b m))) hMe
  apply Subtype.ext
  change ((sosSectorMatchingLaw F hb hξ hT hL hk).map hmsosDiagonalMatchingObservation :
    Measure (PhysicalPalmDiagonalData PUnit.{1})) =
      sosPhysicalDiagonalMeasure β (fun _ : PhysicalSosDiagonalOrbit n a b => PUnit.unit)
  rw [ProbabilityMeasure.toMeasure_map]
  change ((Q.map (sosSectorPlaneMatching hL)).toMeasure).map hmsosDiagonalMatchingObservation =
    sosPhysicalDiagonalMeasure β (fun _ : PhysicalSosDiagonalOrbit n a b => PUnit.unit)
  rw [PMF.toMeasure_map _ _ hmsosDiagonalMatchingObservation_continuous.measurable, PMF.map_comp]
  ext E hE
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hE,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, sosPhysicalDiagonalMeasure_apply hβ E hE]
  have hterm (M : RGTorusPerfectEdgeMatching T) :
      (o ⁻¹' E).indicator Q M =
        (ENNReal.ofReal (physicalSosDiagonalPartition β n a b))⁻¹ *
          S.indicator (fun M => w M * E.indicator 1 (o M)) M := by
    have hQ : Q M = S.indicator w M * (ENNReal.ofReal (physicalSosDiagonalPartition β n a b))⁻¹ := by
      change coefficientRgSectorLaw F hb hξ T hT k hk M = _
      rw [coefficientRgSectorLaw, PMF.normalize_apply, hweight, hZ]
    by_cases hm : M ∈ S <;> by_cases ho : o M ∈ E <;>
      simp [hQ, Set.indicator_apply, hm, ho, mul_comm]
  change (∑' M, (o ⁻¹' E).indicator Q M) = _
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ← tsum_subtype S, ← e.tsum_eq (fun M : S =>
    w M.1 * E.indicator 1 (o M.1))]
  simp only [hw', hview, v]

/-- The exact sector conclusion identifies the SOS image limit for every native
marked presentation (Theorem 5.1 [`thm:coefficient-rg`]).
The temperature threshold precedes the slope and the winding sequence. -/
theorem sosSectorIdentification : ∀ K hK (P : SosMarked K hK), SosSectorIdentification P := by
  intro K hK P
  obtain ⟨U, hU, hdiag⟩ := P.native.2.1
  have hKU := subset_interior_iff_mem_nhdsSet.mpr hU
  filter_upwards [hdiag, sosNativeSectorWeight P.native] with β ⟨N, hN⟩ ⟨W, hW⟩
  intro hb x y hx ν hlocal hβ n a b hw
  have hslope : ∀ᶠ k in atTop,
      (((a k : ℕ) : ℝ) / (n k : ℕ), ((b k : ℕ) : ℝ) / (n k : ℕ)) ∈ U :=
    (hw.2.1.prodMk_nhds hw.2.2).eventually (mem_interior_iff_mem_nhds.mp (hKU hx))
  obtain ⟨j, hj⟩ := eventually_atTop.mp
    ((hw.1.eventually_ge_atTop (max N W)).and hslope)
  let shift (i : ℕ+) : ℕ := (i : ℕ) + j
  have hshift : Tendsto shift atTop atTop :=
    (tendsto_add_atTop_nat j).comp tendsto_PNat_val_atTop_atTop
  have hlarge (i : ℕ+) := hj (shift i) (Nat.le_add_left _ _)
  let F := P.D.slice β
  have hd (i : ℕ+) : (n (shift i), a (shift i), b (shift i)) ∈ F.diagonalTori :=
    hN _ _ _ ((le_max_left _ _).trans (hlarge i).1) (hlarge i).2
  obtain ⟨hk,hconv⟩ := hlocal (n ∘ shift) (a ∘ shift) (b ∘ shift) hd
    (hw.1.comp hshift) ⟨hw.2.1.comp hshift, hw.2.2.comp hshift⟩
  let hξ := coefficientRgSlopeMemSlice P.native.1 hx β
  let Q (i : ℕ+) := sosSectorMatchingLaw F hb hξ
    (coefficientRgSelectedDiagonalTorus_mem F _ _ _ (hd i))
    (coefficientRgSelectedDiagonalTorus_lattice F _ _ _ (hd i)) (hk i)
  have hq := hmsosMatchingLaw_tendsto_of_heightCylinders Q (hmsosLozengeProbabilityLaw ν)
    (l := atTop) (fun A η => by
      let E : Set (HexCoord → ℤ) := {h | ∀ x ∈ A, h x = η x}
      have hE : MeasurableSet E := by
        have he : E = ⋂ x : A, (fun h : HexCoord → ℤ => h x.1) ⁻¹' {η x.1} := by
          ext g
          simp [E]
        rw [he]
        exact MeasurableSet.iInter fun x => (measurable_pi_apply x.1) (measurableSet_singleton _)
      have hm : Measurable (fun M : PlaneHoneycombMatching => matchingHeight M) :=
        (continuous_pi fun z => hmsosMatchingHeight_continuous z).measurable
      have hfin (i : ℕ+) :
          coefficientRgSelectedDiagonalSectorHeightMeasure F hb hξ
              (n (shift i)) (a (shift i)) (b (shift i)) (hd i) (hk i) E =
            (Q i : Measure PlaneHoneycombMatching) {M | ∀ x ∈ A, matchingHeight M x = η x} := by
        rw [coefficientRgSelectedDiagonalSectorHeightMeasure, ← sosSectorMatchingLaw_height,
          Measure.map_apply hm hE]
        rfl
      have hinf : (hmsosDiagonalHeightLaw ν : Measure _) E =
          (hmsosLozengeProbabilityLaw ν : Measure PlaneHoneycombMatching)
            {M | ∀ x ∈ A, matchingHeight M x = η x} := by
        unfold hmsosDiagonalHeightLaw
        rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm hE]
        rfl
      have h := hconv A η
      change Tendsto (fun i : ℕ+ =>
        coefficientRgSelectedDiagonalSectorHeightMeasure F hb hξ
          (n (shift i)) (a (shift i)) (b (shift i)) (hd i) (hk i) E)
        atTop (𝓝 ((hmsosDiagonalHeightLaw ν : Measure _) E)) at h
      simpa only [hfin, hinf] using h)
  have ho := ((ProbabilityMeasure.continuous_map hmsosDiagonalMatchingObservation_continuous).tendsto
    (hmsosLozengeProbabilityLaw ν)).comp hq
  apply (tendsto_add_atTop_iff_nat j).mp
  apply PNat.tendsto_comp_val_iff.mp
  apply ho.congr'
  filter_upwards with i
  exact sosSectorMatchingLaw_observation_of_weight F hb hβ hξ
    (coefficientRgSelectedDiagonalTorus_mem F _ _ _ (hd i))
    (coefficientRgSelectedDiagonalTorus_lattice F _ _ _ (hd i)) (hk i)
    (hW _ _ _ ((le_max_right _ _).trans (hlarge i).1) (hd i) (x,y))

end

end TiltedIsing.Impl.RG.Weak51

end
