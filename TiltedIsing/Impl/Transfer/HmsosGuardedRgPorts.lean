-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMarkedEnvelopeStatement
public import TiltedIsing.Impl.RG.CoefficientRgStatementsChildren
public import TiltedIsing.Impl.Transfer.CofinalCoefficientRgApplications
public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgPhysicalWitnessTail
import TiltedIsing.Impl.Hmsos.ConditionalLocalityPlanarKernelIdentification
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgCovariance
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgHeightLaw
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgLocalConvergence
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMarkedEnvelopeTail
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgPeriods
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitOrientationDensities
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmPatch
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance

/-! # HMSOS ports for the guarded coefficient RG statements -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Hmsos
open MeasureTheory Filter Topology
open scoped Classical

noncomputable section

/-- The constant HMSOS family on the enlarged compact slope set. -/
abbrev FH (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :=
  TemperatureIndexedFamily.constant
    (hmsosCoefficientRgFamily (expandedSlopes K hK) (expandedSlopes_positive K hK))

/-- The prescribed slopes belong to the common parameter range of the enlarged family. -/
theorem rangeH (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    K ⊆ (FH K hK).parameterRange :=
  (interfaceLiftFirst_positiveSlopeNeighborhood K hK).choose_spec.2.trans interior_subset

private theorem selectedHeightMeasure_eq
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {β : ℝ} (hβ : β ∈ (hmsosCoefficientRgFamily K hK).betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ K) (n Θ₁ Θ₂ : ℕ+)
    (hdiag : (n, Θ₁, Θ₂) ∈ (hmsosCoefficientRgFamily K hK).diagonalTori)
    (hk : ∃ M : RGTorusPerfectEdgeMatching
        (coefficientRgSelectedDiagonalTorus (hmsosCoefficientRgFamily K hK) n Θ₁ Θ₂ hdiag),
      rgTorusPerfectMatchingOrientationCounts M = coefficientRgDiagonalCounts n Θ₁ Θ₂) :
    coefficientRgSelectedDiagonalSectorHeightMeasure
        (hmsosCoefficientRgFamily K hK) hβ hξ n Θ₁ Θ₂ hdiag hk =
      (hmsosPhysicalMatchingMeasure β n Θ₁ Θ₂).map
        (fun M : PlaneHoneycombMatching => matchingHeight M) := by
  let F := hmsosCoefficientRgFamily K hK
  let T := coefficientRgSelectedDiagonalTorus F n Θ₁ Θ₂ hdiag
  let hT : T ∈ hmsosRgTori K := coefficientRgSelectedDiagonalTorus_mem F n Θ₁ Θ₂ hdiag
  let hL := coefficientRgSelectedDiagonalTorus_lattice F n Θ₁ Θ₂ hdiag
  have hn : T.scale = n := (Classical.choose_spec (F.contains_diagonal _ hdiag)).2.1
  have hp := hmsosRgShapePeriods_eq_of_scale_lattice K T hT n Θ₁ Θ₂ hn hL
  have hh := hmsosCoefficientRgHeightMeasure_eq K hK hβ hξ T hT
  dsimp only at hh
  have hgeneral (p : ℕ+ × ℕ+ × ℕ+)
      (hp : p = hmsosRgShapePeriods T hT)
      (hLp : rgPeriodLattice T.basis = diagonalLattice p.1 p.2.1 p.2.2)
      (hk : ∃ M : RGTorusPerfectEdgeMatching T,
        rgTorusPerfectMatchingOrientationCounts M = coefficientRgDiagonalCounts p.1 p.2.1 p.2.2) :
      coefficientRgDiagonalSectorHeightMeasure F hβ hξ p.1 p.2.1 p.2.2 T hT hLp hk =
        (hmsosPhysicalMatchingMeasure β p.1 p.2.1 p.2.2).map
          (fun M : PlaneHoneycombMatching => matchingHeight M) := by
    subst p
    exact hh hk
  exact hgeneral (n, Θ₁, Θ₂) hp.symm hL hk

private theorem diagonalReferenceLimit_of_coefficientRgLocalLimit
    {K : Set (ℝ × ℝ)} (hK : CompactPositiveSlopes K)
    {β θ₁ θ₂ : ℝ} (hβ : β ∈ (hmsosCoefficientRgFamily K hK).betaRange)
    (hθ : (θ₁, θ₂) ∈ interior K)
    (L : StationaryErgodicLozengeLaw)
    (hlocal : CoefficientRgPrescribedSectorLocalLimit (hmsosCoefficientRgFamily K hK)
      hβ θ₁ θ₂ (interior_subset hθ) L) :
    HmsosDiagonalReferenceLimit β θ₁ θ₂ L := by
  intro hpos n Θ₁ Θ₂ hw
  have hslope : ∀ᶠ k in atTop,
      (((Θ₁ k : ℕ) : ℝ) / (n k : ℕ), ((Θ₂ k : ℕ) : ℝ) / (n k : ℕ)) ∈ K :=
    (hw.2.1.prodMk_nhds hw.2.2).eventually (mem_interior_iff_mem_nhds.mp hθ)
  have hn := hw.1.eventually_ge_atTop 1000
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hn.and hslope)
  let shift (k : ℕ+) := (k : ℕ) + N
  have hshift : Tendsto shift atTop atTop :=
    (tendsto_add_atTop_nat N).comp tendsto_PNat_val_atTop_atTop
  have hd (k : ℕ+) : (n (shift k), Θ₁ (shift k), Θ₂ (shift k)) ∈
      (hmsosCoefficientRgFamily K hK).diagonalTori := hN (shift k) (Nat.le_add_left _ _)
  obtain ⟨hk, hconv⟩ := hlocal (n ∘ shift) (Θ₁ ∘ shift) (Θ₂ ∘ shift) hd
    (hw.1.comp hshift) ⟨hw.2.1.comp hshift, hw.2.2.comp hshift⟩
  have hm : Measurable (fun M : PlaneHoneycombMatching => matchingHeight M) :=
    (continuous_pi fun x => hmsosMatchingHeight_continuous x).measurable
  have hmatch := hmsosMatchingLaw_tendsto_of_heightCylinders
    (fun k : ℕ+ => hmsosPhysicalMatchingLaw β hpos (n (shift k)) (Θ₁ (shift k)) (Θ₂ (shift k)))
    (hmsosLozengeProbabilityLaw L) (l := atTop) (fun A η => by
      let E : Set (HexCoord → ℤ) := {h | ∀ x ∈ A, h x = η x}
      have hE : MeasurableSet E := by
        have he : E = ⋂ x : A, (fun h : HexCoord → ℤ => h x.1) ⁻¹' {η x.1} := by
          ext g
          simp [E]
        rw [he]
        exact MeasurableSet.iInter fun x => (measurable_pi_apply x.1) (measurableSet_singleton _)
      have hfin (k : ℕ+) :
          coefficientRgSelectedDiagonalSectorHeightMeasure
            (hmsosCoefficientRgFamily K hK) hβ (interior_subset hθ)
            (n (shift k)) (Θ₁ (shift k)) (Θ₂ (shift k)) (hd k) (hk k) E =
          (hmsosPhysicalMatchingMeasure β (n (shift k)) (Θ₁ (shift k)) (Θ₂ (shift k)))
            {M | ∀ x ∈ A, matchingHeight M x = η x} := by
        rw [selectedHeightMeasure_eq K hK hβ (ξ := (θ₁, θ₂)) (interior_subset hθ)
          _ _ _ (hd k) (hk k), Measure.map_apply hm hE]
        rfl
      have hinf : (hmsosDiagonalHeightLaw L : Measure _) E =
          (hmsosLozengeProbabilityLaw L : Measure PlaneHoneycombMatching) {M | ∀ x ∈ A, matchingHeight M x = η x} := by
        unfold hmsosDiagonalHeightLaw
        rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm hE]
        rfl
      have hh := hconv A η
      change Tendsto (fun k : ℕ+ =>
        coefficientRgSelectedDiagonalSectorHeightMeasure
          (hmsosCoefficientRgFamily K hK) hβ (ξ := (θ₁, θ₂)) (interior_subset hθ)
          (n (shift k)) (Θ₁ (shift k)) (Θ₂ (shift k)) (hd k) (hk k) E)
        atTop (𝓝 ((hmsosDiagonalHeightLaw L : Measure (HexCoord → ℤ)) E)) at hh
      simp_rw [hfin, hinf] at hh
      exact hh)
  have hobsc : Continuous (hmsosDiagonalMatchingObservation :
      PlaneHoneycombMatching → PhysicalPalmDiagonalData PUnit.{1}) :=
    hmsosDiagonalMatchingObservation_continuous
  have hobs := ((ProbabilityMeasure.continuous_map hobsc).tendsto
    (hmsosLozengeProbabilityLaw L)).comp hmatch
  apply (tendsto_add_atTop_iff_nat N).mp
  apply PNat.tendsto_comp_val_iff.mp
  apply hobs.congr'
  filter_upwards with k
  apply Subtype.ext
  change ((hmsosPhysicalMatchingLaw β hpos (n (shift k)) (Θ₁ (shift k)) (Θ₂ (shift k))).map
      hmsosDiagonalMatchingObservation : Measure (PhysicalPalmDiagonalData PUnit.{1})) = _
  rw [ProbabilityMeasure.toMeasure_map]
  exact hmsosPhysicalMatchingMeasure_map β hpos (n (shift k)) (Θ₁ (shift k)) (Θ₂ (shift k))

private theorem diagonalReferenceLimit_unique
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    {R L : StationaryErgodicLozengeLaw}
    (hR : HmsosDiagonalReferenceLimit β θ₁ θ₂ R)
    (hL : HmsosDiagonalReferenceLimit β θ₁ θ₂ L) :
    R = L := by
  obtain ⟨n, a, b, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  have hobs := tendsto_nhds_unique (hR hβ n a b hw) (hL hβ n a b hw)
  have hmaps := congrArg (fun P : ProbabilityMeasure (PhysicalPalmDiagonalData PUnit.{1}) =>
    P.toMeasure.map (Prod.fst : PhysicalPalmDiagonalData PUnit.{1} → HmsosRawReference)) hobs
  simp only [ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_fst hmsosDiagonalMatchingObservation_continuous.measurable] at hmaps
  have hm := hmsosRawMatchingObservation_isClosedEmbedding.measurableEmbedding.map_injective hmaps
  change R.measure = L.measure at hm
  cases R
  cases L
  cases hm
  rfl

/-- Apply the guarded clauses (i)–(ii) to the family on the enlarged compact set. -/
theorem HmsosClausesPort :
    ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      CoefficientRgEnvelopeStatement →
        CoefficientRgClausesOneTwo (FH K hK) K (rangeH K hK) :=
  fun K hK hE =>
    (hE (FH K hK) K hK (rangeH K hK) (hmsosCoefficientRgFamily_diagonalGuard K hK).1).1

/-- Identify the diagonal GFF and reference limit from the same prescribed-sector witness. -/
theorem HmsosDiagonalPort : CoefficientRgEnvelopeStatement → HmsosDiagonalGffStatement := by
  intro hE θ₁ θ₂ hθ₁ hθ₂
  let K : Set (ℝ × ℝ) := {(θ₁, θ₂)}
  have hK : CompactPositiveSlopes K := by
    refine ⟨isCompact_singleton, ?_⟩
    rintro _ rfl
    exact ⟨hθ₁, hθ₂⟩
  have hθ : (θ₁, θ₂) ∈ K := Set.mem_singleton _
  have hInterior := (interfaceLiftFirst_positiveSlopeNeighborhood K hK).choose_spec.2 hθ
  obtain ⟨_, _, _, _, _, β₀, hβ₀, hlocal⟩ := HmsosClausesPort K hK hE
  let D := hmsosRgVerifiedCore (expandedSlopes K hK) (expandedSlopes_positive K hK)
  refine ⟨max β₀ D.betaThreshold, hβ₀.trans_le (le_max_left _ _), fun β hge => ?_⟩
  have hb : β ∈ ((FH K hK).slice β).betaRange := (le_max_right _ _).trans hge
  obtain ⟨L, hmix, hρ, hsector, _, _, _, aStar, dispersion, Ld, _, hcov, _, hgff⟩ :=
    (hlocal β ((le_max_left _ _).trans hge) hb θ₁ θ₂ hθ).exists
  refine ⟨L, hmix, diagonalReferenceLimit_of_coefficientRgLocalLimit
    (expandedSlopes_positive K hK) hb hInterior L hsector, ?_, aStar, dispersion.AD, Ld, hcov, hgff⟩
  intro i
  rw [hρ i]
  fin_cases i <;> rfl

local instance hmsosEnvelopeTailMatchingsFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-- Use the sector branch of the bound for the actual six-class HMSOS witness event. -/
theorem HmsosTailPort : CoefficientRgEnvelopeStatement → HmsosPhysicalReferenceWitnessTail := by
  intro hE K hK
  let J := expandedSlopes K hK
  let hJ := expandedSlopes_positive K hK
  let F := hmsosCoefficientRgFamily J hJ
  let D := hmsosRgVerifiedCore J hJ
  let marked := hmsosCoefficientRgMarkedEnvelopeFamily J hJ
  let W : CoefficientRgCompactLiquidWeightSet :=
    ⟨{equalLiquidWeights}, by rw [Set.image_singleton]; exact isCompact_singleton⟩
  let markedFamily : CoefficientRgMarkedEnvelopeFamily (FH K hK) :=
    { slice := fun _ => marked
      epsilonMarked_tendsto_zero := marked.epsilonMarked_tendsto_zero
      markedRadius_tendsto_top := marked.markedRadius_tendsto_top }
  obtain ⟨C, c, β₀, hC, hc, _, htail⟩ :=
    (hE (FH K hK) K hK (rangeH K hK)
      (hmsosCoefficientRgFamily_diagonalGuard K hK).1).2 W markedFamily
  have ht := eventually_ge_atTop (max β₀ D.betaThreshold)
  obtain ⟨cW, hcW, hw⟩ := hmsosPhysicalReconstructionWitnessProbability_le_coefficientRg J hJ
  obtain ⟨d, hd, hsys⟩ := hmsosConditionalLocality_systoleLowerBound K hK
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [ht, hw] with β hb ⟨hR, hW⟩
  have hβ : β ∈ F.betaRange := (le_max_right _ _).trans hb
  obtain ⟨N, hBound⟩ := htail β ((le_max_left _ _).trans hb) hβ
  refine ⟨hR, max (max N 1000) ⌈historyRadius β / (cW * d)⌉₊, ?_⟩
  intro n Θ₁ Θ₂ hn hsl x s hs
  have hn₀ := (le_max_left (max N 1000) _).trans hn
  have hn₁ : N ≤ (n : ℕ) := (le_max_left _ _).trans hn₀
  have hn₂ : 1000 ≤ (n : ℕ) := (le_max_right _ _).trans hn₀
  have hr : historyRadius β / (cW * d) ≤ (n : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (le_max_right (max N 1000) _).trans hn
  have hsyst : historyRadius β ≤ cW * flatTorusSystole n Θ₁ Θ₂ := by
    calc
      historyRadius β ≤ (n : ℝ) * (cW*d) := (div_le_iff₀ (mul_pos hcW hd)).mp hr
      _ = cW * (d * (n : ℕ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsys n Θ₁ Θ₂ hsl) hcW.le
  have hdiag : (n, Θ₁, Θ₂) ∈ F.diagonalTori := ⟨hn₂, rangeH K hK hsl⟩
  let T := coefficientRgSelectedDiagonalTorus F n Θ₁ Θ₂ hdiag
  have hT : T ∈ F.tori := coefficientRgSelectedDiagonalTorus_mem F n Θ₁ Θ₂ hdiag
  have hscale : T.scale = n := (Classical.choose_spec (F.contains_diagonal _ hdiag)).2.1
  have hL := coefficientRgSelectedDiagonalTorus_lattice F n Θ₁ Θ₂ hdiag
  obtain ⟨hk, hN⟩ := hBound.2 n Θ₁ Θ₂ hn₁ hsl hdiag
  let p := hmsosRgShapePeriods T hT
  have hp : p = (n, Θ₁, Θ₂) :=
    hmsosRgShapePeriods_eq_of_scale_lattice J T hT n Θ₁ Θ₂ hscale hL
  have hphys : ∀ y : QuotientHexVertex (diagonalLattice p.1 p.2.1 p.2.2),
      hmsosPhysicalReferenceWitnessProbability β hR y s ≤
        C * Real.exp (-c * max (s : ℝ) (historyBudget β)) := by
    intro y
    let e := rgQuotientVertexEquiv (hmsosRgShapePeriods_lattice T hT)
    have hsyst' : historyRadius β ≤ cW * flatTorusSystole p.1 p.2.1 p.2.2 := by
      rw [hp]
      exact hsyst
    have hcompare := hW hβ T hT (e.symm y) s hsyst'
    change hmsosPhysicalReferenceWitnessProbability β hR (e (e.symm y)) s ≤
      interactingWitnessSectorProbability
        ((hmsosRgAdmissible J hJ).torusCoefficient β () T hT)
        (physicalTorusOrientationCounts p.1 p.2.1 p.2.2)
        (hmsosRgSixClassWitnessFamily J hJ β T hT) (e.symm y) s at hcompare
    have hcounts :=
      congrArg (fun t : ℕ+ × ℕ+ × ℕ+ => physicalTorusOrientationCounts t.1 t.2.1 t.2.2) hp
    rw [e.apply_symm_apply, hcounts] at hcompare
    have hξ : (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ F.parameterRange :=
      rangeH K hK hsl
    have hprob := hN (e.symm y) s hs
    change coefficientRgPMFEventMass
      (coefficientRgSectorLaw F hβ hξ T hT
        (coefficientRgDiagonalCounts n Θ₁ Θ₂) hk)
      (fun M => interactingWitnessEvent (marked.marked β _ T hT) (e.symm y) s M.1) ≤
        C * Real.exp (-c * max (s : ℝ) (historyBudget β)) at hprob
    have hEvent := coefficientRgSectorEventMass_eq_witnessProbability_of_envelopeBounds
      F hβ hξ T hT (coefficientRgDiagonalCounts n Θ₁ Θ₂) hk marked (e.symm y) s
    rw [hEvent, coefficientRgDiagonalCounts_eq_physical] at hprob
    change interactingWitnessSectorProbability
      ((hmsosRgAdmissible J hJ).torusCoefficient β () T hT)
      (physicalTorusOrientationCounts n Θ₁ Θ₂)
      (hmsosRgSixClassWitnessFamily J hJ β T hT) (e.symm y) s ≤
        C * Real.exp (-c * max (s : ℝ) (historyBudget β)) at hprob
    exact hcompare.trans hprob
  have hphys' := congrArg (fun q : ℕ+ × ℕ+ × ℕ+ =>
    ∀ y : QuotientHexVertex (diagonalLattice q.1 q.2.1 q.2.2),
      hmsosPhysicalReferenceWitnessProbability β hR y s ≤
        C * Real.exp (-c * max (s : ℝ) (historyBudget β))) hp
  exact (hphys' ▸ hphys) x

/-- Apply covariance at the matched parameters and canonical weight from the envelope.
Uniqueness of the physical reference limit identifies every law in the HMSOS conclusion. -/
theorem HmsosCovariancePort : CoefficientRgEnvelopeStatement →
    CoefficientRgHeightCovarianceLimitStatement → HmsosHeightCovarianceLimitStatement := by
  intro hE hV θ₁ θ₂ hθ₁ hθ₂
  let K : Set (ℝ × ℝ) := {(θ₁, θ₂)}
  have hK : CompactPositiveSlopes K := by
    refine ⟨isCompact_singleton, ?_⟩
    rintro _ rfl
    exact ⟨hθ₁, hθ₂⟩
  have hθ : (θ₁, θ₂) ∈ K := Set.mem_singleton _
  have hInterior := (interfaceLiftFirst_positiveSlopeNeighborhood K hK).choose_spec.2 hθ
  obtain ⟨_, _, _, _, parameters, β₁, _, hlocal⟩ := HmsosClausesPort K hK hE
  obtain ⟨β₂, _, hcovβ⟩ := hV (FH K hK) K hK (rangeH K hK)
    (hmsosCoefficientRgFamily_diagonalGuard K hK).1 parameters
  let D := hmsosRgVerifiedCore (expandedSlopes K hK) (expandedSlopes_positive K hK)
  refine ⟨max (max β₁ β₂) D.betaThreshold, fun β hβ hge R hR => ?_⟩
  have hb : β ∈ ((FH K hK).slice β).betaRange := (le_max_right _ _).trans hge
  have hge' := (le_max_left (max β₁ β₂) D.betaThreshold).trans hge
  obtain ⟨L, hmix, _, hsector, w, hcanonical, _, _, dispersion, _, hmatched, _⟩ :=
    (hlocal β ((le_max_left _ _).trans hge') hb θ₁ θ₂ hθ).exists
  have hL := diagonalReferenceLimit_of_coefficientRgLocalLimit
    (expandedSlopes_positive K hK) hb hInterior L hsector
  rw [diagonalReferenceLimit_unique hβ hθ₁ hθ₂ hR hL]
  obtain ⟨aStar, Ld, hparams, hvariance, htight⟩ :=
    hcovβ β ((le_max_right _ _).trans hge') hb θ₁ θ₂ hθ
      L hmix hsector w hcanonical dispersion hmatched
  exact ⟨aStar, dispersion.AD, Ld, hparams.1, hparams.2.1,
    heightCovarianceLimit_of_coefficientRgCovariance L aStar dispersion.AD Ld
      hparams hvariance htight⟩

/-- The three physical inputs to the batch-40 HMSOS consumer. -/
theorem HmsosPhysicalPorts : CoefficientRgEnvelopeStatement →
    CoefficientRgHeightCovarianceLimitStatement → HmsosDiagonalGffStatement ∧
      HmsosPhysicalReferenceWitnessTail ∧ HmsosHeightCovarianceLimitStatement :=
  fun hE hV => ⟨HmsosDiagonalPort hE, HmsosTailPort hE, HmsosCovariancePort hE hV⟩

end
end TiltedIsing.Impl.Transfer
end
