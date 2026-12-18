-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSelectedHeight
public import TiltedIsing.Impl.Transfer.HmsosReduction
import all TiltedIsing.Impl.Transfer.HmsosLeafMatchedSector
import all TiltedIsing.Impl.Transfer.HmsosMilestoneBLeaves
import TiltedIsing.Impl.Transfer.HmsosLeafScalarBorel

/-! # Canonical and physical height limits at the representative -/

public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing RG Lozenge MeasureTheory Filter
open TiltedIsing.Impl.Height

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Choose the compact weight neighborhood before selecting the certified
family. The realized canonical weight belongs to that neighborhood,
and the height estimate is evaluated at its recorded bulk member. -/
theorem hmsosSelectedSector_of_fixedSector_and_jointSelectedHeight
    (hsector : HmsosFixedSectorLeaf) (hheight : HmsosJointSelectedHeightLeaf)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ Cr s₀ : ℝ, 0 < Cr ∧ 0 < s₀ ∧
      ∃ (W : CoefficientRgCompactLiquidWeightSet) (B : HmsosCanonicalPhysicalBulkFamily K hK W),
        HmsosFiniteSourceCertificate B ∧ HmsosCanonicalTwistedComparisonInput B ∧
        ∃ e r C t β₀ : ℝ, 0 < e ∧ 0 < r ∧ 0 ≤ C ∧ 0 < β₀ ∧
        ∃ hFloor : max B.β₀ t ≤ β₀,
        ∀ β (hlarge : β₀ ≤ β) (hb : β ∈ ((FH K hK).slice β).betaRange)
          x y (hθ : (x, y) ∈ K),
          ∃ (ν : StationaryErgodicLozengeLaw) (w : LiquidHoneycombWeights) (hw : w ∈ W.weights),
            let Q := B.bulk β ((le_max_left _ _).trans (hFloor.trans hlarge))
              hb (x, y) (rangeH K hK hθ) w hw
            HmsosCanonicalMatchedSectorAt K hK hb hθ B.MP ν w Q.cutoff Q.matched ∧
            (∀ i : Fin 3, lozengeOrientationDensity ν i = coefficientRgDensity x y i) ∧
            (∃ response : CoefficientRgBulkSourceResponseData ν,
              response.C ≤ Cr ∧ s₀ ≤ response.s₀) ∧
            HeightAt ν Q.matched.dispersion.AD e r C := by
  obtain ⟨C₀, c₀, C₁, _, hc₀, _, Cr, s₀, hCr, hs₀, βS, hβS, hSector⟩ := hsector K hK
  obtain ⟨W, rW, hrW, hWeights⟩ := coefficientRgCompactLiquidWeightSet_near_slopes K hK
  obtain ⟨βW, hβW⟩ := eventually_atTop.mp (movingScale_eventually_le C₀ c₀ C₁ rW hc₀ hrW)
  let B := (hheight K hK W).choose
  obtain ⟨hc, hf, e, r, C, t, he, hr, hC, _, hHeight⟩ := (hheight K hK W).choose_spec
  let β₀ := max (max βS βW) (max B.β₀ t)
  have hFloor : max B.β₀ t ≤ β₀ := le_max_right _ _
  refine ⟨Cr, s₀, hCr, hs₀, W, B, hc, hf, e, r, C, t, β₀, he, hr, hC,
    hβS.trans_le ((le_max_left βS βW).trans (le_max_left _ _)), hFloor, ?_⟩
  intro β hlarge hb x y hθ
  have hSW := (le_max_left (max βS βW) (max B.β₀ t)).trans hlarge
  obtain ⟨ν, hmix, hdensity, hlimit, w, hcan, hnear, hresponse⟩ :=
    (hSector β ((le_max_left _ _).trans hSW) hb x y hθ).exists
  have hw : w ∈ W.weights := hWeights ⟨(x, y), hθ⟩ w
    ((logWeights_sub_le x y (hK.2 _ hθ) w _ hnear).trans
      (hβW β ((le_max_right _ _).trans hSW)))
  refine ⟨ν, w, hw, ?_⟩
  let Q := B.bulk β ((le_max_left _ _).trans (hFloor.trans hlarge)) hb
    (x, y) (rangeH K hK hθ) w hw
  have hO : HmsosCanonicalMatchedSectorAt K hK hb hθ B.MP ν w Q.cutoff Q.matched :=
    ⟨hmix, hlimit, hcan, Q.ord, Q.member⟩
  exact ⟨hO, hdensity, hresponse, hHeight β (hFloor.trans hlarge) hb x y hθ w hw ν hO⟩

/-- The canonical finite-test envelope retains uniqueness of the
prescribed-sector law and uses one certified bulk member for its
covariance and Gaussian data. -/
theorem hmsosSelectedEnvelope_of_fixedSector_and_jointSelectedHeight
    (hsector : HmsosFixedSectorLeaf) (hheight : HmsosJointSelectedHeightLeaf) :
    HmsosCanonicalEnvelopeFidiStatement := by
  intro K hK
  obtain ⟨Cr, s₀, hCr, hs₀, W, B, _, _, e, r, C, t, β₀, _, _, _, hβ₀, hFloor, hSelected⟩ :=
    hmsosSelectedSector_of_fixedSector_and_jointSelectedHeight hsector hheight K hK
  refine ⟨Cr, s₀, hCr, hs₀, B.MP, β₀, hβ₀, fun β hlarge hb x y hθ => ?_⟩
  obtain ⟨ν, w, hw, hO, hρ, hresponse, hHeight⟩ := hSelected β hlarge hb x y hθ
  let Q := B.bulk β ((le_max_left _ _).trans (hFloor.trans hlarge)) hb
    (x, y) (rangeH K hK hθ) w hw
  obtain ⟨a, d, hd, hspec, _⟩ := hHeight.1
  obtain ⟨L, hL⟩ := exists_hmsosInverseTranspose Q.matched.dispersion.AD
  have hcov := hmsosDiagonalCovarianceParameters_of_measurable_scalarSpectralDensity hspec hd hL
  exact ⟨ν, ⟨w, Q.cutoff, Q.matched, hO, hρ, hresponse, a, L, hcov, hHeight.2 a d L hspec hL⟩,
    fun ν' ⟨_, _, _, hO', _⟩ => hmsosPrescribedSectorLimit_unique K hK hb hθ hO'.2.1 hO.2.1⟩

/-- The diagonal transfer uses the same selected member for the scalar
variance and the finite-test GFF limit (§6.3.1 [`sec:hmsos-reconstruction`]; §6.1 [`sec:quantitative-coordinate-change`]). -/
theorem hmsosSelectedDiagonal_of_fixedSector_and_jointSelectedHeight
    (hsector : HmsosFixedSectorLeaf) (hheight : HmsosJointSelectedHeightLeaf) :
    HmsosDiagonalFidiStatement := by
  intro x y hx hy
  let K : Set (ℝ × ℝ) := {(x, y)}
  have hK : CompactPositiveSlopes K := by
    refine ⟨isCompact_singleton, ?_⟩
    rintro _ rfl
    exact ⟨hx, hy⟩
  have hθ : (x, y) ∈ K := Set.mem_singleton _
  have hi := (interfaceLiftFirst_positiveSlopeNeighborhood K hK).choose_spec.2 hθ
  obtain ⟨_, _, _, _, W, B, _, _, e, r, C, t, β₀, _, _, _, hβ₀, hFloor, hSelected⟩ :=
    hmsosSelectedSector_of_fixedSector_and_jointSelectedHeight hsector hheight K hK
  let βF := (hmsosRgVerifiedCore (expandedSlopes K hK) (expandedSlopes_positive K hK)).betaThreshold
  refine ⟨max β₀ βF, hβ₀.trans_le (le_max_left _ _), fun β hge => ?_⟩
  have hlarge := (le_max_left β₀ βF).trans hge
  have hb : β ∈ ((FH K hK).slice β).betaRange := (le_max_right _ _).trans hge
  obtain ⟨ν, w, hw, hO, _, _, hHeight⟩ := hSelected β hlarge hb x y hθ
  let Q := B.bulk β ((le_max_left _ _).trans (hFloor.trans hlarge)) hb
    (x, y) (rangeH K hK hθ) w hw
  obtain ⟨a, d, hd, hspec, _⟩ := hHeight.1
  obtain ⟨L, hL, hlog, _⟩ := coefficientRgHeightMoments_of_measurable_scalarSpectralDensity
    hspec hd (diagonalHeightLaw_centeredRoot ν)
  exact ⟨ν, hmsosDiagonalReferenceLimit_of_prescribedSector
      (expandedSlopes_positive K hK) hb hi ν hO.2.1,
    a, Q.matched.dispersion.AD, L, hspec.amplitude_pos, hlog, hHeight.2 a d L hspec hL⟩

/-- Adds the joint representative-height leaf to the local leaves. -/
structure HmsosP136MilestoneBLeaves : Prop where
  localLeaves : HmsosP124MilestoneALeaves
  selectedHeight : HmsosJointSelectedHeightLeaf

/-- The unchanged frozen HMSOS conclusion, via the finite-test
diagonal reduction (Theorem 1 [`thm:gff-limits`]). -/
theorem hmsos_gff_limits_of_p136Leaves
    (h : HmsosP136MilestoneBLeaves)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
        ConvergesLocally (fun n ↦ hmsosLaw β n (Θ n).1 (Θ n).2) μ ∧
        (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
        ∃ s : ℝ, 0 < s ∧ ∃ L : Plane ≃ₗ[ℝ] Plane, HasGFFScalingLimit μ s L := by
  have hsector := hmsosFixedSectorLeaf_of_sectorLeaves h.localLeaves.sector
  exact hmsos_gff_limits_of_local_tail_and_diagonalFidi
    (hmsosDiagonalLocal_of_fixedSector hsector)
    (hmsosPhysicalReferenceWitnessTail_of_envelopeLeaf h.localLeaves.envelopeWitnessTail)
    (hmsosSelectedDiagonal_of_fixedSector_and_jointSelectedHeight hsector h.selectedHeight)
    θ₁ θ₂ hθ₁ hθ₂ Θ hΘ

/-- The finite-test envelope and its witness tail from the bundle. -/
theorem hmsosEnvelopeFidi_of_p136Leaves (h : HmsosP136MilestoneBLeaves) :
    HmsosCanonicalEnvelopeFidiStatement ∧ HmsosEnvelopeWitnessTailLeaf :=
  ⟨hmsosSelectedEnvelope_of_fixedSector_and_jointSelectedHeight
    (hmsosFixedSectorLeaf_of_sectorLeaves h.localLeaves.sector) h.selectedHeight,
    h.localLeaves.envelopeWitnessTail⟩

/-- The selected envelope supplies the finite-test limit for compatible
spectral data on the same prescribed-sector law. -/
theorem hmsosDimerHeightFidiLeaf_of_p136Leaves (h : HmsosP136MilestoneBLeaves) :
    HmsosDimerHeightFidiLeaf :=
  hmsosDimerHeightFidiLeaf_of_canonicalEnvelopeFidi
    (hmsosSelectedEnvelope_of_fixedSector_and_jointSelectedHeight
      (hmsosFixedSectorLeaf_of_sectorLeaves h.localLeaves.sector) h.selectedHeight)

end TiltedIsing.Impl.Transfer

end
