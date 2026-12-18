-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePricePackingCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalFastKernelPremises

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Weak51

/-- The normalized covariance rate is available before choosing the degree
parameter used for the inverse reserves and the pressure packing. -/
theorem uvSectionS8Short_packingWithInverseCovarianceCaps_beforeDegree
    (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support H lo p : ℝ}
    (hSupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo) (hp : 0 < p) :
    let η := p / 32
    ∃ a : ℝ, 0 < a ∧ ∀ ε : ConditionalRGDegreeParameter,
      ∃ cap : ℝ, 0 < cap ∧ ∀ (C : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x}), s.val ≤ cap →
      ∃ (L : ℕ+) (packing : W.weights → Dimers.PlaneHoneycombMatching) (M δ : ℝ),
        0 < M ∧
        Nonempty (UVSectionS8ShortAnchoredPacking W L packing δ) ∧
        5 * η + δ * (1 + Real.log (1 + (8 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M))) < p / 2 ∧
        ∀ {b : ℝ} (P : VacuumPacketOneMember W support s b), P.C = C →
          (∀ (i : W.weights) (z : DressedSourceParameter s.val b),
            VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) z) (P.O i z) M) ∧
          ∀ {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (d : UVSectionS8PhysicalDatum F P β),
            rgTorusShapeNorm d.T ≤ H → lo ≤ (d.T.scale : ℝ) * (s.val / 2) →
            d.G.twist 0 = 1 → ‖d.G.twist 1‖ = 1 → ‖d.G.twist 2‖ = 1 →
            UVSectionS8ShortCovarianceCapsAt d (min C.rowExponent (a * Real.sqrt s.val)) M η := by
  intro η
  obtain ⟨cc, a, hcc, ha, hPacking⟩ :=
    uvSectionS8Short_packingWithCovarianceCaps_beforeInverse W hexistence hparity
      hSupport hH hlo hp
  refine ⟨a, ha, ?_⟩
  intro ε
  obtain ⟨ci, Mline, hci, _, hInverse⟩ := uvPrincipal_memberInverseReserves_uniform ε support p hSupport hp
  refine ⟨min ci cc, lt_min hci hcc, ?_⟩
  intro C s hs
  obtain ⟨L, packing, M, δ, hM, hMline, hPack, hMargin, hCov⟩ :=
    hPacking Mline C s (hs.trans (min_le_right _ _))
  refine ⟨L, packing, M, δ, hM, hPack, hMargin, fun P hC => ⟨?_, hCov P hC⟩⟩
  intro i z j w
  have hScale : (P.fast i).s₀.val ≤ ci := hs.trans (min_le_left _ _)
  have hSupport' : firstStepFamilyMovingSupportConstant (P.fast i).source ≤ support := (P.support_eq i).le
  have hd : firstStepFamilyMovingSupportConstant (P.fast i).source * (P.fast i).s₀.val ≤ P.d := by
    change firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSourceWith i.val (P.Wt i)) *
      s.val ≤ P.d
    rw [P.support_eq, P.d_eq]
  obtain ⟨hNonzero, hBand, hRows, hMass, hBase, hCorrection, hFinite⟩ :=
    hInverse P.C i.val (P.fast i) z (P.O i z) (P.K i) P.d rfl hSupport' hd (P.inside i)
      hScale (P.chart i z) (P.covariance_eq i z) j w
  exact ⟨hNonzero, hBand, hRows, hMass, fun x => (hBase x).trans hMline,
    fun x => (hCorrection x).trans hMline, fun V =>
      ⟨(hFinite V).1, fun x y => ((hFinite V).2 x y).trans (by gcongr)⟩⟩

/-- The inverse reserves and both covariance stencils are bounded at the
same scale used to choose the pressure packing. -/
theorem uvSectionS8Short_packingWithInverseCovarianceCaps_of_externalInputs
    (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (ε : ConditionalRGDegreeParameter) {support H lo p : ℝ}
    (hSupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo) (hp : 0 < p) :
    let η := p / 32
    ∃ cap a : ℝ, 0 < cap ∧ 0 < a ∧ ∀ (C : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x}), s.val ≤ cap →
      ∃ (L : ℕ+) (packing : W.weights → Dimers.PlaneHoneycombMatching) (M δ : ℝ),
        0 < M ∧
        Nonempty (UVSectionS8ShortAnchoredPacking W L packing δ) ∧
        5 * η + δ * (1 + Real.log (1 + (8 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M))) < p / 2 ∧
        ∀ {b : ℝ} (P : VacuumPacketOneMember W support s b), P.C = C →
          (∀ (i : W.weights) (z : DressedSourceParameter s.val b),
            VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) z) (P.O i z) M) ∧
          ∀ {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (d : UVSectionS8PhysicalDatum F P β),
            rgTorusShapeNorm d.T ≤ H → lo ≤ (d.T.scale : ℝ) * (s.val / 2) →
            d.G.twist 0 = 1 → ‖d.G.twist 1‖ = 1 → ‖d.G.twist 2‖ = 1 →
            UVSectionS8ShortCovarianceCapsAt d (min C.rowExponent (a * Real.sqrt s.val)) M η := by
  obtain ⟨a, ha, hAt⟩ := uvSectionS8Short_packingWithInverseCovarianceCaps_beforeDegree
    W hexistence hparity hSupport hH hlo hp
  obtain ⟨cap, hcap, hPacking⟩ := hAt ε
  exact ⟨cap, a, hcap, ha, hPacking⟩

end TiltedIsing.Impl.RG.Packet3
