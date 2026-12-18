-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceCovarianceCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePricePressureEvent
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalSelector

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Weak51

/-- Choose the pressure packing with the spectral and row bound of the selected scale.
The same bound also accommodates a prescribed lower bound from the inverse reserves. -/
theorem uvSectionS8Short_packingWithCovarianceCaps_beforeInverse
    (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support H lo p : ℝ} (hSupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo)
    (hp : 0 < p) :
    let η := p / 32
    ∃ cap a : ℝ, 0 < cap ∧ 0 < a ∧ ∀ (Mline : ℝ) (C : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x}), s.val ≤ cap →
      ∃ (L : ℕ+) (packing : W.weights → Dimers.PlaneHoneycombMatching) (M δ : ℝ),
        0 < M ∧ Mline ≤ M ∧
        Nonempty (UVSectionS8ShortAnchoredPacking W L packing δ) ∧
        5 * η + δ * (1 + Real.log (1 + (8 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M))) < p / 2 ∧
        ∀ {b : ℝ} (P : VacuumPacketOneMember W support s b), P.C = C →
        ∀ {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (d : UVSectionS8PhysicalDatum F P β),
          rgTorusShapeNorm d.T ≤ H → lo ≤ (d.T.scale : ℝ) * (s.val / 2) →
          d.G.twist 0 = 1 → ‖d.G.twist 1‖ = 1 → ‖d.G.twist 2‖ = 1 →
          UVSectionS8ShortCovarianceCapsAt d (min C.rowExponent (a * Real.sqrt s.val)) M η := by
  intro η
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨cap, a, hcap, ha, hCov⟩ := uvSectionS8Short_covarianceCaps_of_supportBound W hSupport hH hlo hη
  refine ⟨cap, a, hcap, ha, ?_⟩
  intro Mline C s hs
  obtain ⟨M₀, hM₀, hAt⟩ := hCov C s hs
  let M := max M₀ Mline
  obtain ⟨δ, _, hMargin, _, L, packing, hPacking⟩ :=
    uvSectionS8Short_anchoredPacking_with_margin W hexistence hparity (M := M) hp
  refine ⟨L, packing, M, δ, hM₀.trans_le (le_max_left _ _), le_max_right _ _,
    hPacking, hMargin, ?_⟩
  intro b P hC F β d hShape hLo hy₀ hy₁ hy₂
  have h := hAt P hC d hShape hLo hy₀ hy₁ hy₂
  rcases h with ⟨hSpec, hRest, hRows, hPlane⟩
  exact ⟨hSpec.trans (le_max_left _ _), hRest,
    fun α hα => ⟨(hRows α hα).1, (hRows α hα).2.trans (le_max_left _ _)⟩, hPlane⟩

/-- Choose the pressure packing with the spectral and row bound of the selected scale.
The same bound also accommodates a prescribed lower bound from the inverse reserves. -/
theorem uvSectionS8Short_packingWithCovarianceCaps_of_externalInputs
    (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support H lo p Mline : ℝ} (hSupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo)
    (hp : 0 < p) :
    let η := p / 32
    ∃ cap a : ℝ, 0 < cap ∧ 0 < a ∧ ∀ (C : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x}), s.val ≤ cap →
      ∃ (L : ℕ+) (packing : W.weights → Dimers.PlaneHoneycombMatching) (M δ : ℝ),
        0 < M ∧ Mline ≤ M ∧
        Nonempty (UVSectionS8ShortAnchoredPacking W L packing δ) ∧
        5 * η + δ * (1 + Real.log (1 + (8 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M))) < p / 2 ∧
        ∀ {b : ℝ} (P : VacuumPacketOneMember W support s b), P.C = C →
        ∀ {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (d : UVSectionS8PhysicalDatum F P β),
          rgTorusShapeNorm d.T ≤ H → lo ≤ (d.T.scale : ℝ) * (s.val / 2) →
          d.G.twist 0 = 1 → ‖d.G.twist 1‖ = 1 → ‖d.G.twist 2‖ = 1 →
          UVSectionS8ShortCovarianceCapsAt d (min C.rowExponent (a * Real.sqrt s.val)) M η := by
  obtain ⟨cap, a, hCap, ha, hPack⟩ :=
    uvSectionS8Short_packingWithCovarianceCaps_beforeInverse W hexistence hparity
      hSupport hH hlo hp
  exact ⟨cap, a, hCap, ha, hPack Mline⟩

end TiltedIsing.Impl.RG.Packet3
