-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.Theorem1ModelsReduction
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgApplication
import TiltedIsing.Impl.Transfer.HmsosLeafPorts
import TiltedIsing.Impl.Transfer.CoefficientRgTheoremMainTheorems
import TiltedIsing.Impl.Transfer.SosCoefficientRgApplication
import TiltedIsing.Impl.Transfer.InterfaceCoefficientRgApplication
import TiltedIsing.Impl.Transfer.InterfaceActualSectorTransferLiftFirst

/-! # Slope-uniform diagonal applications for Theorem 1 -/

public section

namespace TiltedIsing.V2

open Filter Set Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.Transfer.PhysicalRg
  TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising

local notation "effectiveContact" =>
  isingEffectiveInterfacePerturbation TiltedIsing.Impl.ClusterExpansion.rootedPolymerConvergenceInput

private theorem compactPositiveSlopes_Icc_prod {δ : ℝ} (hδ : 0 < δ) :
    CompactPositiveSlopes (Icc δ δ⁻¹ ×ˢ Icc δ δ⁻¹) :=
  ⟨isCompact_Icc.prod isCompact_Icc, fun _ hp ↦ ⟨hδ.trans_le hp.1.1, hδ.trans_le hp.2.1⟩⟩

private theorem diagonalHeight_eventually_of_sectorTransfer {F : Family}
    {sector : ℝ → ℝ → ℝ → StationaryErgodicLozengeLaw → Prop}
    (hRG : SectorHeightV2 F)
    (hsector : ∀ᶠ β : ℝ in atTop, ∀ (hb : β ∈ (F.D.slice β).betaRange)
      (x y : ℝ) (hxy : (x, y) ∈ F.K) (ν : StationaryErgodicLozengeLaw),
      HmsosMixingLozengeLaw ν →
      CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
        (coefficientRgSlopeMemSlice F.range hxy β) ν → sector β x y ν) :
    ∀ᶠ β : ℝ in atTop, ∀ x y : ℝ, (x, y) ∈ F.K → DiagonalHeightAt sector β x y := by
  filter_upwards [hRG, hsector] with β hβ hidentify
  intro x y hxy
  obtain ⟨hb, ν, hlocal, hmix, hm, σ, hσ, L, hvar, hgff, hfield⟩ := hβ x y hxy
  exact ⟨ν, hidentify hb x y hxy ν hmix hlocal, hmix, hm, σ, hσ, L, hvar, hgff, hfield⟩

/-- The HMSOS diagonal application on the entire compact slope window
(Theorem 1 [`thm:gff-limits`]; Theorem 5.1 [`thm:coefficient-rg`]; §6 [`sec:transfer`]). -/
theorem hmsosUniformDiagonalApplication :
    UniformDiagonalApplicationStatement HmsosDiagonalReferenceLimit := by
  intro g δ hδ _
  let K : Set (ℝ × ℝ) := Icc δ δ⁻¹ ×ˢ Icc δ δ⁻¹
  have hK : CompactPositiveSlopes K := compactPositiveSlopes_Icc_prod hδ
  have h := diagonalHeight_eventually_of_sectorTransfer
    (g _ (hmsosMarkedFamily_admissible K hK)).1
    (Eventually.of_forall fun _ hb _ _ hxy ν _ hlocal ↦
      hmsosDiagonalReferenceLimit_of_prescribedSector (expandedSlopes_positive K hK) hb
        ((interfaceLiftFirst_positiveSlopeNeighborhood K hK).choose_spec.2 hxy) ν hlocal)
  obtain ⟨b, hb⟩ := eventually_atTop.mp h
  exact ⟨b, fun β _ hβ x y hx hy ↦ hb β hβ x y ⟨hx, hy⟩⟩

/-- The native SOS diagonal application on the entire compact slope window
(Theorem 1 [`thm:gff-limits`]; Theorem 5.1 [`thm:coefficient-rg`]; §6 [`sec:transfer`]). -/
theorem sosUniformDiagonalApplication :
    UniformDiagonalApplicationStatement SosDiagonalReferenceLimit := by
  intro g δ hδ _
  let K : Set (ℝ × ℝ) := Icc δ δ⁻¹ ×ˢ Icc δ δ⁻¹
  have hK : CompactPositiveSlopes K := compactPositiveSlopes_Icc_prod hδ
  obtain ⟨P, hid, _⟩ := sosApplications K hK
  have h := diagonalHeight_eventually_of_sectorTransfer
    (g _ (sosMarked_family_admissible P)).1
    (hid.mono fun _ hβ hb x y hxy ν _ ↦ hβ hb x y hxy ν)
  obtain ⟨b, hb⟩ := eventually_atTop.mp h
  exact ⟨b, fun β _ hβ x y hx hy ↦ hb β hβ x y ⟨hx, hy⟩⟩

private theorem interfaceUniformDiagonalApplication_for {c : ℕ} (U : InterfacePerturbation c) :
    UniformDiagonalApplicationStatement (Sector (interfaceImageMeasure U)) := by
  intro g δ hδ _
  let K : Set (ℝ × ℝ) := Icc δ δ⁻¹ ×ˢ Icc δ δ⁻¹
  have hK : CompactPositiveSlopes K := compactPositiveSlopes_Icc_prod hδ
  obtain ⟨b₀, hb₀⟩ := interfaceActualRgFamiliesLiftFirst_sectorTransfer U K hK
    (interfaceActualRgFamiliesLiftFirst_base U K hK)
  have h := diagonalHeight_eventually_of_sectorTransfer
    (g _ (interfaceMarkedFamily_admissible U K hK)).1 (eventually_atTop.mpr ⟨b₀, hb₀⟩)
  obtain ⟨b, hb⟩ := eventually_atTop.mp h
  exact ⟨b, fun β _ hβ x y hx hy ↦ hb β hβ x y ⟨hx, hy⟩⟩

/-- The unperturbed Interface diagonal application (Theorem 6.3 [`thm:interface-gff-complete`]). -/
theorem interfaceUniformDiagonalApplication :
    UniformDiagonalApplicationStatement (Sector (interfaceImageMeasure emptyInterfacePerturbation)) :=
  interfaceUniformDiagonalApplication_for emptyInterfacePerturbation

/-- The Ising diagonal application at the effective contact (Theorem 6.4 [`thm:ising-gff-complete`]). -/
theorem isingUniformDiagonalApplication :
    UniformDiagonalApplicationStatement (Sector (interfaceImageMeasure effectiveContact)) :=
  interfaceUniformDiagonalApplication_for effectiveContact

end TiltedIsing.V2

end
