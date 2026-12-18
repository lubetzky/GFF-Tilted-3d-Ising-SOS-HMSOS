-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldImageProduct
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalModeProduct

/-! # Charge support of native UV receiving images -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvAssignedReadout_basis_of_ne
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (α : Fin 4) (x : Q[T]) (j : Fin (2 * G.modes))
    (h : physicalT3AssignedSlotLabel G j ≠ α) :
    physicalT3AssignedSiteReadout G (Pi.single j 1) α x = 0 := by
  unfold physicalT3AssignedSiteReadout
  rw [Finset.sum_eq_single j]
  · simp only [ite_eq_right h]
  · intro i _ hi
    simp [hi]
  · simp

private theorem uvAssignedReadout_smul
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (α : Fin 4) (x : Q[T]) (b : ℂ) (v : GeneratorSpace G.modes) :
    physicalT3AssignedSiteReadout G (b • v) α x = b * physicalT3AssignedSiteReadout G v α x := by
  simpa only [Finset.sum_singleton] using
    physicalT3AssignedSiteReadout_sum_smul G ({()} : Finset Unit) (fun _ => b) (fun _ => v) α x

private theorem uvAssignedReadout_zero
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (α : Fin 4) (x : Q[T]) :
    physicalT3AssignedSiteReadout G 0 α x = 0 := by
  simp [physicalT3AssignedSiteReadout]

private theorem uvReceivingCoefficient_map_colour
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (α : Fin 4) (x : Q[T]) (z : Q[T]) (c : Fin 2) (w : Fin 2)
    (h : (α.val % 2 = 0) ↔ c = 0) :
    let D := physicalNativeShellChart (movingNativeChart O)
    let B := physicalTorusFieldDiagonalScaling (fun i => (physicalTorusUVJetFactor G S O 0 i)⁻¹)
    let lab := if c = 0 then jetWhiteLabel w else jetBlackLabel w
    physicalT3AssignedSiteReadout G
      (G.projection D 0 (B (G.projection O 0 (physicalT3SiteGenerator G (movingNativeChart O)
        ((lab, JetMultiIndex.zero), z))))) α x = 0 := by
  intro D B lab
  let τ := G.flavorTwist (physicalNativeShellChart (movingNativeChart O))
  let f := finiteVolumeBBFGridField Γ[T] G.grid
  let keep (A : AdaptedInfraredCutoffData) :=
    coefficientRgRetainedCutoffModes A 0
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist A) ∘ G.grid)
  let M := (finiteVolumeActiveModeProjection (keep D)).comp
    (B.comp (finiteVolumeActiveModeProjection (keep O)))
  change physicalT3AssignedSiteReadout G (M (finiteVolumeBBFSiteField Γ[T] τ f lab
    JetMultiIndex.zero z)) α x = 0
  have hslot (χ : AddChar Q[T] ℂ) :
      physicalT3AssignedSiteReadout G (M (f lab χ)) α x = 0 := by
    let j := G.grid.symm (infraredLabelFlavor lab, χ)
    by_cases hc : c = 0
    · have hl : lab.val % 2 ≠ 0 := by simp [lab, hc, jetWhiteLabel]
      have hs : physicalT3AssignedSlotLabel G (colorSumEquiv G.modes (.inr j)) ≠ α := by
        intro he
        have he' : jetWhiteLabel (G.grid j).1 = α := by
          simpa only [physicalT3AssignedSlotLabel, Equiv.symm_apply_apply] using he
        have ha := h.mpr hc
        rw [← he'] at ha
        simp [jetWhiteLabel] at ha
      change physicalT3AssignedSiteReadout G (M (if lab.val % 2 = 0 then
        (Fintype.card Q[T] : ℂ)⁻¹ • blackVector j else whiteVector j)) α x = 0
      rw [ite_eq_right hl]
      have hb : physicalT3AssignedSiteReadout G (whiteVector j) α x = 0 := by
        simpa only [colorSumEquiv_inr, whiteVector] using uvAssignedReadout_basis_of_ne G α x _ hs
      by_cases hO : j ∈ keep O <;> by_cases hD : j ∈ keep D <;>
        simp [M, hO, hD, B, physicalTorusFieldDiagonalScaling_white,
          uvAssignedReadout_smul, uvAssignedReadout_zero, hb]
    · have hl : lab.val % 2 = 0 := by simp [lab, hc, jetBlackLabel]
      have hs : physicalT3AssignedSlotLabel G (colorSumEquiv G.modes (.inl j)) ≠ α := by
        intro he
        have he' : jetBlackLabel (G.grid j).1 = α := by
          simpa only [physicalT3AssignedSlotLabel, Equiv.symm_apply_apply] using he
        apply hc
        apply h.mp
        rw [← he']
        simp [jetBlackLabel]
      change physicalT3AssignedSiteReadout G (M (if lab.val % 2 = 0 then
        (Fintype.card Q[T] : ℂ)⁻¹ • blackVector j else whiteVector j)) α x = 0
      rw [ite_eq_left hl]
      have hb : physicalT3AssignedSiteReadout G (blackVector j) α x = 0 := by
        simpa only [colorSumEquiv_inl, blackVector] using uvAssignedReadout_basis_of_ne G α x _ hs
      by_cases hO : j ∈ keep O <;> by_cases hD : j ∈ keep D <;>
        simp [M, hO, hD, B, physicalTorusFieldDiagonalScaling_black,
          uvAssignedReadout_smul, uvAssignedReadout_zero, hb]
  simp only [finiteVolumeBBFSiteField, map_sum, map_smul]
  simp only [physicalT3AssignedSiteReadout_sum_smul, hslot, mul_zero, Finset.sum_const_zero]

/-- A receiving image vanishes on the opposite charge. The statement
includes both native projectors and the inverse UV jet factor. -/
theorem physicalT3_uvReceivingImage_eq_zero_of_wrong_charge
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    (p : Fin (Fintype.card X[T]) × Fin 2) (α : Fin 4) (x : Q[T])
    (q : X[T]) (γ : Γ[T]) (h : (α.val % 2 = 0) ↔ p.2 = 0) :
    physicalT3UVReceivingImage G S O cut r o p α x q γ = 0 := by
  unfold physicalT3UVReceivingImage
  suffices hz : physicalT3UVReceivingCoefficient G S O 0 p.2 q α x = 0 by rw [hz, mul_zero]
  let z := torusFirstStepModeQuotientEquiv T q
  let term (w : Fin 2) := physicalT3SiteGenerator G (movingNativeChart O)
    ((if p.2 = 0 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero), z)
  let B := physicalTorusFieldDiagonalScaling (fun i => (physicalTorusUVJetFactor G S O 0 i)⁻¹)
  let D := physicalNativeShellChart (movingNativeChart O)
  let v (w : Fin 2) := G.projection D 0 (B (G.projection O 0 (term w)))
  change physicalT3AssignedSiteReadout G (G.projection D 0 (B (G.projection O 0 (∑ w, term w)))) α x = 0
  simp only [map_sum]
  change physicalT3AssignedSiteReadout G (∑ w, v w) α x = 0
  rw [show (∑ w, v w) = ∑ w : Fin 2, (1 : ℂ) • v w by simp only [one_smul],
    physicalT3AssignedSiteReadout_sum_smul]
  apply Finset.sum_eq_zero
  intro w _
  rw [uvReceivingCoefficient_map_colour G S O α x z p.2 w h, mul_zero]

end TiltedIsing.Impl.RG.Packet3
