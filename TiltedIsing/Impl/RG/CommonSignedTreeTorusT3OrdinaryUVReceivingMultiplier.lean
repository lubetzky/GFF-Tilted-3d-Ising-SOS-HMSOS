-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVOutgoingSplit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalModeProduct
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldRetainedWaves
import Mathlib.Tactic

/-! # The Fourier multiplier on a zero-jet UV receiving slot -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvReadout_gridField {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (a l : Fin 4) (χ : AddChar Q[T] ℂ) (x : Q[T]) :
    physicalT3AssignedSiteReadout G (finiteVolumeBBFGridField Γ[T] G.grid l χ) a x =
      if a = l then (Fintype.card Q[T] : ℂ)⁻¹ * finiteVolumeBBFCharge l χ (-x) else 0 := by
  let i := G.grid.symm (infraredLabelFlavor l, χ)
  have hg : G.grid i = (infraredLabelFlavor l, χ) := G.grid.apply_symm_apply _
  have hb (hl : l.val % 2 = 0) : jetBlackLabel (infraredLabelFlavor l) = l := by
    apply Fin.ext
    change 2 * (l.val / 2) = l.val
    omega
  have hw (hl : l.val % 2 ≠ 0) : jetWhiteLabel (infraredLabelFlavor l) = l := by
    apply Fin.ext
    change 2 * (l.val / 2) + 1 = l.val
    omega
  by_cases hl : l.val % 2 = 0
  · rw [show finiteVolumeBBFGridField Γ[T] G.grid l χ =
        (Fintype.card Q[T] : ℂ)⁻¹ • blackVector i by simp [finiteVolumeBBFGridField, hl, i]]
    simp only [physicalT3AssignedSiteReadout, blackVector, ← colorSumEquiv_inl,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single ((colorSumEquiv G.modes) (Sum.inl i))]
    · simp [physicalT3AssignedSlotLabel, physicalT3AssignedSlotSiteCoefficient, hg, hb hl, eq_comm]
    · intro k _ hk
      simp [hk]
    · simp
  · rw [show finiteVolumeBBFGridField Γ[T] G.grid l χ = whiteVector i by
      simp [finiteVolumeBBFGridField, hl, i]]
    simp only [physicalT3AssignedSiteReadout, whiteVector, ← colorSumEquiv_inr, Pi.single_apply]
    rw [Finset.sum_eq_single ((colorSumEquiv G.modes) (Sum.inr i))]
    · simp [physicalT3AssignedSlotLabel, physicalT3AssignedSlotSiteCoefficient, hg, hw hl, eq_comm]
    · intro k _ hk
      simp [hk]
    · simp

/-- Both physical masks and the absorbed reciprocal act on the same
Fourier mode. The summed receiving coefficient is its charged inverse
Fourier transform on the chosen flavour, with one quotient normalization. -/
theorem physicalT3_uvReceivingCoefficient_eq_fourier
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (j : Fin 2) (colour : Fin 2) (q : X[T]) (α : Fin 4) (x : Q[T]) :
    let A := physicalNativeShellChart (movingNativeChart O)
    let keep (D : AdaptedInfraredCutoffData) (k : ℕ) :=
      coefficientRgRetainedCutoffModes D k
        (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid)
    let μ (i : Fin G.modes) : ℂ :=
      if i ∈ keep O 0 ∧ i ∈ keep A (if j = 0 then 0 else 1)
      then (physicalTorusUVJetFactor G S O j i)⁻¹ else 0
    let label (ω : Fin 2) := if colour = 0 then jetWhiteLabel ω else jetBlackLabel ω
    let z := torusFirstStepModeQuotientEquiv T q
    physicalT3UVReceivingCoefficient G S O j colour q α x =
      (Fintype.card Q[T] : ℂ)⁻¹ * ∑ χ : AddChar Q[T] ℂ,
        if α = label (infraredLabelFlavor α) then
          μ (G.grid.symm (infraredLabelFlavor α, χ)) * finiteVolumeBBFCharge α χ (z - x)
        else 0 := by
  intro A keep μ label z
  let v (l : Fin 4) (χ : AddChar Q[T] ℂ) := finiteVolumeBBFGridField Γ[T] G.grid l χ
  let R := physicalTorusFieldDiagonalScaling fun i => (physicalTorusUVJetFactor G S O j i)⁻¹
  let k := if j = 0 then 0 else 1
  have hdiag (l : Fin 4) (χ : AddChar Q[T] ℂ) :
      G.projection A k (R (G.projection O 0 (v l χ))) =
        μ (G.grid.symm (infraredLabelFlavor l, χ)) • v l χ := by
    let i := G.grid.symm (infraredLabelFlavor l, χ)
    change finiteVolumeActiveModeProjection (keep A k)
      (R (finiteVolumeActiveModeProjection (keep O 0) (v l χ))) = μ i • v l χ
    have hv : v l χ = if l.val % 2 = 0 then (Fintype.card Q[T] : ℂ)⁻¹ • blackVector i
        else whiteVector i := rfl
    by_cases hc : l.val % 2 = 0 <;> by_cases hO : i ∈ keep O 0 <;>
      by_cases hA : i ∈ keep A k <;>
      simp [hv, hc, hO, hA, R, μ, k, physicalTorusFieldDiagonalScaling_black,
        physicalTorusFieldDiagonalScaling_white, smul_smul, mul_comm]
  have hsite (l : Fin 4) :
      physicalT3SiteGenerator G (movingNativeChart O) ((l, JetMultiIndex.zero), z) =
        ∑ χ : AddChar Q[T] ℂ, finiteVolumeBBFCharge l χ z • v l χ := by
    simp [physicalT3SiteGenerator, finiteVolumeBBFSiteField, jetLegMultiplier_zero, v]
  change physicalT3AssignedSiteReadout G
    (G.projection A k (R (G.projection O 0
      (∑ ω : Fin 2, physicalT3SiteGenerator G (movingNativeChart O)
        ((label ω, JetMultiIndex.zero), z))))) α x = _
  have hsum {I : Type} (W : Finset I) (f : I → GeneratorSpace G.modes) :
      physicalT3AssignedSiteReadout G (∑ i ∈ W, f i) α x =
        ∑ i ∈ W, physicalT3AssignedSiteReadout G (f i) α x := by
    simpa only [one_smul, one_mul] using
      physicalT3AssignedSiteReadout_sum_smul G W (fun _ => 1) f α x
  simp only [hsite, map_sum, map_smul, hdiag, smul_smul]
  let b (ω : Fin 2) (χ : AddChar Q[T] ℂ) :=
    finiteVolumeBBFCharge (label ω) χ z * μ (G.grid.symm (infraredLabelFlavor (label ω), χ))
  let f (ω : Fin 2) := ∑ χ : AddChar Q[T] ℂ, b ω χ • v (label ω) χ
  change physicalT3AssignedSiteReadout G (∑ ω, f ω) α x = _
  refine (hsum Finset.univ f).trans ?_
  have hinner (ω : Fin 2) : physicalT3AssignedSiteReadout G (f ω) α x =
      ∑ χ : AddChar Q[T] ℂ, b ω χ *
        (if α = label ω then (Fintype.card Q[T] : ℂ)⁻¹ *
          finiteVolumeBBFCharge (label ω) χ (-x) else 0) := by
    refine (physicalT3AssignedSiteReadout_sum_smul G Finset.univ (b ω) (v (label ω)) α x).trans ?_
    simp only [v, uvReadout_gridField]
  simp only [hinner, b]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  have hfl (ω : Fin 2) : infraredLabelFlavor (label ω) = ω := by
    apply Fin.ext
    by_cases hc : colour = 0
    · simp [label, hc, infraredLabelFlavor, jetWhiteLabel]
      omega
    · simp [label, hc, infraredLabelFlavor, jetBlackLabel]
  rw [Finset.sum_eq_single (infraredLabelFlavor α)]
  · by_cases ha : α = label (infraredLabelFlavor α)
    · rw [ite_eq_left ha, ite_eq_left ha, ← ha, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    · simp [ha]
  · intro ω _ hω
    have hne : α ≠ label ω := fun ha => hω ((hfl ω).symm.trans (congrArg infraredLabelFlavor ha).symm)
    simp [hne]
  · simp

/-- The original UV receiving factor is at most two under the common
compensator reserve, uniformly over the spatial positions and the grid. -/
theorem physicalT3_uvReceivingCoefficient_norm_le_of_reserve
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (j : Fin 2) (h : ∀ i, ‖physicalTorusUVJetFactor G S O j i - 1‖ ≤ 1/2)
    (colour : Fin 2) (q : X[T]) (α : Fin 4) (x : Q[T]) :
    ‖physicalT3UVReceivingCoefficient G S O j colour q α x‖ ≤ 2 := by
  rw [physicalT3_uvReceivingCoefficient_eq_fourier G S O j colour q α x]
  simp only [norm_mul, norm_inv, Complex.norm_natCast]
  have hN : (0 : ℝ) < Fintype.card Q[T] := by exact_mod_cast Fintype.card_pos
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN.le)).trans ?_
  calc
    _ ≤ (Fintype.card Q[T] : ℝ)⁻¹ * ∑ _ : AddChar Q[T] ℂ, (2 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hN.le)
      apply Finset.sum_le_sum
      intro χ _
      split_ifs
      all_goals
        first
        | rw [norm_mul, AddChar.norm_apply, mul_one]
          simpa only [norm_inv] using
            physicalTorusUVJetFactor_inv_norm_le_of_reserve G S O j _ (h _)
        | norm_num
    _ = 2 := by simp [AddChar.card_eq, hN.ne']

end TiltedIsing.Impl.RG.Packet3
