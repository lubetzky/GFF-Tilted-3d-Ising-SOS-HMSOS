-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionCovarianceExit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionNativeForestTaylor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionReceivingFourier
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVReceivingMultiplier
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalModeProduct
import Mathlib.Tactic

/-! # Ordered physical receiving coefficients and their finite plane sections -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvOrderZero_maskedDiagonal_eq_fourier
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (d : Fin G.modes → ℂ)
    (colour : Fin 2) (q : X[T]) (α : Fin 4) (x : Q[T]) :
    let A := physicalNativeShellChart (movingNativeChart O)
    let keep (D : AdaptedInfraredCutoffData) :=
      coefficientRgRetainedCutoffModes D 0
        (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid)
    let μ (i : Fin G.modes) : ℂ := if i ∈ keep O ∧ i ∈ keep A then d i else 0
    let label (ω : Fin 2) := if colour = 0 then jetWhiteLabel ω else jetBlackLabel ω
    let z := torusFirstStepModeQuotientEquiv T q
    physicalT3AssignedSiteReadout G (G.projection A 0
      (physicalTorusFieldDiagonalScaling d (physicalT3OuterProjectedSite G O colour q))) α x =
      (Fintype.card Q[T] : ℂ)⁻¹ * ∑ χ : AddChar Q[T] ℂ,
        if α = label (infraredLabelFlavor α) then
          μ (G.grid.symm (infraredLabelFlavor α, χ)) * finiteVolumeBBFCharge α χ (z - x)
        else 0 := by
  intro A keep μ label z
  let v (l : Fin 4) (χ : AddChar Q[T] ℂ) := finiteVolumeBBFGridField Γ[T] G.grid l χ
  let R := physicalTorusFieldDiagonalScaling d
  have hdiag (l : Fin 4) (χ : AddChar Q[T] ℂ) :
      G.projection A 0 (R (G.projection O 0 (v l χ))) =
        μ (G.grid.symm (infraredLabelFlavor l, χ)) • v l χ := by
    let i := G.grid.symm (infraredLabelFlavor l, χ)
    change finiteVolumeActiveModeProjection (keep A)
      (R (finiteVolumeActiveModeProjection (keep O) (v l χ))) = μ i • v l χ
    have hv : v l χ = if l.val % 2 = 0 then (Fintype.card Q[T] : ℂ)⁻¹ • blackVector i
        else whiteVector i := rfl
    by_cases hc : l.val % 2 = 0 <;> by_cases hO : i ∈ keep O <;>
      by_cases hA : i ∈ keep A <;>
      simp [hv, hc, hO, hA, R, μ, physicalTorusFieldDiagonalScaling_black,
        physicalTorusFieldDiagonalScaling_white, smul_smul, mul_comm]
  have hsite (l : Fin 4) :
      physicalT3SiteGenerator G (movingNativeChart O) ((l, JetMultiIndex.zero), z) =
        ∑ χ : AddChar Q[T] ℂ, finiteVolumeBBFCharge l χ z • v l χ := by
    simp [physicalT3SiteGenerator, finiteVolumeBBFSiteField, jetLegMultiplier_zero, v]
  change physicalT3AssignedSiteReadout G
    (G.projection A 0 (R (G.projection O 0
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

/-- At a fixed lifted outgoing site, the ordered native receiving coefficient
of every compensator order is the finite plane readout plus its signed first exits.
Both physical projectors and the original forward and inverse Fourier
normalizations act on the same mode before collecting the receiving sum. -/
theorem physicalT3_uvReceivingJet_mul_phase_eq_section_add_exits
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (black : Bool) (ω : Fin 2) (z : V) (x : Q[T]) {n k : ℕ} (hk : k ≤ n) :
    let α := if black then jetBlackLabel ω else jetWhiteLabel ω
    let colour : Fin 2 := if black then 1 else 0
    let q := (torusFirstStepModeQuotientEquiv T).symm (z.val : Q[T])
    let i := ix.symm ((α, JetMultiIndex.zero), z)
    let P := sourceFastSetup S.family S.member
    let A := physicalNativeShellChart (movingNativeChart O)
    let keep (D : AdaptedInfraredCutoffData) :=
      coefficientRgRetainedCutoffModes D 0
        (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid)
    let mode (χ : AddChar Q[T] ℂ) := G.grid.symm (ω, χ)
    let weight χ :=
      if mode χ ∈ keep O ∧ mode χ ∈ keep A then
        physicalT3UVForwardFourierVolume T black *
          physicalT3AssignedSlotSiteCoefficient G
            (colorSumEquiv G.modes (if black then .inl (mode χ) else .inr (mode χ))) x
      else 0
    let wave (χ : AddChar Q[T] ℂ) := physicalT3UVModeWave black ω
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist O) (ω, χ))
    let M := physicalT3NeumannInsertion (vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix)
      (vacuumPlanarSpatial_windowCompensator P V ix) black
    let a χ := -(physicalTorusUVJetFactor G S O 0 (mode χ) - 1)
    absoluteSitePhase (G.flavorTwist O) α z.val *
        (uvTaggedNativeReceivingJet G S O n colour q α x).coeff k =
      (∑ χ, weight χ * (((M ^ k) *ᵥ (wave χ ∘ physicalT3CorrectionSectionCoord ix)) i)) +
        ∑ χ, weight χ * ∑ j : Fin k, a χ ^ (k - (j.val + 1)) *
          (((M ^ j.val) *ᵥ physicalT3UVSectionExit P O ix black (wave χ)) i) := by
  intro α colour q i P A keep mode weight wave M a
  let d := uvTaggedLinkPower G S O k
  have hα : infraredLabelFlavor α = ω := by
    cases black <;> fin_cases ω <;> decide
  have hcolour : α = (if colour = 0 then jetWhiteLabel ω else jetBlackLabel ω) := by
    cases black <;> rfl
  have hq : torusFirstStepModeQuotientEquiv T q = (z.val : Q[T]) := Equiv.apply_symm_apply _ _
  have hcoord : physicalT3CorrectionSectionCoord ix i = ((α, JetMultiIndex.zero), z.val) := by
    simp only [i, physicalT3CorrectionSectionCoord, Equiv.apply_symm_apply]
  have hrow : (uvTaggedNativeReceivingJet G S O n colour q α x).coeff k =
      (Fintype.card Q[T] : ℂ)⁻¹ * ∑ χ : AddChar Q[T] ℂ,
        (if mode χ ∈ keep O ∧ mode χ ∈ keep A then d (mode χ) else 0) *
          finiteVolumeBBFCharge α χ ((z.val : Q[T]) - x) := by
    unfold uvTaggedNativeReceivingJet
    dsimp only
    rw [uvCompensatorJet_coeff _ _ hk]
    have hf := uvOrderZero_maskedDiagonal_eq_fourier G O d colour q α x
    dsimp only at hf
    rw [hα] at hf
    simpa only [ite_eq_left hcolour, hq, d, mode, keep, A] using hf
  rw [hrow, mul_left_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro χ _
  have hs := physicalT3_uvSectionPower_add_firstExits_eq_sampledLinks
    G S O hO hR hC ix black (mode χ) k i
  have hmode : G.grid (mode χ) = (ω, χ) := G.grid.apply_symm_apply _
  dsimp only at hs
  rw [hmode] at hs
  simp only [Function.comp_apply, hcoord] at hs
  change (((M ^ k) *ᵥ (wave χ ∘ physicalT3CorrectionSectionCoord ix)) i) + _ =
    d (mode χ) * wave χ ((α, JetMultiIndex.zero), z.val) at hs
  rw [← mul_add, hs]
  by_cases hkeep : mode χ ∈ keep O ∧ mode χ ∈ keep A
  · simp only [weight, ite_eq_left hkeep]
    have h := physicalT3_uvCorrection_zeroJetReceiving_mode_eq G O black ω χ z.val x
    change physicalT3UVForwardFourierVolume T black * _ *
      wave χ ((α, JetMultiIndex.zero), z.val) = _ at h
    linear_combination -d (mode χ) * h
  · simp [weight, hkeep]

/-- At the fixed pin, the bare receiving column at its own quotient site
has a nonzero coefficient whenever the designated flavour has an active mode
in both physical projections. -/
theorem physicalT3_uvReceivingJet_at_pin_ne_zero_of_active_mode
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (black : Bool) (ω : Fin 2) (pin : Pt) (n : ℕ) :
    let A := physicalNativeShellChart (movingNativeChart O)
    let keep (D : AdaptedInfraredCutoffData) :=
      coefficientRgRetainedCutoffModes D 0
        (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid)
    let mode (χ : AddChar Q[T] ℂ) := G.grid.symm (ω, χ)
    (∃ χ, mode χ ∈ keep O ∧ mode χ ∈ keep A) →
      let α := if black then jetBlackLabel ω else jetWhiteLabel ω
      let colour : Fin 2 := if black then 1 else 0
      let x : Q[T] := pin
      let q := (torusFirstStepModeQuotientEquiv T).symm x
      (uvTaggedNativeReceivingJet G S O n colour q α x).coeff 0 ≠ 0 := by
  intro A keep mode hactive α colour x q
  have hα : infraredLabelFlavor α = ω := by
    cases black <;> fin_cases ω <;> decide
  have hcolour : α = (if colour = 0 then jetWhiteLabel ω else jetBlackLabel ω) := by
    cases black <;> rfl
  have hq : torusFirstStepModeQuotientEquiv T q = x := Equiv.apply_symm_apply _ _
  have hp (i : Fin G.modes) : uvTaggedLinkPower G S O 0 i = 1 := by
    unfold uvTaggedLinkPower
    simp [tsum_fintype]
  have hf := uvOrderZero_maskedDiagonal_eq_fourier G O (uvTaggedLinkPower G S O 0) colour q α x
  dsimp only at hf
  rw [hα] at hf
  simp only [ite_eq_left hcolour, hq, sub_self, AddChar.map_zero_eq_one, mul_one, hp] at hf
  unfold uvTaggedNativeReceivingJet
  dsimp only
  rw [uvCompensatorJet_coeff _ _ (Nat.zero_le _), hf]
  apply mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  let active := Finset.univ.filter (fun χ : AddChar Q[T] ℂ => mode χ ∈ keep O ∧ mode χ ∈ keep A)
  change (∑ χ : AddChar Q[T] ℂ, if mode χ ∈ keep O ∧ mode χ ∈ keep A then 1 else 0) ≠ 0
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hne : active.Nonempty := by
    obtain ⟨χ, hχ⟩ := hactive
    exact ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
  exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)

end TiltedIsing.Impl.RG.Packet3
