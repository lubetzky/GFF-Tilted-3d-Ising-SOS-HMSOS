-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLiftMass
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletExteriorBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
import TiltedIsing.Impl.RG.FirstStepFamilyExternalPeriodization
import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalExternalCosts
import Mathlib.Tactic

/-! # The `ℓ¹` norm of the external quotient value is at most the external mass

The external quotient value `F` of a first-step cutoff on the mode quotient has the modulus of the
twisted periodization of the planar external kernel (`torusFirstStep_actualExternalQuotient_norm_eq`).
When the cutoff carries the external multiplier of a first-step family datum, the planar kernel is
the family's `externalKernel`, whose `ℓ¹` norm is at most `C.externalMass`. The argument is that of
`hmsosSampledUVPhysicalExteriorMap_columnMass_le` (the inline `hmass`), whose two private steps
are reproved here. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open TiltedIsing.Impl.Transfer

local notation "Q[" T "]" => HexCoord ⧸ torusFirstStepModePeriodLattice T

private theorem uvExternal_kernel_eq {ι : Type*} {C : FirstStepFamilyConstants}
    (L : FirstStepFamilyData ι C) (z : ι) (D : TorusFirstStepCutoff)
    (hext : ∀ k, L.externalMultiplier z k =
      firstStepFamilyPeriodicExternal D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.val) k) :
    firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.val) 0 =
      L.externalKernel z := by
  funext x
  have hd : 0 < 2 * D.cutoff.d.val := mul_pos (by norm_num) D.cutoff.d.property
  rw [L.external_fourier, firstStepFamily_periodicExternal_fourier D.cutoff.weights
    D.profile.support hd D.externalSupportInsideFourierBoundary]
  simp only [Fin.val_zero, pow_zero, one_mul]
  exact congrArg (fun f => normalizedFourierInverse f x) (funext hext).symm

private theorem uvExternal_periodizedMass_le
    (T : RGTorusShape) (y : Fin 3 → ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (f : HexCoord → ℂ)
    (hf : Summable (fun x => firstIntegrationSpatialWeight b x * ‖f x‖)) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    firstStepTorusWeightedNorm Γ a
        (infraredTwistedPeriodization Γ (τ.compAddMonoidHom Γ.subtype) f) ≤
      firstIntegrationExternalWeightedL1 b f := by
  intro Γ τ
  have hmono (x : HexCoord) :
      firstIntegrationSpatialWeight a x * ‖f x‖ ≤
      firstIntegrationSpatialWeight b x * ‖f x‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))
  have hsum := hf.of_nonneg_of_le (fun _ => by
    unfold firstIntegrationSpatialWeight
    positivity) hmono
  exact (torusFirstStep_twistedKernel_weightedNorms Γ _ (fun γ => by
    rw [AddChar.compAddMonoidHom_apply]
    exact torusFirstStepOrientationCharacter_norm y (-(γ : HexCoord))) a ha f hsum).trans
    (hsum.tsum_le_tsum hmono hf)

/-- The `ℓ¹` norm of the external quotient value of a cutoff carrying the external multiplier of
a first-step family datum is at most the external mass of the family. -/
theorem uvExternalL1_le_externalMass {ι : Type*} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData ι C) (z : ι) (T : RGTorusShape) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ)
    (hext : ∀ k, K.externalMultiplier z k =
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun
        (2 * cut.cutoff.d.val) k) :
    uvExternalL1 T cut y ≤ C.externalMass := by
  unfold uvExternalL1
  simp_rw [torusFirstStep_actualExternalQuotient_norm_eq, uvExternal_kernel_eq K z cut hext]
  have h := (uvExternal_periodizedMass_le T y (a := 0) (b := C.externalExponent) le_rfl
    C.externalExponent_pos.le _ (K.external_summable z)).trans (K.external_mass z)
  simpa only [firstStepTorusWeightedNorm, zero_mul, Real.exp_zero, one_mul] using h

/-- On a selected packet member, the `ℓ¹` norm of the external quotient value of the member's cutoff
is at most the common external mass `P.C.externalMass`, at every torus and every twist. -/
theorem uvExternalL1_le_member {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (z : DressedSourceParameter s.val b) (T : RGTorusShape) (y : Fin 3 → ℂ) :
    uvExternalL1 T (P.cut i) y ≤ P.C.externalMass := by
  refine uvExternalL1_le_externalMass (P.K i) z T (P.cut i) y fun k => ?_
  rw [P.external_eq i z k]
  have h1 : (P.cut i).cutoff.weights = i.val := by rw [P.cut_eq i]; rfl
  have h2 : (P.cut i).cutoff.d.val = P.d := by rw [P.cut_eq i]; rfl
  have h3 : (P.cut i).profile.toFun = firstParametersProfile.toFun := by rw [P.profile_eq i]
  rw [h1, h2, h3, P.scale_eq]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
