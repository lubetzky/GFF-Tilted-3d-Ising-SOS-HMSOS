-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionKernelResolvent
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionCovarianceRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
import Mathlib.Tactic

/-! # The torus section pairing is the twisted coset sum of the plane line

For the periodic-gauge pairing of the unabsorbed integrated diagonal on the quotient section of the
torus, the entry between two onsite jet slots of one flavour is the coset sum over the period lattice
of the plane differentiated line twisted by the flavour character (`physicalT3_uvPlaneCovariancePower_
hasSum_gridImages` at order zero). -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The coset sum over the class of `x` is the sum over the subgroup translated by `x`. -/
theorem uvKernelCosetSum_mk {G : Type*} [AddCommGroup G] (Γ : AddSubgroup G) (K : G → ℂ) (x : G) :
    uvKernelCosetSum Γ K (QuotientAddGroup.mk x) = ∑' γ : Γ, K (x + γ.val) := by
  unfold uvKernelCosetSum
  let s : Set G := {z : G | (QuotientAddGroup.mk z : G ⧸ Γ) = QuotientAddGroup.mk x}
  have h1 : (∑' z : G, if (QuotientAddGroup.mk z : G ⧸ Γ) = QuotientAddGroup.mk x then K z else 0) =
      ∑' z : s, K z := by
    rw [tsum_subtype s K]
    refine tsum_congr fun z => ?_
    by_cases hz : (QuotientAddGroup.mk z : G ⧸ Γ) = QuotientAddGroup.mk x
    · have : z ∈ s := hz
      simp [Set.indicator_of_mem this, hz]
    · have : z ∉ s := hz
      simp [Set.indicator_of_notMem this, hz]
  rw [h1]
  let e : Γ ≃ s :=
    { toFun := fun γ => ⟨x + γ.val, by
        change (QuotientAddGroup.mk (x + γ.val) : G ⧸ Γ) = QuotientAddGroup.mk x
        rw [QuotientAddGroup.eq]
        simp⟩
      invFun := fun z => ⟨-x + z.val, by
        have := z.2
        change (QuotientAddGroup.mk z.val : G ⧸ Γ) = QuotientAddGroup.mk x at this
        rw [QuotientAddGroup.eq] at this
        rw [show -x + z.val = -(-z.val + x) by abel]
        exact Γ.neg_mem this⟩
      left_inv := fun γ => by ext; simp
      right_inv := fun z => by ext; simp }
  exact (e.tsum_eq (fun z : s => K z.val)).symm

/-- The reduced kernel of the member reserves: the inverse Fourier transform of the section diagonal
times the compensating jet, at flavour `a`. -/
@[expose] noncomputable def uvSectionReducedKernel (P : PhysicalDispersionSetup)
    (O : AdaptedInfraredCutoffData) (a : Fin 2) (z : Pt) : ℂ :=
  shellInverseFourierInterpolation
    (fun q => vacuumPlanarSectionDiagonal O 0 a q * vacuumPlanarSectionJet P a q)
    (rgIntegerDisplacement z)

/-- The compensated pairing between the black zero-jet slot at `x` and the white compensating slots
at `y` of one flavour is the twisted coset sum of the reduced kernel. -/
theorem uvTorus_compensatedPairing_eq
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (w : Fin 2) (x y : Pt) :
    (∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w a *
      finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O)
        (fun a q => vacuumPlanarSectionDiagonal O 0 a q)
        (w, JetMultiIndex.zero, (x : Pt ⧸ Γ[T]))
        (w, a.elim JetMultiIndex.zero JetMultiIndex.unit, (y : Pt ⧸ Γ[T]))) =
      uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O w)
        (uvSectionReducedKernel (sourceFastSetup S.family S.member) O w))
        (QuotientAddGroup.mk (x - y)) := by
  rw [uvKernelCosetSum_mk]
  have himg (c : JetMultiIndex) : HasSum (fun γ : Γ[T] => (G.flavorTwist O w) (x - y + γ.val) *
      uvSectionPlaneLine O w JetMultiIndex.zero c (x - y + γ.val))
      (finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O)
        (fun a q => vacuumPlanarSectionDiagonal O 0 a q)
        (w, JetMultiIndex.zero, (x : Pt ⧸ Γ[T])) (w, c, (y : Pt ⧸ Γ[T]))) := by
    have h := physicalT3_uvPlaneCovariancePower_hasSum_gridImages G S O hR hC 0 w
      JetMultiIndex.zero c x y
    dsimp only at h
    simp only [pow_zero, mul_one] at h
    exact h.2
  have hsum := hasSum_sum (s := Finset.univ) (fun a _ =>
    (himg (a.elim JetMultiIndex.zero JetMultiIndex.unit)).mul_left
      (lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w a))
  have hpt (z : Pt) : (∑ a : Option (Fin 2),
      lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w a *
        ((G.flavorTwist O w) z * uvSectionPlaneLine O w JetMultiIndex.zero
          (a.elim JetMultiIndex.zero JetMultiIndex.unit) z)) =
      uvKernelTwist (G.flavorTwist O w) (uvSectionReducedKernel (sourceFastSetup S.family S.member) O w) z := by
    have h := vacuumPlanarSpatial_compensatedLine_eq_inverse O (vacuumPlanarSectionDiagonal O 0)
      (sourceFastSetup S.family S.member) w z
      (vacuumPlanarSpatial_sectionDiagonal_white_integrable (sourceFastSetup S.family S.member) O hR 0 w)
    have h' : (∑ a : Option (Fin 2),
        lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w a *
          uvSectionPlaneLine O w JetMultiIndex.zero (a.elim JetMultiIndex.zero JetMultiIndex.unit) z) =
        uvSectionReducedKernel (sourceFastSetup S.family S.member) O w z := h
    unfold uvKernelTwist
    rw [← h', Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hfun : (fun γ : Γ[T] => ∑ a : Option (Fin 2),
      lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w a *
        ((G.flavorTwist O w) (x - y + γ.val) * uvSectionPlaneLine O w JetMultiIndex.zero
          (a.elim JetMultiIndex.zero JetMultiIndex.unit) (x - y + γ.val))) =
      fun γ : Γ[T] => uvKernelTwist (G.flavorTwist O w)
        (uvSectionReducedKernel (sourceFastSetup S.family S.member) O w) (x - y + γ.val) :=
    funext fun γ => hpt _
  rw [hfun] at hsum
  exact hsum.tsum_eq.symm

/-- Entry of the reduced torus denominator `D_t f` as a twisted coset sum. -/
theorem uvTorus_D_entry
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (f : Fin 2) (x y : Q[T]) :
    (∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) f a *
      uvNativeSectionCovariance G O ix (ix.symm ((jetBlackLabel f, JetMultiIndex.zero), x))
        (ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), y))) =
      uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O f)
        (uvSectionReducedKernel (sourceFastSetup S.family S.member) O f)) (x - y) := by
  have hBlack : infraredLabelFlavor (jetBlackLabel f) = f := by fin_cases f <;> decide
  have hWhite : infraredLabelFlavor (jetWhiteLabel f) = f := by fin_cases f <;> decide
  have hx : (QuotientAddGroup.mk x.out : Q[T]) = x := QuotientAddGroup.out_eq' x
  have hy : (QuotientAddGroup.mk y.out : Q[T]) = y := QuotientAddGroup.out_eq' y
  have hxy : (QuotientAddGroup.mk (x.out - y.out) : Q[T]) = x - y := by
    rw [QuotientAddGroup.mk_sub, hx, hy]
  rw [← hxy, ← uvTorus_compensatedPairing_eq G S O hR hC f x.out y.out]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [uvNativeSectionCovariance_apply]
  simp only [Equiv.apply_symm_apply, finiteVolumeBBFSiteLeg, hBlack, hWhite, hx, hy]

/-- The reduced torus denominator is `1 - circ π(τ ⋆ (-f))`. -/
theorem uvTorus_D_eq
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (f : Fin 2) :
    (1 + Matrix.of (fun x y : Q[T] =>
      ∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) f a *
        uvNativeSectionCovariance G O ix (ix.symm ((jetBlackLabel f, JetMultiIndex.zero), x))
          (ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), y))) :
        Matrix Q[T] Q[T] ℂ) =
      1 - uvCirculant (uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O f)
        (fun z => -uvSectionReducedKernel (sourceFastSetup S.family S.member) O f z))) := by
  ext x y
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, uvTorus_D_entry G S O hR hC ix f x y]
  simp only [uvCirculant, Matrix.of_apply, sub_eq_add_neg]
  congr 1
  unfold uvKernelCosetSum uvKernelTwist
  rw [← tsum_neg]
  refine tsum_congr fun z => ?_
  split_ifs <;> simp

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

