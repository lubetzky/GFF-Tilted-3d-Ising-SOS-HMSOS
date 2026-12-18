-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVReceivingTest
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldWaveLimit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLine
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
import TiltedIsing.Impl.RG.InfraredTorusSymbolFourier
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # The sampled UV reciprocal and its physical masks -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- At cutoff zero the reduced spatial row is the convolution of the
native covariance with the on-site compensator, evaluated at the
actual sampled momentum. The Fourier sum is absolute. -/
theorem physicalT3_uvCorrectionLine_hasSum_sampled
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    (i : Fin G.modes) :
    let q := finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist O) (G.grid i)
    let w := (G.grid i).1
    let P := sourceFastSetup S.family S.member
    let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let a (x : Pt) := ∑ η : Option (Fin 2), lastMode_compensatingJetCoefficient P w η *
      gc.value ((jetBlackLabel w, JetMultiIndex.zero),x)
        ((jetWhiteLabel w,η.elim JetMultiIndex.zero JetMultiIndex.unit),0)
    let row (x : Pt) := a x * Complex.exp (-Complex.I *
      (momentumPairing q (rgIntegerDisplacement x) : ℂ))
    Summable (fun x => ‖row x‖) ∧ HasSum row (physicalTorusUVJetFactor G S O 0 i - 1) := by
  intro q w P gc a row
  let A k := vacuumPlanarSectionDiagonal O 0 w k * vacuumPlanarSectionJet P w k
  have hA : Continuous A := (vacuumPlanarSpatial_sectionDiagonal_continuous O 0 w).mul
    (vacuumPlanarSpatial_sectionJet_continuous P w)
  have ha (x : Pt) : a x = shellInverseFourierInterpolation A (rgIntegerDisplacement x) :=
    vacuumPlanarSpatial_compensatedLine_eq_inverse O (vacuumPlanarSectionDiagonal O 0) P w x
      (vacuumPlanarSpatial_sectionDiagonal_white_integrable P O hM 0 w)
  have hm := (hM 0 w).2.2.1
  have hseam (x : Fin 2 → ℝ) (hx : ∃ i, 1/2 ≤ |x i|) : infraredUnitChart A x = 0 := by
    obtain ⟨k,hk⟩ := hx
    let z := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
    have hz : Real.pi ≤ ‖z‖ := by
      have he : Real.pi ≤ 2 * Real.pi * |x k| := by nlinarith [Real.pi_pos]
      have hπ : |2 * Real.pi| = 2 * Real.pi := abs_of_nonneg (by positivity)
      fin_cases k
      · change Real.pi ≤ 2 * Real.pi * |x 0| at he
        exact he.trans (by simpa only [z, Real.norm_eq_abs, abs_mul, hπ] using norm_fst_le z)
      · change Real.pi ≤ 2 * Real.pi * |x 1| at he
        exact he.trans (by simpa only [z, Real.norm_eq_abs, abs_mul, hπ] using norm_snd_le z)
    have hzero : vacuumPlanarSectionDiagonal O 0 w z = 0 := by
      by_contra hne
      exact (not_lt_of_ge hz) (vacuumPlanarSpatial_sectionDiagonal_active P O hM 0 w z hne)
    change vacuumPlanarSectionDiagonal O 0 w z * vacuumPlanarSectionJet P w z = 0
    rw [hzero, zero_mul]
  have hnorm : Summable (fun x => ‖row x‖) := by
    simp only [row, ha, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
      Complex.I_re, neg_zero, zero_mul, Complex.neg_im, Complex.I_im, Complex.ofReal_im,
      mul_zero, sub_zero, Real.exp_zero, mul_one]
    exact hm
  refine ⟨hnorm, hnorm.of_norm.hasSum_iff.mpr ?_⟩
  have hd := vacuumPlanarSpatial_fieldGridDenominator_eq_jetFactor G S O hO 0 i
  have hq : A q = physicalTorusUVJetFactor G S O 0 i - 1 :=
    eq_sub_iff_add_eq'.mpr hd
  simp only [row, ha]
  exact (infraredSymbol_lattice_fourier A hA hseam hm.of_norm q
    (infraredCharacterMomentum_mem _)).trans hq

/-- The geometric series in the reduced scalar eigenvalue yields the
actual physical receiving multiplier with both masks present. -/
theorem physicalT3_uvReceivingMultiplier_hasSum_correctionOrders
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    (i : Fin G.modes) :
    let A := physicalNativeShellChart (movingNativeChart O)
    let keep (D : AdaptedInfraredCutoffData) :=
      coefficientRgRetainedCutoffModes D 0
        (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid)
    let d := physicalTorusUVJetFactor G S O 0 i
    HasSum (fun n : ℕ => if i ∈ keep O ∧ i ∈ keep A then (-(d-1))^n else 0)
      (physicalT3UVReceivingMultiplier G S O 0 i) := by
  intro A keep d
  have h : ‖-(d-1)‖ < 1 := by
    rw [norm_neg]
    exact (vacuumPlanarSpatial_fieldGridWave_tendsto_of_memberReserves
      G S O hO hM 0 i).1.trans_lt (by norm_num)
  change HasSum (fun n : ℕ => if i ∈ keep O ∧ i ∈ keep A then (-(d-1))^n else 0)
    (if i ∈ keep O ∧ i ∈ keep A then d⁻¹ else 0)
  split_ifs
  · simpa using hasSum_geometric_of_norm_lt_one h
  · exact hasSum_zero

end TiltedIsing.Impl.RG.Packet3
