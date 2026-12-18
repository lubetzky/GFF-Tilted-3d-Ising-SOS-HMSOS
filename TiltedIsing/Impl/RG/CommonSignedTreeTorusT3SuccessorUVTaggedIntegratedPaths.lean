-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedLinkSpatialReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionPlaneFourier
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVBareCorrectionPairing
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
import Mathlib.Tactic

/-! # Weighted ordered paths for the absorbed part of a tagged native covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge Transfer Weak51

private theorem hasSum_mul_of_weightedMass {A B : Type*}
    (f : A → ℂ) (g : B → ℂ) (P : A → ℝ) (Q : B → ℝ)
    (hP : ∀ a, 1 ≤ P a) (hQ : ∀ b, 1 ≤ Q b)
    (hS : Summable (fun j : A × B => ‖f j.1 * g j.2‖ * (P j.1 * Q j.2)))
    {x y : ℂ} (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun j : A × B => f j.1 * g j.2) (x * y) := by
  have hb (j : A × B) : ‖f j.1 * g j.2‖ ≤ ‖f j.1 * g j.2‖ * (P j.1 * Q j.2) :=
    le_mul_of_one_le_right (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (hP j.1) (hQ j.2))
  exact hf.mul hg (hS.of_nonneg_of_le (fun _ => norm_nonneg _) hb).of_norm

/-- At an actual native mode the integrated diagonal followed by the
compensator paths has its signed reciprocal sum on the closed disc.
The initial covariance displacement and every successive compensator
link carry the spatial weight before any sum or norm is taken. -/
theorem uvTaggedIntegratedDiagonal_hasSum_weightedPaths_of_control
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {κ s Ci Cg : ℝ}
    (C : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ s Ci Cg)
    (hscale : (sourceFastSetup S.family S.member).s0.val = 2*s)
    (hpar : ‖(sourceFastSetup S.family S.member).y‖ ≤ (sourceFastSetup S.family S.member).s0.val)
    (hsmall : 4*Ci*(sourceFastSetup S.family S.member).s0.val ≤ 1/2)
    (i : Fin G.modes) (z : ℂ) (hz : ‖z‖ ≤ 3/2) :
    let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
      (G.flavorTwist O) (G.grid i)
    let w := (G.grid i).1
    let line (x : Pt) := (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
      ((jetBlackLabel w, JetMultiIndex.zero),x) ((jetWhiteLabel w, JetMultiIndex.zero),0) *
        Complex.exp (-Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))
    let I := Pt × (Σ n : ℕ, Fin n → Pt)
    let W := jetKernelOneStepLineWeight κ s
    let row (a : I) := line a.1 * (z^a.2.1 * ∏ j, uvTaggedPlaneLink G S O i (a.2.2 j))
    let mass (a : I) := ‖row a‖ * (W a.1 * ∏ j, W (a.2.2 j))
    Summable mass ∧ (∑' a, mass a) ≤ 4 * (Ci/s) ∧
      HasSum row (physicalTorusUVIntegratedDiagonal G O 0 i / uvTaggedImageDenominator G S O z i) := by
  intro q w line I W row mass
  let path (a : Σ n : ℕ, Fin n → Pt) := z^a.1 * ∏ j, uvTaggedPlaneLink G S O i (a.2 j)
  let A x := ‖line x‖ * W x
  let B (a : Σ n : ℕ, Fin n → Pt) := ‖path a‖ * ∏ j, W (a.2 j)
  have hAi (x : Pt) : 0 ≤ A x := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hBi (a : Σ n : ℕ, Fin n → Pt) : 0 ≤ B a :=
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
  have hline (x : Pt) : ‖line x‖ = ‖(sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
      ((jetBlackLabel w, JetMultiIndex.zero),x) ((jetWhiteLabel w, JetMultiIndex.zero),0)‖ := by
    simp [line, Complex.norm_exp, Complex.mul_re]
  have hAs : Summable A := (C.line_summable (jetBlackLabel w, JetMultiIndex.zero)
    (jetWhiteLabel w, JetMultiIndex.zero)).congr (fun x => by rw [show A x = ‖line x‖ * W x from rfl, hline])
  have hAb : (∑' x, A x) ≤ Ci/s := by
    simp only [A, hline, W]
    simpa only [show JetMultiIndex.zero.order = 0 from rfl, add_zero, pow_zero, mul_one] using
      C.line_bound (jetBlackLabel w, JetMultiIndex.zero) (jetWhiteLabel w, JetMultiIndex.zero)
  obtain ⟨hBs, hBb, hpath⟩ := uvTaggedImageDenominator_hasSum_weightedPaths_of_control G S O hO hM
    C hscale hpar hsmall i z hz
  change Summable B at hBs
  change (∑' a, B a) ≤ 4 at hBb
  change HasSum path (uvTaggedImageDenominator G S O z i)⁻¹ at hpath
  have he (a : I) : mass a = A a.1 * B a.2 := by
    change ‖line a.1 * path a.2‖ * (W a.1 * ∏ j, W (a.2.2 j)) = _
    rw [norm_mul]
    dsimp only [A, B]
    ac_rfl
  have hm (a : I) : 0 ≤ mass a := by
    rw [he]
    exact mul_nonneg (hAi a.1) (hBi a.2)
  have hs : Summable mass := by
    apply (summable_prod_of_nonneg hm).mpr
    simp only [he, tsum_mul_left]
    exact ⟨fun x => hBs.mul_left (A x), hAs.mul_right (∑' a, B a)⟩
  refine ⟨hs, ?_, ?_⟩
  · rw [hs.tsum_prod]
    simp only [he, tsum_mul_left]
    rw [tsum_mul_right]
    exact (mul_le_mul hAb hBb (tsum_nonneg hBi)
      (div_nonneg C.line_pos.le C.scale_pos.le)).trans_eq (mul_comm _ _)
  · have hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ s Ci Cg := by
      simpa only [vacuumPlanarSpatial_sectionDiagonal_zero] using C
    have hL : HasSum line (physicalTorusUVIntegratedDiagonal G O 0 i) := by
      rw [physicalT3_uvIntegratedDiagonal_zero_eq_planeSymbol G O i]
      simpa only [line, vacuumPlanarSpatial_sectionDiagonal_zero, jetLegMultiplier_zero, one_mul] using
        (physicalT3_uvCorrectionJetLine_hasSum_fourier (sourceFastSetup S.family S.member) O
          hM hC w JetMultiIndex.zero JetMultiIndex.zero q (infraredCharacterMomentum_mem _)).2
    have hweight (x : Pt) : 1 ≤ W x :=
      Real.one_le_exp (mul_nonneg C.kappa_nonneg (Real.sqrt_nonneg _))
    let P (a : Σ n : ℕ, Fin n → Pt) := ∏ j, W (a.2 j)
    have hP (a : Σ n : ℕ, Fin n → Pt) : 1 ≤ P a :=
      Finset.one_le_prod₀ fun _ _ => hweight _
    rw [div_eq_mul_inv]
    exact hasSum_mul_of_weightedMass line path W P hweight hP hs hL hpath

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
