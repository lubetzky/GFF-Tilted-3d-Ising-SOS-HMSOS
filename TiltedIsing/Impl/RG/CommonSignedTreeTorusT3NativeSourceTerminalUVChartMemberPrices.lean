-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVPatchPrice
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeInputCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterFourierPhase
import TiltedIsing.Impl.RG.FirstTreesConvolutionBudgets
import TiltedIsing.Impl.RG.FirstStepFamilyExternalPeriodization

/-! # Actual selected shell-zero patch and line prices -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal

local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- At the selected moving member the original compensated
covariance pays both the residual patch and the selected support line.
The line rate may be decreased to the rate used by the two receivers. -/
theorem physicalT3_uvShellZero_memberPrices_of_supportBound
    (W : CoefficientRgCompactLiquidWeightSet) {support H lo η : ℝ}
    (hSupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo) (hη : 0 < η) :
    ∃ cap > 0, ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
      ∃ M L a : ℝ, 0 < M ∧ 0 < L ∧ 0 < a ∧
      ∀ {T : RGTorusShape} (hShape : rgTorusShapeNorm T ≤ H)
        (hN : lo ≤ (T.scale : ℝ) * (s.val / 2))
        (G : CoefficientRgSampledPhysicalGrid T) (i : W.weights)
        (S : LastModeMovingCoordinates T G.twist) (hS : S.family = P.fast i)
        (r : ℝ) (hr : r ≠ 0)
        (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1),
        let z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar := hS ▸ S.member
        let O := P.O i z
        let cut := P.cut i
        let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
        (∀ {E : Finset CoefficientRgEdge} {k : ℕ}
          (h : PhysicalTorusOuterHistory J[T,E] (k+1) 1)
          (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
              TorusFirstTreesInputChart (torusFirstTreesInputPattern p)),
          uvPrincipalAllocatedPatchPrice (E := E) C chart cut.cutoff.weights G.twist η M h) ∧
        ∀ α : ℝ, 0 ≤ α → α ≤ a → ∀ x,
          (∑' y, ENNReal.ofReal (4 * Real.exp 4) * (2 * vacuumTorusSelectedSupportLine T α C x y)) ≤
            ENNReal.ofReal (32 * Real.exp 4 * L) := by
  obtain ⟨cap, hcap, preflight⟩ := physicalVacuumNativeTorus_inputs_of_supportBound hSupport hH hlo hη
  refine ⟨cap, hcap, ?_⟩
  intro s b P hs
  obtain ⟨M, L, a, hM, hL, ha, preflight⟩ := preflight P.C s hs
  refine ⟨M, L, a, hM, hL, ha, ?_⟩
  intro T hShape hN G i S hS r hr hy₀ hy₁ hy₂
  cases S with
  | mk V z discarded order J t scale hscale =>
    change V = P.fast i at hS
    subst V
    let S : LastModeMovingCoordinates T G.twist := ⟨P.fast i,z,discarded,order,J,t,scale,hscale⟩
    let O := P.O i z
    let cut := P.cut i
    have hSource : S.family.source.chart = kasteleynFamilyChart i.val := rfl
    have hSupp : firstStepFamilyMovingSupportConstant S.family.source = support := P.support_eq i
    have hd : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ P.d :=
      ((congrArg (· * s.val) hSupp).trans P.d_eq.symm).le
    have hμ := kasteleynMovingFastFamilyOf_mu i.val (P.Wt i) s b P.hb (P.hs i) (P.hbScale i) z
    have hO : S2PhysicalChart S.family S.member O := P.chart i z
    obtain ⟨⟨hSpec,hStencil⟩, _, _, hLine, _⟩ :=
      preflight G S O i.val P.d P.d_pos (P.angle i) (P.K i) hSource hμ hSupp.le rfl hO
        (P.covariance_eq i z) hd (P.inside i) cut (P.cut_eq i) (P.sep i) hShape hN r hr 0
    have hsep : 6 * cut.cutoff.d.val < ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖ := by
      rw [P.cut_eq i]
      exact P.sep i
    have hslow (p : Fin G.modes) (hp : physicalTorusUVIntegratedDiagonal G O 0 p ≠ 0) :
        0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid p).2⁻¹ := by
      let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) (G.grid p)
      have hq : adaptedInfraredCutoff O 0 q ≠ 0 := by
        intro ho
        have hn : nativeAdaptedInfraredCutoff (movingNativeChart O) 0 q = 0 := by
          by_contra h
          exact zero_ne_one (ho.symm.trans (movingNativeChart_outer_plateau O 0 q h))
        exact hp (by simp [physicalTorusUVIntegratedDiagonal, q, ho, hn])
      rw [physicalTorusOuterModeCutoff_eq_one_of_retained G S O i.val P.d P.d_pos
        (P.angle i) hSource hd hO (P.inside i) cut (P.cut_eq i) p
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)]
      exact zero_lt_one
    dsimp only
    refine ⟨fun {E k} h chart => ?_, hLine⟩
    have hw : (P.cut i).cutoff.weights = i.val := by rw [P.cut_eq i]; rfl
    apply physicalT3_uvShellZero_allocatedPatchPrice_of_spectralMass G S O cut _ r hr
      hsep hslow hy₀ hy₁ hy₂ h chart hη (sq_nonneg (η/4))
      (by rw [Real.sqrt_sq (by positivity : 0 ≤ η/4)]) hM.le
    · simpa only [uvTaggedNativeFastSample_one G S O hO,
        Fintype.card_congr (torusFirstStepModeQuotientEquiv T).symm.toEquiv] using hSpec
    · simpa only [hw, uvTaggedNativeFastSample_one G S O hO,
        Fintype.card_congr (torusFirstStepModeQuotientEquiv T).symm.toEquiv] using hStencil

/-- The exterior convolution on the selected cutoff uses the same
planar mass as its original member. -/
theorem physicalT3_uvShellZero_memberExterior_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (z : DressedSourceParameter s.val b) {α : ℝ} (hα : α ≤ P.C.externalExponent) :
    let cut := P.cut i
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    Summable (fun x => firstIntegrationSpatialWeight α x * ‖f x‖) ∧
      firstStepPlanarWeightedNorm α f ≤ P.C.externalMass := by
  intro cut f
  have hf : f = (P.K i).externalKernel z := by
    funext x
    change firstIntegrationExternalKernel (P.cut i).cutoff.weights (P.cut i).profile.toFun
      (2 * (P.cut i).cutoff.d.val) 0 x = (P.K i).externalKernel z x
    rw [P.cut_eq i, P.profile_eq i, (P.K i).external_fourier, funext (P.external_eq i z), P.scale_eq]
    simpa only [firstParametersCutoff, Fin.val_zero, pow_zero, one_mul] using
      firstStepFamily_periodicExternal_fourier i.val firstParametersProfile.support
        (mul_pos (by norm_num : (0 : ℝ) < 2) P.d_pos) (P.small i) 0 x
  rw [hf]
  obtain ⟨hs, hmass⟩ := firstTreeExternalWeightedL1_mono _ _ _ hα ((P.K i).external_summable z)
  exact ⟨hs, hmass.trans ((P.K i).external_mass z)⟩

end TiltedIsing.Impl.RG.Packet3
