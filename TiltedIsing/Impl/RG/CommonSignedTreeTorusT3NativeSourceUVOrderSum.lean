-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVCenteredDisc
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordCircleTaylor
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAnalytic
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingAnalytic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Positive Taylor orders of the based cutoff-zero vacuum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach NNReal Topology

noncomputable local instance uvOrderSumTopologicalAdd (n : ℕ) :
    IsTopologicalAddGroup (Algebra n) :=
  @IsTopologicalRing.isTopologicalAddGroup _ _ _
    (@NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance)

noncomputable local instance uvOrderSumContinuousSMul (n : ℕ) :
    ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private theorem siteOrder_analyticAt_of_fourier
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {E : Finset CoefficientRgEdge} (j : Fin 2) (k : ℕ)
    (fast : ℝ × ℝ → ℂ)
    (hC : physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j =
      torusFirstTreesMovingSiteCovariance T G.twist fast)
    (X : CoefficientRgFiniteSource E) :
    AnalyticAt ℂ (fun Y : CoefficientRgFiniteSource E =>
      physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites Y j k) X := by
  classical
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  have hterm (Y : CoefficientRgFiniteSource E) :
      physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites Y j k =
        ∑ p : Fin k → TorusFirstTreesInput T J,
          torusFirstTreesMovingSiteTupleCoefficient cut.cutoff.weights G.twist fast (fun _ => 0)
            0 0 (d := 0) Fin.elim0 p (fun z => torusFirstTreesPatchInputSign (torusFirstTreesInputPattern z) *
              torusFirstTreesMovingInputActivity D β ξ hT z) (torusFirstStepProjectSources T E Y) ∅ /
                (k.factorial : ℂ) := by
    unfold physicalTorusUVSiteLogOrder
    rw [hC]
    exact physicalTorusUVBareSiteOrder_eq_movingTupleSum D β ξ hT cut G.twist J
      (torusFirstStepProjectSources T E Y) fast (fun _ => 0) 0 0 k
  simp_rw [hterm]
  apply Finset.analyticAt_fun_sum
  intro p _
  simp only [torusFirstTrees_movingSiteTupleCoefficient_eq_sourceProduct]
  have hproj (q : RGTorusEdgeOrbit T) : AnalyticAt ℂ
      (fun Y : CoefficientRgFiniteSource E => torusFirstStepProjectSources T E Y q) X := by
    unfold torusFirstStepProjectSources
    apply Finset.analyticAt_fun_sum
    intro i _
    split_ifs
    · let f : CoefficientRgFiniteSource E →ₗ[ℂ] ℂ := LinearMap.proj i
      exact f.toContinuousLinearMap.analyticAt X
    · exact analyticAt_const
  have hfactor (i : Fin k) : AnalyticAt ℂ
      (fun Y : CoefficientRgFiniteSource E => torusFirstTreesInputSourceFactor
        (torusFirstStepProjectSources T E Y) (p i)) X := by
    cases p i with
    | inl P => exact P.val.analyticAt_fun_prod (fun q _ => (hproj q).cexp')
    | inr q => exact (hproj q.val).cexp'.sub analyticAt_const
  exact ((Finset.univ.analyticAt_fun_prod (fun i _ => hfactor i)).fun_mul analyticAt_const).div_const

/-- The Taylor readout of the cutoff-zero based vacuum is the sum of its
labelled positive connected orders. Centering acts only on the source
order zero, and the Gaussian determinant cancels in the based logarithm.
This is the finite-volume UV scalar in eq. (5.40) [`eq:finite-source-shell-difference`]. -/
theorem physicalT3_nativeUVSource_hasSum_siteOrders_of_discMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E)
    (hj : ∀ i, physicalTorusUVJetFactor G S O 0 i ≠ 0)
    (fast : ℝ × ℝ → ℂ)
    (hC : physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0 =
      torusFirstTreesMovingSiteCovariance T G.twist fast)
    {R₀ : ℝ≥0} (hR₀ : 0 < R₀) (B : ℝ) :
    let ord (X : CoefficientRgFiniteSource E) :=
      physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X 0
    let A X := grassmannScalarPart G.modes
      (physicalTorusCompensatedUVPolynomial D β ξ hT G S O cut r G.sites E X)
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ (R₀ : ℝ) →
      Summable (fun k => ‖ord X k‖) ∧ (∑' k, ‖ord X k‖) ≤ B) →
    HasSum (fun k => coefficientRgSourceTaylorReadout (fun X => ord X (k+1)) w)
      (coefficientRgSourceTaylorReadout (fun X => Complex.log (A X / A 0)) w) := by
  intro ord A hAbsolute
  have ho k X := siteOrder_analyticAt_of_fourier D β ξ hT G S O cut r (E := E) 0 k fast hC X
  obtain ⟨nr, hnr, hnle, hCentered⟩ :=
    physicalT3_nativeUV_centeredDisc_of_absoluteMass (fun k X => ord X k)
      (show 0 < (R₀ : ℝ) from hR₀) (fun k X _ => ho k X) hAbsolute
  let R : ℝ≥0 := ⟨nr, hnr.le⟩
  have hR : 0 < R := hnr
  have hMass X (hX : ‖X‖ ≤ (R : ℝ)) :
      Summable (fun k => ‖ord X k‖) ∧ (∑' k, ‖ord X k‖) ≤ B :=
    hAbsolute X (hX.trans hnle)
  have hzero : ‖(0 : CoefficientRgFiniteSource E)‖ ≤ (R : ℝ) := by simp
  have hVac X (hX : ‖X‖ ≤ (R : ℝ)) :=
    physicalT3_nativeUVSourceScalar_of_summableOrders D β ξ hT G S O cut r X hj
      (hMass 0 hzero).1 (hMass X hX).1 (hCentered X hX)
  let row k (X : CoefficientRgFiniteSource E) := ord X (k+1) - ord 0 (k+1)
  let total X := Complex.log (A X / A 0)
  have ha : AnalyticAt ℂ A 0 :=
    (grassmannScalarPart G.modes).toContinuousLinearMap.analyticAt _ |>.comp
      (physicalTorusCompensatedUVPolynomial_analyticAt D β ξ hT G S O cut r G.sites E 0)
  have hA : A 0 ≠ 0 := (hVac 0 hzero).1
  have hTotal : AnalyticAt ℂ total 0 :=
    (ha.div_const (c := A 0)).clog (by simpa only [div_self hA] using Complex.one_mem_slitPlane)
  have hRows k X : AnalyticAt ℂ (row k) X := (ho _ _).fun_sub analyticAt_const
  have hm X (hX : ‖X‖ ≤ (R : ℝ)) :
      Summable (fun k => ‖row k X‖) ∧ (∑' k, ‖row k X‖) ≤ B + B := by
    have hs := (hMass X hX).1.add (hMass 0 hzero).1
    have hs' := hs.comp_injective Nat.succ_injective
    have hle (k : ℕ) : ‖row k X‖ ≤ ‖ord X (k+1)‖ + ‖ord 0 (k+1)‖ := norm_sub_le _ _
    have hb := hs'.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    exact ⟨hb, (hb.tsum_le_tsum hle hs').trans <| by
      have hshift := hs.sum_add_tsum_nat_add 1
      rw [Finset.range_one, Finset.sum_singleton] at hshift
      refine (le_add_of_nonneg_left (by positivity)).trans (hshift.le.trans ?_)
      rw [(hMass X hX).1.tsum_add (hMass 0 hzero).1]
      exact add_le_add (hMass X hX).2 (hMass 0 hzero).2⟩
  have hEq : total =ᶠ[𝓝 0] fun X => ∑' k, row k X := by
    filter_upwards [Metric.ball_mem_nhds (0 : CoefficientRgFiniteSource E) (show 0 < (R : ℝ) from hR)] with X hX
    have hX' : ‖X‖ ≤ (R : ℝ) := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hX)
    have hs := (hMass X hX').1.of_norm.sub (hMass 0 hzero).1.of_norm
    have hZero : ord X 0 - ord 0 0 = 0 := by
      simp [ord, physicalTorusUVSiteLogOrder, firstSourceOrdinaryLogCoefficient]
    exact (hVac X hX').2.2.trans (by
      have h := (hasSum_nat_add_iff' 1).mpr hs.hasSum
      simpa only [Finset.range_one, Finset.sum_singleton, hZero, sub_zero] using h.tsum_eq.symm)
  have h := sourceTaylorReadout_allWord_hasSum_of_discMass row total hRows hTotal hR (B + B) hm hEq (m+1) w
  refine h.congr_fun fun k => ?_
  unfold coefficientRgSourceTaylorReadout
  let f (X : CoefficientRgFiniteSource E) := ord X (k+1)
  let g (_ : CoefficientRgFiniteSource E) := ord 0 (k+1)
  have hg : ContDiffAt ℂ (m+1 : ℕ) g 0 := contDiffAt_const
  have hf : ContDiffAt ℂ (m+1 : ℕ) f 0 := (ho (k+1) 0).contDiffAt
  change _ * iteratedFDeriv ℂ (m+1) f 0 _ = _ * iteratedFDeriv ℂ (m+1) (f - g) 0 _
  rw [iteratedFDeriv_sub_apply hf hg]
  have hg0 : iteratedFDeriv ℂ (m+1) g 0 = 0 :=
    congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℂ) (E := CoefficientRgFiniteSource E)
      (Nat.succ_ne_zero m) (ord 0 (k+1))) 0
  rw [hg0, sub_zero]

end TiltedIsing.Impl.RG.Packet3
