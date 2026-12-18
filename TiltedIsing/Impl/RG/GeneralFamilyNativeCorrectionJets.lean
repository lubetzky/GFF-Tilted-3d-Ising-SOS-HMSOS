-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyNativeFirstStepCorrection
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import TiltedIsing.Impl.RG.InfraredAdaptedCutoffEstimates
import TiltedIsing.Impl.RG.InfraredCovarianceSymbolDecay
import TiltedIsing.Impl.RG.InfraredCovarianceSpatialScaling
import Mathlib.Tactic

/-! # Coordinate Gevrey estimates for the fixed-scale covariance correction

§5.4.1 [`sec:infrared-scales`]. The reciprocal is estimated on the annulus containing the
cutoff difference. Outside that annulus the multiplier vanishes locally.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Lozenge Dimers
open scoped ContDiff Topology FourierTransform
open TiltedIsing.Impl.Reference.GMT17NativeShell (unitProfile)

private theorem correctionNumerator_gevrey (d : ℝ) (hd : 0 < d)
    (A : AdaptedInfraredCutoffData) :
    IsGevreyTwo (fun q => ((firstParametersBump d 0 q -
      nativeAdaptedInfraredCutoff A 0 q : ℝ) : ℂ)) := by
  obtain ⟨B,R,hB,hR,hjet⟩ := firstParametersBump_gevrey d hd 0
  have hb : IsGevreyTwo (firstParametersBump d 0) := by
    refine ⟨firstParametersBump_contDiff d 0,B,R*d⁻¹,hB,by positivity,?_⟩
    intro n q
    simpa only [mul_pow, mul_assoc, mul_left_comm, mul_comm] using hjet n q
  let S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (infraredScale A.shell 0)⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hn : IsGevreyTwo (nativeAdaptedInfraredCutoff A 0) :=
    isGevreyTwo_comp_continuousLinearMap unitProfile
      TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey
      (A.A.toContinuousLinearMap.comp S)
  exact isGevreyTwo_ofReal (isGevreyTwo_sub hb hn)

private theorem correctionPartial_zero {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ}
    (hz : f =ᶠ[𝓝 q] (fun _ => (0 : ℂ))) (a b : ℕ) :
    shellMultiPartial f (a,b) q = 0 := by
  simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
    ← infraredDirectionalJet_eq_partialY]
  rw [(infraredDirectionalJet_congr (1,0) a
    (infraredDirectionalJet_congr (0,1) b hz)).eq_of_nhds]
  simp [infraredDirectionalJet_const]

/-- The actual fixed-scale correction has factorial-square momentum jets,
including across both zero regions. -/
theorem nativeFirstStepCorrectionSymbol_coordinateJets
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hboundary : 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (A : AdaptedInfraredCutoffData) (hD : A.shell.D = kasteleynSymbol w)
    (hp₀ : A.shell.p 0 = liquidRootPlus w) (hp₁ : A.shell.p 1 = liquidRootMinus w)
    (hmargin : 2*A.shell.dStar.val*‖A.A.symm.toContinuousLinearMap‖ ≤ d) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ (i : Fin 2) q a b,
      ‖shellMultiPartial (nativeFirstStepCorrectionSymbol d A i) (a,b) q‖ ≤
        C * R^(a+b) * (Nat.factorial (a+b) : ℝ)^2 := by
  let f := nativeFirstStepCorrectionSymbol d A
  let χ (q : ℝ × ℝ) : ℂ :=
    ((firstParametersBump d 0 q - nativeAdaptedInfraredCutoff A 0 q : ℝ) : ℂ)
  obtain ⟨r,m,hr,hm,hsupp,hfloor⟩ :=
    nativeFirstStepCorrection_annulus w d hd hboundary hsep A hD hp₀ hp₁ hmargin
  obtain ⟨hχ,B,S,hB,hS,hχjet⟩ := correctionNumerator_gevrey d hd A
  obtain ⟨hdisp,D,T,hDpos,hT,hDjet⟩ := A.shell.D_gevreyTwo
  let K := {q : ℝ × ℝ | r ≤ ‖q‖ ∧ ‖q‖ ≤ 2*d}
  have hK : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  let U := max S (4*T*(1 + m⁻¹*D))
  have hU : 0 < U := hS.trans_le (le_max_left _ _)
  refine ⟨B*m⁻¹,2*U,by positivity,by positivity,?_⟩
  intro i q a b
  let μ := localDispersion A.shell i
  have hμ : ContDiff ℝ ∞ μ := hdisp.comp (contDiff_const.add contDiff_id)
  have hformula : f i = fun p => χ p * (μ p)⁻¹ := by
    funext p
    exact div_eq_mul_inv _ _
  by_cases hq : q ∈ K
  · let V := {p | μ p ≠ 0}
    have hV : IsOpen V := isOpen_ne_fun hμ.continuous continuous_const
    have hlow : m ≤ ‖μ q‖ := hfloor i q hq.1 hq.2
    have hqV : q ∈ V := norm_pos_iff.mp (hm.trans_le hlow)
    have hinv := shellMultiPartial_inverse_gevreyTwo hV hμ.contDiffOn
      (fun _ hp => hp) q hqV m D T hm hDpos hT hlow (by
        intro u v
        apply (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hμ.contDiffOn q
          (Set.mem_univ q) u v).trans
        change ‖iteratedFDeriv ℝ (u+v) (fun p => A.shell.D (A.shell.p i + p)) q‖ ≤ _
        simpa only [add_comm (A.shell.p i), iteratedFDeriv_comp_add_right] using
          hDjet (u+v) (q + A.shell.p i))
    change ‖shellMultiPartial (f i) (a,b) q‖ ≤ _
    rw [hformula]
    apply shellMultiPartial_mul_gevreyTwo_bound hV hχ.contDiffOn
      (hμ.contDiffOn.inv (fun _ hp => hp)) q hqV B m⁻¹ U hB.le (by positivity) hU.le
    · intro u v
      exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hχ.contDiffOn q
        (Set.mem_univ q) u v).trans ((hχjet (u+v) q).trans (by
          gcongr
          exact le_max_left _ _))
    · intro u v
      exact (hinv u v).trans (by
        gcongr
        exact le_max_right _ _)
  · have hz : f i =ᶠ[𝓝 q] (fun _ => (0 : ℂ)) := by
      filter_upwards [hK.isOpen_compl.mem_nhds hq] with p hp
      have hn : firstParametersBump d 0 p - nativeAdaptedInfraredCutoff A 0 p = 0 :=
        not_ne_iff.mp (fun h => hp (hsupp h))
      simp only [f,nativeFirstStepCorrectionSymbol,hn,Complex.ofReal_zero,zero_div]
    change ‖shellMultiPartial (f i) (a,b) q‖ ≤ _
    rw [correctionPartial_zero hz, norm_zero]
    positivity

/-- The fixed-scale correction and each spatial derivative have
stretched-exponential decay in the actual native chart scale. -/
theorem nativeFirstStepCorrection_spatialDecay
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hboundary : 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (A : AdaptedInfraredCutoffData) (hD : A.shell.D = kasteleynSymbol w)
    (hp₀ : A.shell.p 0 = liquidRootPlus w) (hp₁ : A.shell.p 1 = liquidRootMinus w)
    (hmargin : 2*A.shell.dStar.val*‖A.A.symm.toContinuousLinearMap‖ ≤ d)
    (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ i x,
      ‖shellMultiPartial (shellInverseFourierInterpolation (nativeFirstStepCorrectionSymbol d A i))
        (a,b) x‖ ≤ C * Real.exp (-c * Real.sqrt (A.shell.dStar.val * momentumNorm x)) := by
  let f := nativeFirstStepCorrectionSymbol d A
  let s := A.shell.dStar.val
  have hs : 0 < s := A.shell.dStar.property
  obtain ⟨C,R,hC,hR,hjets⟩ :=
    nativeFirstStepCorrectionSymbol_coordinateJets w d hd hboundary hsep A hD hp₀ hp₁ hmargin
  obtain ⟨r,m,hr,hm,hannulus,_⟩ :=
    nativeFirstStepCorrection_annulus w d hd hboundary hsep A hD hp₀ hp₁ hmargin
  obtain ⟨P,S,hP,hS,hpowers⟩ := adaptedInfraredMomentumPower_ballJets a b
    (show 0 ≤ 2*d by positivity)
  let K := Metric.closedBall (0 : ℝ × ℝ) (2*d)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨B,c,hB,hc,hdec⟩ := infrared_fourierIntegral_uniform_decay K hK
    (P*C) (2*(S+R)) (by positivity) (by positivity)
  let N : ℝ := ((2 * Real.pi)^2)⁻¹
  let c' := c / Real.sqrt (2 * Real.pi * Real.sqrt 2)
  refine ⟨N*B,c'/Real.sqrt s,by positivity,by positivity,?_⟩
  intro i x
  obtain ⟨hf,hcomp⟩ :=
    nativeFirstStepCorrectionSymbol_regular w d hd hboundary hsep A hD hp₀ hp₁ hmargin i
  let g (q : ℝ × ℝ) := infraredMomentumPower a b q * f i q
  have hgs : Function.support g ⊆ K := by
    intro q hq
    have hfq := Function.support_mul_subset_right (infraredMomentumPower a b) (f i) hq
    have hn : firstParametersBump d 0 q - nativeAdaptedInfraredCutoff A 0 q ≠ 0 := by
      intro hz
      exact hfq (by simp [f, nativeFirstStepCorrectionSymbol,hz])
    simpa only [K,Metric.mem_closedBall,dist_zero_right] using (hannulus hn).2
  have hfj : AdaptedBallJets (f i) C R (2*d) :=
    fun q _ => hjets i q
  have hprod := adaptedBallJets_mul (infraredMomentumPower_contDiff a b) hf
    hP hS hC hR hpowers hfj
  have hjprod (u v : ℕ) (q : ℝ × ℝ) :
      ‖shellMultiPartial g (u,v) q‖ ≤
        P*C * (2*(S+R))^(u+v) * (Nat.factorial (u+v) : ℝ)^2 := by
    by_cases hq : q ∈ K
    · exact hprod q (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hq) u v
    · have hz : g =ᶠ[𝓝 q] (fun _ => (0 : ℂ)) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hq] with y hy
        exact Function.notMem_support.mp (fun h => hy (hgs h))
      rw [correctionPartial_zero hz,norm_zero]
      positivity
  have hFourier := hdec g ((infraredMomentumPower_contDiff a b).mul hf) hgs
    (by
      intro n q
      simpa only [infraredDirectionalJet_eq_partialX, shellMultiPartial,
        shellPartialYIterate, Nat.add_zero] using hjprod n 0 q)
    (by
      intro n q
      simpa only [infraredDirectionalJet_eq_partialY, shellMultiPartial,
        shellPartialXIterate, Nat.zero_add] using hjprod 0 n q)
  rw [shellInverseFourierInterpolation_multiPartial hf hcomp]
  change ‖shellInverseFourierInterpolation g x‖ ≤ _
  have hpoint := infrared_scaledInverse_bound hB hc hFourier 1 one_pos 0 x
  simp only [Complex.ofReal_one,pow_zero,one_mul,mul_one,one_smul] at hpoint
  change _ ≤ N*B * Real.exp (-c' * Real.sqrt (momentumNorm x)) at hpoint
  have he : -(c'/Real.sqrt s) * Real.sqrt (s * momentumNorm x) =
      -c' * Real.sqrt (momentumNorm x) := by
    rw [Real.sqrt_mul hs.le]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hs)]
  change _ ≤ N*B * Real.exp (-(c'/Real.sqrt s) * Real.sqrt (s * momentumNorm x))
  rw [he]
  exact hpoint

end TiltedIsing.Impl.RG.Weak51

