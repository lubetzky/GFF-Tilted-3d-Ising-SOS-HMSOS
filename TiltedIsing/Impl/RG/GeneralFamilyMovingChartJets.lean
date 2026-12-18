-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartFourier
import TiltedIsing.Impl.RG.CoefficientRgScaledRemainderJets
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # The rescaled reciprocal for the moving covariance correction

§5.4.1 [`sec:infrared-scales`]. At the outer scale the normalized denominator is the
moving differential plus the scale times the normalized curvature.
The numerator uses GMT17 (C.3) at the native half-scale.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter
open scoped ContDiff Topology
open TiltedIsing.Impl.Reference.GMT17NativeShell (unitProfile)

private theorem chartJet_zero_of_eventually_zero {g : ℝ × ℝ → ℂ} {q : ℝ × ℝ}
    (h : g =ᶠ[𝓝 q] (fun _ => (0 : ℂ))) (a b : ℕ) :
    shellMultiPartial g (a,b) q = 0 := by
  simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
    ← infraredDirectionalJet_eq_partialY]
  rw [(infraredDirectionalJet_congr (1,0) a
    (infraredDirectionalJet_congr (0,1) b h)).eq_of_nhds]
  simp [infraredDirectionalJet_const]

/-- With common chart bounds and the scaled Gevrey estimate for the
full dispersion, the correction has common normalized jets after a
single positive outer-scale cap. -/
theorem movingNativeCorrection_uniformJets_of_scaledHigherDerivatives
    {ι : Type*} (O : ι → AdaptedInfraredCutoffData) (χ : ℝ × ℝ → ℝ)
    (hχ : IsGevreyTwo χ) (hprofile : ∀ i, (O i).shell.chi = χ)
    {M I E Q : ℝ} (hM : 0 < M) (hI : 0 < I) (hE : 0 < E) (hQ : 0 < Q)
    (hmap : ∀ i, ‖(O i).A.toContinuousLinearMap‖ ≤ M)
    (hinv : ∀ i, ‖(O i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hDisp : ∀ i n q, ‖iteratedFDeriv ℝ (n+2) (O i).shell.D q‖ ≤
      E * (Q / (O i).shell.dStar.val)^n * (Nat.factorial (n+2) : ℝ)^2) :
    ∃ S A B : ℝ, 0 < S ∧ 0 < A ∧ 0 < B ∧
      ∀ i, (O i).shell.dStar.val ≤ S → ∀ w,
        ShellRescaledGevreyJets (movingNativeCorrectionSymbol (O i) w)
          (infraredScale (O i).shell 0) A B := by
  let R := 2 * max I 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨U,V,hU,hV,hrem⟩ := coefficientRgRescaledRemainder_uniform_of_scaledHigherDerivatives
    (fun i => (O i).shell) hE hQ hR.le hDisp
  let cutoff (q : ℝ × ℝ) : ℂ := (χ q : ℂ) - (unitProfile ((2 : ℝ) • q) : ℂ)
  have hc : IsGevreyTwo cutoff := isGevreyTwo_sub (isGevreyTwo_ofReal hχ)
    (isGevreyTwo_comp_continuousLinearMap (fun q => (unitProfile q : ℂ))
      (isGevreyTwo_ofReal TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey)
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)))
  obtain ⟨F,H,hF,hH,hcutSm,hcutJets⟩ :=
    uniformGevreyTwo_comp_linearMap cutoff hc (fun i => (O i).A.toContinuousLinearMap) M hM.le hmap
  let S := min 1 ((1 / 4) / U)
  let L := (R + 1) * (2 * M) + 1
  let P := max 1 (max H V)
  let T := max P (4*P*(1+4*(L+U)))
  have hL : 0 < L := by dsimp [L]; positivity
  have hP : 0 < P := zero_lt_one.trans_le (le_max_left _ _)
  have hT : 0 < T := hP.trans_le (le_max_left _ _)
  have hHP : H ≤ P := (le_max_left _ _).trans (le_max_right _ _)
  have hVP : V ≤ P := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨S, F*4, 2*T, lt_min one_pos (by positivity), by positivity, by positivity, ?_⟩
  intro i hi w
  let D := O i
  let s := infraredScale D.shell 0
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hs₁ : s ≤ 1 := (infraredScale_le_dStar _ _).trans (hi.trans (min_le_left _ _))
  have hsU : s * U ≤ 1/4 :=
    (le_div_iff₀ hU).mp ((infraredScale_le_dStar _ _).trans (hi.trans (min_le_right _ _)))
  let cut (q : ℝ × ℝ) := cutoff (D.A q)
  let den := adaptedNormalizedRescaledDispersion D 0 w
  let ann := criticalRescaledAnnulus D
  have hcut (q : ℝ × ℝ) : cut q = movingNativeCorrectionNumerator D (s • q) := by
    have hsN : infraredScale (movingNativeChart D).shell 0 = s / 2 := by
      simp only [s, infraredScale, pow_zero, div_one]
      rfl
    have hsmul : (s/2)⁻¹ • (s • q) = (2 : ℝ) • q := by
      rw [smul_smul]
      congr 1
      field_simp
    simp only [cut, cutoff, movingNativeCorrectionNumerator, Complex.ofReal_sub,
      adaptedInfraredCutoff, nativeAdaptedInfraredCutoff, hsN, hsmul]
    have hχD : D.shell.chi = χ := hprofile i
    rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul, hχD,
      show (movingNativeChart D).A = D.A from rfl, map_smul]
  have hcutSupport : Function.support cut ⊆ ann := by
    intro q hq
    have h := movingNativeCorrection_support D (show s • q ∈
      Function.support (movingNativeCorrectionNumerator D) from by
        rwa [Function.mem_support, ← hcut])
    have hscale : momentumNorm (D.A (s • q)) = s * momentumNorm (D.A q) := by
      rw [map_smul]
      exact momentumNorm_scale _ _ hs
    have h₁ : s/2 ≤ s * momentumNorm (D.A q) := hscale ▸ h.1
    have h₂ : s * momentumNorm (D.A q) ≤ 2*s := hscale ▸ h.2
    change (1/2 : ℝ) ≤ momentumNorm (D.A q) ∧ momentumNorm (D.A q) ≤ 2
    constructor <;> nlinarith
  have hdenSm : ContDiff ℝ ∞ den := by
    have hd : ContDiff ℝ ∞ (fun x => D.shell.D (D.shell.p w + s • x)) :=
      D.shell.D_gevreyTwo.1.comp (contDiff_const.add (contDiff_id.const_smul s))
    change ContDiff ℝ ∞ (fun x => D.shell.D (D.shell.p w + s • x) / (s : ℂ))
    simp only [div_eq_mul_inv]
    exact hd.mul contDiff_const
  have hformula : shellRescaledMultiplier (movingNativeCorrectionSymbol D w) s =
      fun q => cut q / den q := by
    funext q
    rw [hcut]
    change (s : ℂ) * (_ / localDispersion D.shell w (s • q)) =
      _ / (localDispersion D.shell w (s • q) / (s : ℂ))
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [ShellRescaledGevreyJets, hformula]
  have hcs : ContDiff ℝ ∞ cut := hcutSm i
  intro q a b
  by_cases hq : q ∈ ann
  · let l := D.shell.differential w
    let e := normalizedRescaledDispersionRemainder D.shell 0 w
    have he : ContDiff ℝ ∞ e := normalizedRescaledDispersionRemainder_contDiff _ _ _
    have hdenEq : den = fun x => l x + (s : ℂ) * e x :=
      funext (adaptedNormalizedRescaledDispersion_eq_linear_add D 0 w)
    have hqR : ‖q‖ ≤ R :=
      (criticalRescaledAnnulus_norm_le D hq).trans
        (mul_le_mul_of_nonneg_left (max_le_max (hinv i) le_rfl) (by norm_num))
    have he₀ : ‖e q‖ ≤ U := by simpa only [norm_iteratedFDeriv_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] using hrem i 0 w q hqR 0
    have hlin : 1/2 ≤ ‖l q‖ := by
      change 1/2 ≤ ‖linearDispersion D.shell w q‖
      rw [adaptedLinearDispersion_norm]
      exact hq.1
    have hlo : (1/4 : ℝ) ≤ ‖den q‖ := by
      have herr : ‖(s : ℂ) * e q‖ ≤ 1/4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
        exact (mul_le_mul_of_nonneg_left he₀ hs.le).trans hsU
      have hl := norm_sub_le (l q + (s : ℂ) * e q) ((s : ℂ) * e q)
      rw [add_sub_cancel_right, ← congrFun hdenEq q] at hl
      linarith
    have hlinNorm : ‖l‖ ≤ 2*M := by
      apply l.opNorm_le_bound (by positivity)
      intro x
      change ‖linearDispersion D.shell w x‖ ≤ _
      rw [adaptedLinearDispersion_norm]
      exact (momentumNorm_le_sqrt_two_mul_productNorm _).trans (by
        have h := (D.A.toContinuousLinearMap.le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hmap i) (norm_nonneg x))
        have h₂ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
        change ‖D.A x‖ ≤ M * ‖x‖ at h
        rw [mul_assoc]
        exact mul_le_mul h₂ h (norm_nonneg _) (by norm_num))
    have hlJ : AdaptedRemainderBallJets l L P R :=
      adaptedRemainderBallJets_mono (adaptedRemainderLinearCoordinate_ballJets l hR.le)
        (by dsimp [L]; gcongr) zero_le_one (le_max_left _ _)
    have hdJ (u v : ℕ) : ‖shellMultiPartial den (u,v) q‖ ≤
        (L+U)*P^(u+v)*(Nat.factorial (u+v) : ℝ)^2 := by
      have heJ := (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ he.contDiffOn q
        (Set.mem_univ q) u v).trans (hrem i 0 w q hqR (u+v))
      rw [hdenEq, shellMultiPartial_add_const_mul l.contDiff he]
      have h := (norm_add_le (shellMultiPartial l (u,v) q) ((s : ℂ)*shellMultiPartial e (u,v) q)).trans
        (add_le_add (hlJ q hqR u v) (show ‖(s : ℂ)*shellMultiPartial e (u,v) q‖ ≤
          U*P^(u+v)*(Nat.factorial (u+v) : ℝ)^2 by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
          exact (mul_le_of_le_one_left (norm_nonneg _) hs₁).trans (heJ.trans (by gcongr))))
      exact h.trans_eq (by ring)
    let N := {x | den x ≠ 0}
    have hN : IsOpen N := isOpen_ne_fun hdenSm.continuous continuous_const
    have hqN : q ∈ N := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/4).trans_le hlo)
    have hinvJ (u v : ℕ) : ‖shellMultiPartial (fun x => (den x)⁻¹) (u,v) q‖ ≤
        (4 : ℝ)*T^(u+v)*(Nat.factorial (u+v) : ℝ)^2 := by
      have h := shellMultiPartial_inverse_gevreyTwo hN hdenSm.contDiffOn (fun _ hx => hx)
        q hqN (1/4) (L+U) P (by norm_num) (by positivity) hP hlo hdJ u v
      norm_num only [one_div, inv_inv] at h
      exact h.trans (by gcongr; exact le_max_right _ _)
    simp only [div_eq_mul_inv]
    apply shellMultiPartial_mul_gevreyTwo_bound hN hcs.contDiffOn
      (hdenSm.contDiffOn.inv (fun _ hx => hx)) q hqN F 4 T hF.le (by norm_num) hT.le _ hinvJ
    intro u v
    have hJ := (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hcs.contDiffOn q
      (Set.mem_univ q) u v).trans (hcutJets i (u+v) q)
    exact hJ.trans (by gcongr; exact hHP.trans (le_max_left _ _))
  · have hz : (fun x => cut x / den x) =ᶠ[𝓝 q] (fun _ => (0 : ℂ)) := by
      filter_upwards [(criticalRescaledAnnulus_isClosed D).isOpen_compl.mem_nhds hq] with x hx
      rw [Function.notMem_support.mp (fun h => hx (hcutSupport h)), zero_div]
    rw [chartJet_zero_of_eventually_zero hz, norm_zero]
    positivity

end TiltedIsing.Impl.RG.Weak51

