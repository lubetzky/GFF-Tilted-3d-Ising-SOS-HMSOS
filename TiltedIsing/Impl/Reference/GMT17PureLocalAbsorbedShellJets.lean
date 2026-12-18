-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalRadialGevrey
public import TiltedIsing.Impl.RG.InfraredCovarianceJetCalculus
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed

/-! # Uniform scale-one jets of the absorbed reference covariance

The scalar cutoff is the prescribed one. On the support annulus the ratio
factor and the chiral dispersion have uniform lower bounds. Off the
annulus the multiplier vanishes locally. This gives the common constants
needed in the positive spatial BBF majorant.
-/

public section

open Set Filter
open scoped ContDiff Topology BigOperators

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

variable (P : GMT20Parameters) (c0 : ℝ)

private noncomputable def dispersionCLM (w : ℤˣ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  P.sqrtDisc •
    ((-Complex.I) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
      ((w : ℤ) : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))

private theorem dispersionCLM_apply (w : ℤˣ) (q : ℝ × ℝ) :
    P.dispersionCLM w q = P.dispersion w (P.chart q) := by
  rw [dispersion_chart]
  simp only [dispersionCLM, ContinuousLinearMap.smul_apply, add_apply,
    ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul]
  rfl

private theorem ratio_factor_norm_lower {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (q : ℝ × ℝ) :
    1 / 2 ≤ ‖1 + z * (P.irCutoff c0 0 q : ℂ)‖ := by
  have hq := P.irCutoff_mem c0 0 q
  refine le_trans ?_ (norm_one_add_ge (x := z * (P.irCutoff c0 0 q : ℂ)))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq.1]
  linarith [mul_le_of_le_one_right (norm_nonneg z) hq.2]

private theorem ratio_factor_uniform_jets (hc : 0 < c0) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
        AdaptedBallJets (fun q => 1 + z * (P.irCutoff c0 0 q : ℂ)) A B c0 := by
  obtain ⟨hs, C, R, hC, hR, hj⟩ := isGevreyTwo_ofReal (P.irCutoff_gevrey c0 hc 0)
  let B := max 1 R
  refine ⟨1 + C, B, by positivity, hR.trans_le (le_max_right _ _), ?_⟩
  intro z hz q _ a b
  rw [shellMultiPartial_add_const_mul contDiff_const hs z a b q]
  have hder : ‖shellMultiPartial (fun q => (P.irCutoff c0 0 q : ℂ)) (a, b) q‖ ≤
      C * B ^ (a + b) * (Nat.factorial (a + b) : ℝ)^2 :=
    (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hs.contDiffOn q
      (Set.mem_univ q) a b).trans ((hj (a + b) q).trans (by gcongr; exact le_max_right _ _))
  have hzder : ‖z * shellMultiPartial (fun q => (P.irCutoff c0 0 q : ℂ)) (a, b) q‖ ≤
      C * B ^ (a + b) * (Nat.factorial (a + b) : ℝ)^2 := by
    rw [norm_mul]
    calc
      _ ≤ 1 * (C * B ^ (a + b) * (Nat.factorial (a + b) : ℝ)^2) :=
        mul_le_mul (hz.trans (by norm_num)) hder (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  by_cases hab : a + b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a b
    rw [show shellMultiPartial (fun _ : ℝ × ℝ => (1 : ℂ)) (0, 0) q = 1 by
      simp [shellMultiPartial, shellPartialXIterate, shellPartialYIterate]]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    simpa using add_le_add_left hzder 1
  · rw [congrFun (shellMultiPartial_const a b 1 (by omega)) q, zero_add]
    exact hzder.trans (by gcongr; linarith)

private theorem shell_annulus_support (hc : 0 < c0) (z : ℂ) (w : ℤˣ) :
    Function.support (P.shellMultiplier c0 0 z w) ⊆
      {q | c0 / 4 ≤ planeNorm q ∧ planeNorm q ≤ c0} := by
  intro q hq
  constructor
  · by_contra! h
    apply hq
    have e : P.irShell c0 0 q = 0 :=
      P.irShell_eq_zero_of_lt c0 hc 0 (by norm_num at *; exact h)
    simp [shellMultiplier, absorbedShell, e]
  · by_contra! h
    exact hq (P.shellMultiplier_eq_zero_of_le c0 hc 0 z w (by simpa using h.le))

/-- The scale-one absorbed shell has one set of Gevrey constants for
both chiralities and all ratios in the closed half-disc. -/
theorem shellMultiplier_zero_uniform_jets (hc : 0 < c0) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ w q a b,
        ‖shellMultiPartial (P.shellMultiplier c0 0 z w) (a, b) q‖ ≤
          A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ)^2 := by
  obtain ⟨K, R, hK, hR, hratio⟩ := P.ratio_factor_uniform_jets c0 hc
  have hcut := isGevreyTwo_sub (P.irCutoff_gevrey c0 hc 0) (P.irCutoff_gevrey c0 hc 1)
  obtain ⟨hf, C, S, hC, hS, hfj⟩ := isGevreyTwo_ofReal hcut
  let M := 1 + ∑ w : ℤˣ, ((c0 + 1) * ‖P.dispersionCLM w‖ + 1)
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := P.sqrtDisc * (c0 / 8)
  have hδ : 0 < δ := mul_pos P.sqrtDisc_pos (by positivity)
  let J := 2 * (R + 1)
  have hJ : 0 < J := by dsimp [J]; positivity
  let T := max S (4 * J * (1 + δ⁻¹ * (K * M)))
  have hT : 0 < T := hS.trans_le (le_max_left _ _)
  refine ⟨(3 / 2 * C) * δ⁻¹, 2 * T, by positivity, by positivity, ?_⟩
  intro z hz w q a b
  let f := fun x => (P.irShell c0 0 x : ℂ)
  let d := fun x => (1 + z * (P.irCutoff c0 0 x : ℂ)) * P.dispersionCLM w x
  have hd : ContDiff ℝ ∞ d :=
    (contDiff_const.add (contDiff_const.mul (P.contDiff_irCutoff_complex c0 hc 0))).mul
      (P.dispersionCLM w).contDiff
  have hmul (x : ℝ × ℝ) :
      P.shellMultiplier c0 0 z w x = (fun y => (1 + z) * f y * (d y)⁻¹) x := by
    simp only [f, d, shellMultiplier, absorbedShell, P.dispersionCLM_apply, div_eq_mul_inv,
      mul_inv_rev]
    ring
  let U := {x | d x ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun hd.continuous continuous_const
  let K₀ := {x : ℝ × ℝ | c0 / 4 ≤ planeNorm x ∧ planeNorm x ≤ c0}
  have hK₀ : IsClosed K₀ :=
    (isClosed_le continuous_const continuous_planeNorm).inter
      (isClosed_le continuous_planeNorm continuous_const)
  by_cases hq : q ∈ K₀
  · have hqnorm : ‖q‖ ≤ c0 := (norm_le_planeNorm q).trans hq.2
    have hlow : δ ≤ ‖d q‖ := by
      rw [show d q = _ from rfl, norm_mul, P.dispersionCLM_apply, P.norm_dispersion_chart]
      dsimp [δ]
      calc
        _ = (1 / 2) * (P.sqrtDisc * (c0 / 4)) := by ring
        _ ≤ _ := by
          exact mul_le_mul (P.ratio_factor_norm_lower c0 hz q)
            (mul_le_mul_of_nonneg_left hq.1 P.sqrtDisc_pos.le)
            (mul_nonneg P.sqrtDisc_pos.le (by positivity)) (norm_nonneg _)
    have hqU : q ∈ U := norm_pos_iff.mp (hδ.trans_le hlow)
    have hL : AdaptedBallJets (P.dispersionCLM w) M 1 c0 := by
      have hw := Finset.single_le_sum
        (f := fun w : ℤˣ => (c0 + 1) * ‖P.dispersionCLM w‖ + 1)
        (fun _ _ => by positivity) (Finset.mem_univ w)
      have hb := adaptedLinearCoordinate_ballJets (P.dispersionCLM w) hc.le
      intro x hx i j
      refine (hb x hx i j).trans ?_
      gcongr
      exact hw.trans (le_add_of_nonneg_left zero_le_one)
    have hdjet : AdaptedBallJets d (K * M) J c0 :=
      adaptedBallJets_mul
        (contDiff_const.add (contDiff_const.mul (P.contDiff_irCutoff_complex c0 hc 0)))
        (P.dispersionCLM w).contDiff hK hR hM zero_lt_one (hratio z hz) hL
    have hinv := shellMultiPartial_inverse_gevreyTwo hU hd.contDiffOn (fun _ hx => hx)
      q hqU δ (K * M) J hδ (mul_pos hK hM) hJ hlow (hdjet q hqnorm)
    have hF : ContDiff ℝ ∞ f := hf
    rw [funext hmul]
    apply shellMultiPartial_mul_gevreyTwo_bound hU (contDiff_const.mul hF).contDiffOn
      (hd.contDiffOn.inv (fun _ hx => hx)) q hqU (3 / 2 * C) δ⁻¹ T
      (by positivity) (by positivity) hT.le
    · intro i j
      rw [shellMultiPartial_const_mul hF]
      have hz' : ‖1 + z‖ ≤ 3 / 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      have hj := (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hF.contDiffOn q
        (Set.mem_univ q) i j).trans (hfj (i + j) q)
      rw [norm_mul]
      calc
        _ ≤ (3 / 2) * (C * S^(i + j) * (Nat.factorial (i + j) : ℝ)^2) :=
          mul_le_mul hz' hj (norm_nonneg _) (by norm_num)
        _ = (3 / 2 * C) * S^(i + j) * (Nat.factorial (i + j) : ℝ)^2 := by ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · intro i j
      exact (hinv i j).trans (by gcongr; exact le_max_right _ _)
  · have he : P.shellMultiplier c0 0 z w =ᶠ[𝓝 q] (fun _ => (0 : ℂ)) := by
      filter_upwards [hK₀.isOpen_compl.mem_nhds hq] with x hx
      exact Function.notMem_support.mp (fun h => hx (P.shell_annulus_support c0 hc z w h))
    simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
      ← infraredDirectionalJet_eq_partialY]
    rw [(infraredDirectionalJet_congr (1, 0) a
      (infraredDirectionalJet_congr (0, 1) b he)).eq_of_nhds]
    simp [infraredDirectionalJet_const]
    positivity

end TiltedIsing.Impl.Reference.GMT20Parameters
