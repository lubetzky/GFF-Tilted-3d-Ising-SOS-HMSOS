-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVLocalControl
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVJetReserve
import TiltedIsing.Impl.RG.CoefficientRgScaledCompensatingJets
import TiltedIsing.Impl.RG.CoefficientRgScaledRemainderJets
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Uniform rescaled jets of the absorbed correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Weak51
open scoped ContDiff Topology

private theorem jets_add_scaled {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {A B C E R : ℝ}
    (hB : 0 ≤ B) (hE : 0 ≤ E) (t : ℝ) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hfj : AdaptedRemainderBallJets f A B R) (hgj : AdaptedRemainderBallJets g C E R) :
    AdaptedRemainderBallJets (fun x => f x + (t : ℂ) * g x) (A+C) (max B E) R := by
  intro q hq a b
  rw [shellMultiPartial_add_const_mul hf hg]
  have h₁ := adaptedRemainderBallJets_mono hfj le_rfl hB (le_max_left B E) q hq a b
  have h₂ := adaptedRemainderBallJets_mono hgj le_rfl hE (le_max_right B E) q hq a b
  let pf := shellMultiPartial f (a,b) q
  let pg := shellMultiPartial g (a,b) q
  have hm : ‖(t : ℂ) * pg‖ ≤ ‖pg‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    exact mul_le_of_le_one_left (norm_nonneg _) ht₁
  calc
    ‖pf + (t : ℂ) * pg‖ ≤ ‖pf‖ + ‖(t : ℂ) * pg‖ := norm_add_le _ _
    _ ≤ ‖pf‖ + ‖pg‖ := add_le_add le_rfl hm
    _ ≤ A * max B E ^ (a+b) * (Nat.factorial (a+b) : ℝ)^2 +
        C * max B E ^ (a+b) * (Nat.factorial (a+b) : ℝ)^2 := add_le_add h₁ h₂
    _ = _ := by ring

private theorem zero_jet_of_eventually_zero {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ}
    (h : f =ᶠ[𝓝 q] (fun _ => (0 : ℂ))) (a b : ℕ) :
    shellMultiPartial f (a,b) q = 0 := by
  simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
    ← infraredDirectionalJet_eq_partialY]
  rw [(infraredDirectionalJet_congr (1,0) a
    (infraredDirectionalJet_congr (0,1) b h)).eq_of_nhds]
  simp [infraredDirectionalJet_const]

private noncomputable def nativeDifferenceProfile (χ : ℝ × ℝ → ℝ) (j : Fin 2) :
    ℝ × ℝ → ℝ :=
  fun q => χ q - TiltedIsing.Impl.Reference.GMT17NativeShell.unitProfile
    ((if j = 0 then (2 : ℝ) else 4) • q)

private theorem nativeDifferenceProfile_eq (O : AdaptedInfraredCutoffData)
    (χ : ℝ × ℝ → ℝ) (hχ : O.shell.chi = χ) (j : Fin 2) (q : ℝ × ℝ) :
    let s := O.shell.dStar.val
    nativeDifferenceProfile χ j (O.A q) =
      adaptedInfraredCutoff O 0 (s • q) -
        nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) (s • q) := by
  intro s
  have hs : 0 < s := O.shell.dStar.property
  have ht : infraredScale (movingNativeChart O).shell (if j = 0 then 0 else 1) =
      s / (if j = 0 then (2 : ℝ) else 4) := by
    by_cases hj : j = 0
    · simp only [hj, ite_true, infraredScale, pow_zero, div_one]
      rfl
    · simp only [hj, ite_false, infraredScale, pow_one]
      change s / 2 / 2 = s / 4
      ring
  have houter : infraredScale O.shell 0 = s := by simp [infraredScale, s]
  have hsMul : s⁻¹ • (s • q) = q := by
    rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have htMul : (s / (if j = 0 then (2 : ℝ) else 4))⁻¹ • (s • q) =
      (if j = 0 then (2 : ℝ) else 4) • q := by
    rw [smul_smul, div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc,
      inv_mul_cancel₀ hs.ne', mul_one]
  unfold nativeDifferenceProfile adaptedInfraredCutoff nativeAdaptedInfraredCutoff
  rw [houter, ht, hsMul, htMul, hχ]
  change _ = χ (O.A q) - TiltedIsing.Impl.Reference.GMT17NativeShell.unitProfile
    (O.A ((if j = 0 then (2 : ℝ) else 4) • q))
  rw [map_smul]

/-- Bounds in rescaled momentum units, with constants before the chart
and the torus. The compensated denominator keeps its gap on the larger
annulus needed for the first native shell. -/
theorem physicalTorusUVLocalCorrection_uniformJets_of_scaledHigherDerivatives
    {ι : Type*} (O : ι → AdaptedInfraredCutoffData) (P : ι → PhysicalDispersionSetup)
    (χ : ℝ × ℝ → ℝ) (hχ : IsGevreyTwo χ)
    (hprofile : ∀ i, (O i).shell.chi = χ)
    (hχsup : ∀ q, 2 ≤ momentumNorm q → χ q = 0)
    {I M E Q : ℝ} (hI : 0 < I) (hM : 0 < M) (hE : 0 < E) (hQ : 0 < Q)
    (hinv : ∀ i, ‖(O i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hmap : ∀ i, ‖(O i).A.toContinuousLinearMap‖ ≤ M)
    (hP : ∀ i, (P i).s0 = (O i).shell.dStar)
    (hy : ∀ i, physicalChartParameterNorm (P i).y ≤ (O i).shell.dStar.val)
    (hsmall : ∀ i, (O i).shell.dStar.val ≤ 1 ∧
      (4*E) * (2*I)^2 * (O i).shell.dStar.val ≤ 1/8 ∧
      (1+4*I) * (O i).shell.dStar.val ≤ 1/16)
    (hD : ∀ i n q, ‖iteratedFDeriv ℝ (n+2) (O i).shell.D q‖ ≤
      E * (Q / (O i).shell.dStar.val)^n * (Nat.factorial (n+2) : ℝ)^2)
    (j : Fin 2) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ i w,
      ShellRescaledGevreyJets (physicalTorusUVLocalCorrection (P i) (O i) j w)
        (infraredScale (O i).shell 0) A B := by
  let R := 2*I
  have hR : 0 < R := by dsimp [R]; positivity
  let ψ := nativeDifferenceProfile χ j
  have hψ : IsGevreyTwo ψ := by
    unfold ψ nativeDifferenceProfile
    have hnative := isGevreyTwo_comp_continuousLinearMap
      TiltedIsing.Impl.Reference.GMT17NativeShell.unitProfile
      TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey
      ((if j = 0 then (2 : ℝ) else 4) • ContinuousLinearMap.id ℝ (ℝ × ℝ))
    exact isGevreyTwo_sub hχ hnative
  have hψsup (q : ℝ × ℝ) (hq : 2 < momentumNorm q) : ψ q = 0 := by
    have ha : 2 ≤ momentumNorm ((if j = 0 then (2 : ℝ) else 4) • q) := by
      by_cases hj : j = 0
      · rw [ite_eq_left hj, show momentumNorm ((2 : ℝ) • q) = 2 * momentumNorm q from
          momentumNorm_scale q 2 (by norm_num)]
        linarith
      · rw [ite_eq_right hj, show momentumNorm ((4 : ℝ) • q) = 4 * momentumNorm q from
          momentumNorm_scale q 4 (by norm_num)]
        linarith
    have hn : TiltedIsing.Impl.Reference.GMT17NativeShell.unitProfile
        ((if j = 0 then (2 : ℝ) else 4) • q) = 0 := by
      open TiltedIsing.Impl.Reference.GMT17NativeShell in
      unfold unitProfile
      apply theta_zero width_pos width_le_half_pi
      unfold width
      nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ Real.pi / 3 by positivity)]
    simp only [ψ, nativeDifferenceProfile, hχsup q hq.le, hn, sub_self]
  let b i (q : ℝ × ℝ) := (ψ ((O i).A q) : ℂ)
  obtain ⟨C,B,hC,hB,hbSmooth,hbJet⟩ :=
    uniformGevreyTwo_comp_linearMap (fun q => (ψ q : ℂ)) (isGevreyTwo_ofReal hψ)
      (fun i => (O i).A.toContinuousLinearMap) M hM.le hmap
  obtain ⟨U,V,hU,hV,hrem⟩ := coefficientRgRescaledRemainder_uniform_of_scaledHigherDerivatives
    (fun i => (O i).shell) hE hQ hR.le hD
  let S i : ℝ := (O i).shell.dStar.val
  let v (i : ι) (w : Fin 2) : PhysicalChartParameter :=
    let y := (P i).y
    let t := ((S i : ℝ) : ℂ)⁻¹
    if w = 0 then (t*y.1,t*y.2.1,t*y.2.2)
    else (t*star y.1,-(t*star y.2.1),-(t*star y.2.2))
  have hv (i : ι) (w : Fin 2) : physicalChartParameterNorm (v i w) ≤ 1 := by
    have hs : 0 < S i := (O i).shell.dStar.property
    have hn : ((S i)⁻¹)*physicalChartParameterNorm (P i).y ≤ 1 := by
      exact (inv_mul_le_iff₀ hs).2 (by simpa only [mul_one, S] using hy i)
    have hnorm :
        physicalChartParameterNorm (v i w) = (S i)⁻¹ * physicalChartParameterNorm (P i).y := by
      unfold v physicalChartParameterNorm
      split <;>
        simp only [norm_mul, norm_neg, norm_star, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le] <;>
        rw [show (((S i)⁻¹ * ‖(P i).y.1‖)^2 + ((S i)⁻¹ * ‖(P i).y.2.1‖)^2 +
            ((S i)⁻¹ * ‖(P i).y.2.2‖)^2) = ((S i)⁻¹)^2 *
            (‖(P i).y.1‖^2 + ‖(P i).y.2.1‖^2 + ‖(P i).y.2.2‖^2) from by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hs.le)]
    exact hnorm.trans_le hn
  let J i w (q : ℝ × ℝ) :=
    b i q * ((v i w).1 + (v i w).2.1 * (q.1 : ℂ) + (v i w).2.2 * (q.2 : ℂ))
  obtain ⟨CJ,BJ,hCJ,hBJ,hJS,hJJ⟩ := coefficientRgCompensatingJet_scaledGevrey
    (ι := ι × Fin 2) ψ hψ hψsup (fun i => (O i.1).A) hM hI
    (fun i => hmap i.1) (fun i => hinv i.1) (fun i => v i.1 i.2) (fun i => hv i.1 i.2)
  let L := (R+1) * (2*M) + 1
  let A := (L+U)+CJ
  let T := max (max 1 V) BJ
  let T' := max (max B T) (4 * max B T * (1+16*A))
  have hL : 0 < L := by dsimp [L]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hT : 0 < T := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hT' : 0 < T' := hT.trans_le ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨C*16, 2*T', by positivity, by positivity, ?_⟩
  intro i w
  let D := O i
  let s := S i
  have hs : 0 < s := D.shell.dStar.property
  let a (q : ℝ × ℝ) := if w = 0 then physicalDispersionJetPlus (P i) q else physicalDispersionJetMinus (P i) q
  let c (q : ℝ × ℝ) := ((adaptedInfraredCutoff D 0 q -
    nativeAdaptedInfraredCutoff (movingNativeChart D) (if j = 0 then 0 else 1) q : ℝ) : ℂ)
  let u (q : ℝ × ℝ) := localDispersion D.shell w q + c q * a q
  let den (q : ℝ × ℝ) := u (s • q) / (s : ℂ)
  have hcs q : c (s • q) = b i q :=
    congrArg Complex.ofReal (nativeDifferenceProfile_eq D χ (hprofile i) j q).symm
  have hJet q : a (s • q) = (s : ℂ)^2 *
      ((v i w).1 + (v i w).2.1 * (q.1 : ℂ) + (v i w).2.2 * (q.2 : ℂ)) := by
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hscale : (P i).s0.val = s := congrArg Subtype.val (hP i)
    by_cases hw : w = 0
    · simp only [a, v, hw, ite_true, physicalDispersionJetPlus, hscale, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul]
      change _ = (s : ℂ)^2 * ((s : ℂ)⁻¹ * _ + (s : ℂ)⁻¹ * _ * _ + (s : ℂ)⁻¹ * _ * _)
      field_simp [hs0]
    · simp only [a, v, hw, ite_false, physicalDispersionJetMinus, physicalDispersionJetPlus, hscale,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
        star_add, star_mul, Complex.star_def, Complex.conj_ofReal, map_neg]
      change _ = (s : ℂ)^2 * ((s : ℂ)⁻¹ * _ + -((s : ℂ)⁻¹ * _) * _ + -((s : ℂ)⁻¹ * _) * _)
      field_simp [hs0]
  let l := D.shell.differential w
  let e := normalizedRescaledDispersionRemainder D.shell 0 w
  have hden : den = fun q => (l q + (s : ℂ) * e q) + (s : ℂ) * J i w q := by
    funext q
    change (localDispersion D.shell w (s • q) + c (s • q) * a (s • q)) / (s : ℂ) = _
    rw [hcs, hJet, add_div]
    have hd := adaptedNormalizedRescaledDispersion_eq_linear_add D 0 w q
    simp only [adaptedNormalizedRescaledDispersion, infraredScale, pow_zero, div_one] at hd
    change localDispersion D.shell w (s • q) / (s : ℂ) = _ at hd
    rw [hd]
    unfold J
    field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
    rfl
  have hn : ‖l‖ ≤ 2*M := by
    apply l.opNorm_le_bound (by positivity)
    intro q
    change ‖linearDispersion D.shell w q‖ ≤ _
    rw [adaptedLinearDispersion_norm]
    exact (momentumNorm_le_sqrt_two_mul_productNorm _).trans (by
      have hq := (D.A.toContinuousLinearMap.le_opNorm q).trans
        (mul_le_mul_of_nonneg_right (hmap i) (norm_nonneg q))
      have h₂ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
      change ‖D.A q‖ ≤ M * ‖q‖ at hq
      rw [mul_assoc]
      exact mul_le_mul h₂ hq (norm_nonneg _) (by norm_num))
  have hl : AdaptedRemainderBallJets l L 1 R :=
    adaptedRemainderBallJets_mono (adaptedRemainderLinearCoordinate_ballJets l hR.le)
      (by dsimp [L]; gcongr) zero_le_one le_rfl
  have he₀ := normalizedRescaledDispersionRemainder_contDiff D.shell 0 w
  have he : AdaptedRemainderBallJets e U V R := by
    intro q hq a b
    exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ he₀.contDiffOn q
      (Set.mem_univ q) a b).trans (hrem i 0 w q hq (a+b))
  have hJ₀ : ContDiff ℝ ∞ (J i w) := hJS (i,w)
  have hJ : AdaptedRemainderBallJets (J i w) CJ BJ R := by
    intro q hq a b
    exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hJ₀.contDiffOn q
      (Set.mem_univ q) a b).trans (hJJ (i,w) (a+b) q)
  have hd₀ : ContDiff ℝ ∞ (fun q => l q + (s : ℂ) * e q) :=
    l.contDiff.add (contDiff_const.mul he₀)
  have hd₁ := jets_add_scaled l.contDiff he₀ zero_le_one hV.le s hs.le (hsmall i).1 hl he
  have hd : AdaptedRemainderBallJets den A T R := by
    rw [hden]
    exact jets_add_scaled hd₀ hJ₀ (show 0 ≤ max 1 V from zero_le_one.trans (le_max_left _ _)) hBJ.le s hs.le (hsmall i).1 hd₁ hJ
  have hdSmooth : ContDiff ℝ ∞ den := by
    rw [hden]
    exact hd₀.add (contDiff_const.mul hJ₀)
  let W := {q : ℝ × ℝ | 1/4 ≤ momentumNorm (D.A q) ∧ momentumNorm (D.A q) ≤ 2}
  have hclosed : IsClosed W := by
    have hc : Continuous (fun q : ℝ × ℝ => momentumNorm (D.A q)) := by fun_prop [momentumNorm]
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have hqW q : q ∈ W ↔ s/4 ≤ momentumNorm (D.A (s • q)) ∧
      momentumNorm (D.A (s • q)) ≤ 2*s := by
    rw [map_smul]
    have hm : momentumNorm (s • D.A q) = s * momentumNorm (D.A q) := momentumNorm_scale _ _ hs
    rw [hm]
    change (1/4 ≤ _ ∧ _ ≤ 2) ↔ _
    constructor <;> intro h <;> exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
  have hbzero q (hq : q ∉ W) : b i q = 0 := by
    rw [← hcs]
    have hh : adaptedInfraredCutoff D 0 (s • q) =
        nativeAdaptedInfraredCutoff (movingNativeChart D) (if j = 0 then 0 else 1) (s • q) := by
      by_contra hn
      exact hq ((hqW q).2 (cutoffDifference_window D j hn))
    simp [c, hh]
  have hqden q (hq : q ∈ W) : (1/16 : ℝ) ≤ ‖den q‖ := by
    have h2 (q : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 D.shell.D q‖ ≤ 4*E := by
      have h := hD i 0 q
      norm_num at h ⊢
      linarith
    obtain ⟨_, _, _, hlow⟩ := physicalTorusUVLocalCorrection_control_of_chartBounds (P i) D
      (hP i) (hy i) I (4*E) hI (by positivity) (hinv i) h2 (hsmall i).2.1 (hsmall i).2.2 j w
    have hh : s/16 ≤ ‖u (s • q)‖ := hlow _ ((hqW q).1 hq)
    change (1/16 : ℝ) ≤ ‖u (s • q) / (s : ℂ)‖
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le]
    apply (le_div_iff₀ hs).2
    linarith
  have hf : shellRescaledMultiplier (physicalTorusUVLocalCorrection (P i) D j w)
      (infraredScale D.shell 0) = fun q => b i q / den q := by
    funext q
    have hscale : infraredScale D.shell 0 = s := by simp [infraredScale, s, S, D]
    rw [shellRescaledMultiplier, hscale]
    change (s : ℂ) * (c (s • q) / u (s • q)) = _
    rw [hcs]
    unfold den
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [ShellRescaledGevreyJets, hf]
  intro q a b'
  by_cases hq : q ∈ W
  · have hqR : ‖q‖ ≤ R := calc
      ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ := by
        simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
          D.A.symm.toContinuousLinearMap.le_opNorm (D.A q)
      _ ≤ _ := (mul_le_mul (hinv i) ((momentumProductNorm_le _).trans hq.2)
        (norm_nonneg _) hI.le).trans_eq (mul_comm _ _)
    let U := {q | den q ≠ 0}
    have hU : IsOpen U := isOpen_ne_fun hdSmooth.continuous continuous_const
    have hqU : q ∈ U := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/16).trans_le (hqden q hq))
    have hinvJ a b' :
        ‖shellMultiPartial (fun q => (den q)⁻¹) (a,b') q‖ ≤
          16 * T'^(a+b') * (Nat.factorial (a+b') : ℝ)^2 := by
      have h := shellMultiPartial_inverse_gevreyTwo hU hdSmooth.contDiffOn (fun _ hx => hx)
        q hqU (1/16) A (max B T) (by norm_num) hA (hT.trans_le (le_max_right _ _))
        (hqden q hq) (adaptedRemainderBallJets_mono hd le_rfl hT.le (le_max_right _ _) q hqR) a b'
      norm_num only [one_div, inv_inv] at h
      exact h.trans (by gcongr; exact le_max_right _ _)
    simp only [div_eq_mul_inv]
    apply shellMultiPartial_mul_gevreyTwo_bound hU (hbSmooth i).contDiffOn
      (hdSmooth.contDiffOn.inv (fun _ hx => hx)) q hqU C 16 T'
      hC.le (by norm_num) hT'.le _ hinvJ
    intro c d
    have hh := (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ (hbSmooth i).contDiffOn
      q (Set.mem_univ q) c d).trans (hbJet i (c+d) q)
    exact hh.trans (by gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
  · have hz : (fun q => b i q / den q) =ᶠ[𝓝 q] (fun _ => (0 : ℂ)) := by
      filter_upwards [hclosed.isOpen_compl.mem_nhds hq] with x hx
      rw [hbzero x hx, zero_div]
    rw [zero_jet_of_eventually_zero hz, norm_zero]
    positivity

end TiltedIsing.Impl.RG.Packet3

