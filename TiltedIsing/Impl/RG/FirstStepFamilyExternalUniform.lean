-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyExternal
public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformWitness
import Mathlib.Tactic

/-!
# Weight-uniform exterior constants of the first integration

Step 1 of the proof of Proposition 5.12 [`st:first-external`] and the proof of Lemma 5.27 [`lem:moving-first-integration`] (the class constants of the moving first
step), with the uniformity of §5.5.2 [`sec:finite-volume-sources`] ("For the selected matched dispersion the constants below are uniform in `θ` and in the allowed torus shapes, with common bounds on the compact liquid weight set"). The class constants
`C.externalMass`, `C.externalExponent` of the moving full class were the `Classical.choose`-valued
`firstStepFamilyExternalControl w`, one per weight, so no bound uniform in the weight could be
derived for the fat-node margin.

This file proves that the exterior constants can be chosen ONCE for all liquid weights. The only
weight-dependent input of the chain `st:first-external` is the Gevrey bound of the Kasteleyn symbol
`μ_w`, and that bound is weight-independent (`kasteleynSymbol_gevrey_uniform`: `A = 3`,
`ρ = max(‖L₁‖, ‖L₂‖, 1)`, from `max(a, b, c) = 1`). Each step below is the existing proof with the
constants made explicit in the Gevrey constants, and the weight moved after them:

* `firstIntegrationNormalizedSymbol_derivatives_of_jets` — the constants of
  `firstIntegrationNormalizedSymbol_uniform_derivatives` are `(A + 2AR, R)`;
* `firstIntegrationBlackExternalProfile_jets_uniform`, `firstIntegrationExternalChart_bounds_uniform`,
  `firstIntegrationExternalKernel_bounds_uniform`, `firstStepFamilyPeriodicExternal_norms_uniform` —
  the weight joins the index type of the uniform profile family
  (`firstIntegrationExternalProfile_bounds` is already stated for an arbitrary index type);
* `firstStepFamilyExternalControl_uniform` — one exterior mass `M` and exponent `b` and, for every
  liquid weight, a `FirstStepFamilyExternalControl` with exactly these constants.
-/

public section
open Classical MeasureTheory Filter
open scoped ContDiff Topology
namespace TiltedIsing.Impl.RG

/-- **Explicit constants for the normalized symbol** (Step 1 of the proof of Proposition 5.12 [`st:first-external`]): the proof of
`firstIntegrationNormalizedSymbol_uniform_derivatives`, with the Gevrey constants `A, R` of `f`
given, yields the constants `(A + 2AR, R)`. -/
theorem firstIntegrationNormalizedSymbol_derivatives_of_jets
    {f : ℝ × ℝ → ℂ} (hsm : ContDiff ℝ ∞ f) {A R : ℝ} (hA : 0 < A) (hR : 0 < R)
    (hbound : ∀ n q, ‖iteratedFDeriv ℝ n f q‖ ≤ A * R ^ n * (Nat.factorial n : ℝ) ^ 2) :
    ∀ p, f p = 0 → ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ q : ℝ × ℝ, ‖q‖ ≤ 2 → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n (firstIntegrationNormalizedSymbol f p d) q‖ ≤
        (A+2*A*R)*R^n*(Nat.factorial n : ℝ)^2 := by
  intro p hp d hd hd₁ q hq n
  let H : ℝ × ℝ → ℂ := fun y => f (p+d • y)
  have hH : ContDiff ℝ ∞ H := hsm.comp (contDiff_const.add (contDiff_id.const_smul d))
  change ‖iteratedFDeriv ℝ n (fun y => (d : ℂ)⁻¹ • H y) q‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hH.contDiffAt.of_le (by simp)),norm_smul,
    norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  cases n with
  | zero =>
    simp only [norm_iteratedFDeriv_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,
      one_pow,mul_one]
    have hder : ∀ y : ℝ × ℝ, ‖fderiv ℝ f y‖ ≤ A*R := by
      intro y
      simpa [norm_iteratedFDeriv_one] using hbound 1 y
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := Set.univ) (fun y _ => hsm.differentiable (by simp) y)
      (fun y _ => hder y) convex_univ (Set.mem_univ p) (Set.mem_univ (p+d • q))
    rw [hp,sub_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hd] at hlip
    have hHb : ‖H q‖ ≤ A*R*d*2 := by
      dsimp [H]
      nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ A*R*d by positivity)]
    have hh := mul_le_mul_of_nonneg_left hHb (inv_nonneg.mpr hd.le)
    have he : d⁻¹*(A*R*d*2) = 2*A*R := by field_simp
    rw [he] at hh
    linarith
  | succ n =>
    have hraw := (infrared_iteratedFDeriv_translate_scale_bound hsm p d hd (n+1) q).trans
      (mul_le_mul_of_nonneg_right (hbound (n+1) (p+d • q)) (by positivity))
    have hdn : d^n ≤ 1 := pow_le_one₀ hd.le hd₁
    calc
      _ ≤ d⁻¹*((A*R^(n+1)*(Nat.factorial (n+1) : ℝ)^2)*d^(n+1)) :=
        mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hd.le)
      _ = A*R^(n+1)*(Nat.factorial (n+1) : ℝ)^2*d^n := by
        rw [pow_succ]; field_simp; ring
      _ ≤ A*R^(n+1)*(Nat.factorial (n+1) : ℝ)^2 :=
        mul_le_of_le_one_right (by positivity) hdn
      _ ≤ (A+2*A*R)*R^(n+1)*(Nat.factorial (n+1) : ℝ)^2 := by
        gcongr
        nlinarith [mul_pos hA hR]

/-- **Weight-uniform jets of the black external profiles** (Step 1 of the proof of Proposition 5.12 [`st:first-external`]): the constants of
`firstIntegrationBlackExternalProfile_uniform_jets` can be taken independent of the liquid weight. -/
theorem firstIntegrationBlackExternalProfile_jets_uniform
    {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (w : LiquidHoneycombWeights) p, kasteleynSymbol w p = 0 →
      ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ q a b,
      ‖shellMultiPartial (firstIntegrationBlackExternalProfile w ζ p d) (a,b) q‖ ≤
        A*B^(a+b)*(Nat.factorial (a+b) : ℝ)^2 := by
  obtain ⟨hsm,A,B,hA,hB,hjet⟩ := hζ
  obtain ⟨A₀,ρ,hA₀,hρ,hK⟩ := kasteleynSymbol_gevrey_uniform
  let C := A₀+2*A₀*ρ
  let R := ρ
  have hC : 0 < C := by dsimp [C]; positivity
  have hμ (w : LiquidHoneycombWeights) := firstIntegrationNormalizedSymbol_derivatives_of_jets
    (kasteleynSymbol_isGevreyTwo w).1 hA₀ hρ (hK w)
  let S := max B R
  have hS : 0 < S := hB.trans_le (le_max_left _ _)
  refine ⟨C*A,2*S,mul_pos hC hA,by positivity,?_⟩
  intro w p hp d hd hd₁ q a b
  by_cases hq : q ∈ Metric.closedBall (0 : ℝ × ℝ) 2
  · have hn := firstIntegrationNormalizedSymbol_contDiff (kasteleynSymbol_isGevreyTwo w).1 p d
    apply shellMultiPartial_mul_gevreyTwo_bound isOpen_univ hn.contDiffOn hsm.contDiffOn
      q (Set.mem_univ q) C A S hC.le hA.le hS.le
    · intro i j
      exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hn.contDiffOn q
        (Set.mem_univ q) i j).trans ((hμ w p hp d hd hd₁ q (by simpa using hq) (i+j)).trans
          (by gcongr; exact le_max_right B R))
    · intro i j
      exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hsm.contDiffOn q
        (Set.mem_univ q) i j).trans ((hjet (i+j) q).trans (by gcongr; exact le_max_left B R))
  · have hz : firstIntegrationBlackExternalProfile w ζ p d =ᶠ[𝓝 q] (fun _ => (0 : ℂ)) := by
      filter_upwards [(Metric.isClosed_closedBall : IsClosed (Metric.closedBall (0 : ℝ × ℝ) 2)).isOpen_compl.mem_nhds hq] with y hy
      have hζy : ζ y = 0 := by
        by_contra hn
        exact hy (hs hn)
      simp [firstIntegrationBlackExternalProfile,hζy]
    have hzero : shellMultiPartial (firstIntegrationBlackExternalProfile w ζ p d) (a,b) q = 0 := by
      simp only [shellMultiPartial,← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1,0) a
        (infraredDirectionalJet_congr (0,1) b hz)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hzero,norm_zero]
    positivity

/-- **Weight-uniform chart bounds** (Step 1 of the proof of Proposition 5.12 [`st:first-external`]): `firstIntegrationExternalChart_bounds` with
constants independent of the liquid weight; the weight joins the index of the profile family. -/
theorem firstIntegrationExternalChart_bounds_uniform
    {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (w : LiquidHoneycombWeights) (d : ℝ), 0 < d → d ≤ 1 →
      ∀ p : ℝ × ℝ, kasteleynSymbol w p = 0 → ∀ (j : Fin 2) (a : ℝ),
      a ≤ c*Real.sqrt d/2 →
      let k := fun x : ℤ × ℤ => shellInverseFourierInterpolation
        (firstIntegrationExternalChartSymbol w ζ d p j) (x.1,x.2)
      (∀ x, ‖k x‖ ≤ C*d^((j : ℕ)+2)*
        Real.exp (-c*Real.sqrt (d*momentumNorm (x.1,x.2)))) ∧
      Summable (fun x => firstIntegrationSpatialWeight a x*‖k x‖) ∧
      firstIntegrationExternalWeightedL1 a k ≤ C*d^(j : ℕ) := by
  let I := Σ w : LiquidHoneycombWeights,
    {d : ℝ // 0 < d ∧ d ≤ 1} × {p : ℝ × ℝ // kasteleynSymbol w p = 0} × Fin 2
  let f : I → ℝ × ℝ → ℂ := fun i =>
    if i.2.2.2 = 0 then ζ else firstIntegrationBlackExternalProfile i.1 ζ i.2.2.1.1 i.2.1.1
  obtain ⟨hsm,A,B,hA,hB,hjet⟩ := hζ
  obtain ⟨E,R,hE,hR,hblack⟩ := firstIntegrationBlackExternalProfile_jets_uniform
    ⟨hsm,A,B,hA,hB,hjet⟩ hs
  have hfs (i : I) : ContDiff ℝ ∞ (f i) := by
    dsimp [f]
    split
    · exact hsm
    · exact firstIntegrationBlackExternalProfile_contDiff _ hsm _ _
  have hss (i : I) : Function.support (f i) ⊆ Metric.closedBall (0 : ℝ × ℝ) 2 := by
    dsimp [f]
    split
    · exact hs
    · exact firstIntegrationBlackExternalProfile_support _ hs _ _
  have hjs (i : I) (q : ℝ × ℝ) (a b : ℕ) :
      ‖shellMultiPartial (f i) (a,b) q‖ ≤
        max A E*(max B R)^(a+b)*(Nat.factorial (a+b) : ℝ)^2 := by
    dsimp only [f]
    split
    · exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hsm.contDiffOn q
        (Set.mem_univ q) a b).trans ((hjet (a+b) q).trans (by gcongr <;> exact le_max_left _ _))
    · exact (hblack i.1 i.2.2.1.1 i.2.2.1.2 i.2.1.1 i.2.1.2.1 i.2.1.2.2 q a b).trans
        (by gcongr <;> exact le_max_right _ _)
  obtain ⟨C,c,hC,hc,hbound⟩ := firstIntegrationExternalProfile_bounds f hfs hss
    (lt_of_lt_of_le hA (le_max_left _ _)) (lt_of_lt_of_le hB (le_max_left _ _)) hjs
  refine ⟨C,c,hC,hc,?_⟩
  intro w d hd hd₁ p hp j a ha
  let i : I := ⟨w,⟨d,hd,hd₁⟩,⟨p,hp⟩,j⟩
  have he : firstIntegrationExternalChartSymbol w ζ d p j =
      firstIntegrationRescaledSymbol (f i) d (j : ℕ) p := by
    fin_cases j
    · funext k
      change (kasteleynSymbol w k)^0 * firstIntegrationRescaledSymbol ζ d 0 p k = _
      simp [f,i]
    · funext k
      change (kasteleynSymbol w k)^1 * firstIntegrationRescaledSymbol ζ d 0 p k = _
      simpa [f,i] using congrFun (firstIntegrationBlackExternalProfile_rescaled w ζ p d hd).symm k
  rw [he]
  exact hbound i d hd hd₁ (j : ℕ) p a ha

/-- **Weight-uniform external kernel bounds** (Step 1 of the proof of Proposition 5.12 [`st:first-external`]): `firstIntegrationExternalKernel_bounds`
with constants independent of the liquid weight. -/
theorem firstIntegrationExternalKernel_bounds_uniform
    {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (w : LiquidHoneycombWeights) (d : ℝ), 0 < d → d ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ c*Real.sqrt d/2 →
      (∀ x, ‖firstIntegrationExternalKernel w ζ d j x‖ ≤ C*d^((j : ℕ)+2)*
        Real.exp (-c*Real.sqrt (d*momentumNorm (x.1,x.2)))) ∧
      Summable (fun x => firstIntegrationSpatialWeight a x*‖firstIntegrationExternalKernel w ζ d j x‖) ∧
      firstIntegrationExternalWeightedL1 a (firstIntegrationExternalKernel w ζ d j) ≤ C*d^(j : ℕ) := by
  obtain ⟨C,c,hC,hc,hb⟩ := firstIntegrationExternalChart_bounds_uniform hζ hs
  have hcompact : HasCompactSupport ζ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs
  refine ⟨2*C,c,by positivity,hc,?_⟩
  intro w d hd hd₁ j a ha
  obtain ⟨hp,hps,hpt⟩ := hb w d hd hd₁ (liquidRootPlus w)
    (kasteleynSymbol_liquidRootPlus_zero w) j a ha
  obtain ⟨hm,hms,hmt⟩ := hb w d hd hd₁ (liquidRootMinus w)
    (kasteleynSymbol_liquidRootMinus_zero w) j a ha
  let kp : ℤ × ℤ → ℂ := fun x => shellInverseFourierInterpolation
    (firstIntegrationExternalChartSymbol w ζ d (liquidRootPlus w) j) (x.1,x.2)
  let km : ℤ × ℤ → ℂ := fun x => shellInverseFourierInterpolation
    (firstIntegrationExternalChartSymbol w ζ d (liquidRootMinus w) j) (x.1,x.2)
  have he (x : ℤ × ℤ) : firstIntegrationExternalKernel w ζ d j x = kp x+km x :=
    firstIntegrationExternalKernel_eq_add w hζ.1 hcompact d hd j x
  have hdom (x : ℤ × ℤ) :
      firstIntegrationSpatialWeight a x*‖firstIntegrationExternalKernel w ζ d j x‖ ≤
        firstIntegrationSpatialWeight a x*‖kp x‖+firstIntegrationSpatialWeight a x*‖km x‖ := by
    rw [he,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
  have hsum := (hps.add hms).of_nonneg_of_le
    (fun x => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hdom
  refine ⟨?_,hsum,?_⟩
  · intro x
    calc
      _ ≤ ‖kp x‖+‖km x‖ := by rw [he]; exact norm_add_le _ _
      _ ≤ _ := by
        have h₁ := hp x; have h₂ := hm x
        change ‖kp x‖ ≤ _ at h₁; change ‖km x‖ ≤ _ at h₂; linarith
  · calc
      _ ≤ ∑' x, (firstIntegrationSpatialWeight a x*‖kp x‖+firstIntegrationSpatialWeight a x*‖km x‖) :=
        hsum.tsum_le_tsum hdom (hps.add hms)
      _ = firstIntegrationExternalWeightedL1 a kp+firstIntegrationExternalWeightedL1 a km :=
        hps.tsum_add hms
      _ ≤ _ := by
        change firstIntegrationExternalWeightedL1 a kp ≤ _ at hpt
        change firstIntegrationExternalWeightedL1 a km ≤ _ at hmt
        linarith

/-- At a fixed radius the exterior Fourier estimates use the same
positive spatial exponent over all weights (Step 1 of the proof of Proposition 5.12 [`st:first-external`]; §5.5.2 [`sec:finite-volume-sources`]). The exponent is explicit so that the moving classes
can choose this common value for their external rows. -/
theorem firstStepFamilyPeriodicExternal_norms_uniform_at_exponent
    {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ (w : LiquidHoneycombWeights) (d : ℝ), 0 < d → d ≤ 1/2 →
      d < firstIntegrationBoundaryScale w/2 →
      let a := b * Real.sqrt d / 4
      0 < a ∧ a ≤ b ∧ ∀ j : Fin 2,
        (∀ x, firstIntegrationExternalKernel w ζ (2*d) j x =
          normalizedFourierInverse (fun k => (kasteleynSymbol w k)^(j:ℕ)*
            firstStepFamilyPeriodicExternal w ζ (2*d) k) x) ∧
        Summable (fun x => firstIntegrationSpatialWeight a x *
          ‖firstIntegrationExternalKernel w ζ (2*d) j x‖) ∧
        firstIntegrationExternalWeightedL1 a
          (firstIntegrationExternalKernel w ζ (2*d) j) ≤ C*d^(j:ℕ) := by
  obtain ⟨C,c,hC,hc,hb⟩ := firstIntegrationExternalKernel_bounds_uniform hζ hs
  refine ⟨8*C,c,by positivity,hc,?_⟩
  intro w d hd hdhalf hboundary
  let a := c*Real.sqrt d/4
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ c := by
    have hh : Real.sqrt d ≤ 1 := (Real.sqrt_le_one).2 (by linarith)
    dsimp [a]
    nlinarith [mul_le_mul_of_nonneg_left hh hc.le]
  refine ⟨ha,hab,?_⟩
  intro j
  have h2d : 0 < 2*d := by positivity
  have h2d₁ : 2*d ≤ 1 := by linarith
  have hweight : a ≤ c*Real.sqrt (2*d)/2 := by
    have hh := Real.sqrt_le_sqrt (show d ≤ 2*d by linarith)
    have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
    dsimp [a]
    nlinarith [mul_le_mul_of_nonneg_left hh hc.le, mul_nonneg hc.le hsq]
  obtain ⟨-,hsum,ht⟩ := hb w (2*d) h2d h2d₁ j a hweight
  have hscale₀ : (2*d)^(j : ℕ) ≤ 8*d^(j : ℕ) := by
    fin_cases j <;> norm_num
    linarith
  refine ⟨firstStepFamily_periodicExternal_fourier w hs h2d (by linarith) j, hsum, ?_⟩
  calc
    _ ≤ C*(2*d)^(j:ℕ) := ht
    _ ≤ C*(8*d^(j:ℕ)) := mul_le_mul_of_nonneg_left hscale₀ hC.le
    _ = 8*C*d^(j:ℕ) := by ring

/-- **Weight-uniform periodic exterior norms** (the proof of Lemma 5.27 [`lem:moving-first-integration`]): the conclusion of
`firstStepFamilyPeriodicExternal_norms`, with `C, b` chosen before the liquid weight. -/
theorem firstStepFamilyPeriodicExternal_norms_uniform
    {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ (w : LiquidHoneycombWeights) (d : ℝ), 0 < d → d ≤ 1/2 →
      d < firstIntegrationBoundaryScale w/2 →
      ∃ a : ℝ, 0 < a ∧ a ≤ b ∧ ∀ j : Fin 2,
        (∀ x, firstIntegrationExternalKernel w ζ (2*d) j x =
          normalizedFourierInverse (fun k => (kasteleynSymbol w k)^(j:ℕ)*
            firstStepFamilyPeriodicExternal w ζ (2*d) k) x) ∧
        Summable (fun x => firstIntegrationSpatialWeight a x *
          ‖firstIntegrationExternalKernel w ζ (2*d) j x‖) ∧
        firstIntegrationExternalWeightedL1 a
          (firstIntegrationExternalKernel w ζ (2*d) j) ≤ C*d^(j:ℕ) := by
  obtain ⟨C, b, hC, hb, hbounds⟩ :=
    firstStepFamilyPeriodicExternal_norms_uniform_at_exponent hζ hs
  refine ⟨C, b, hC, hb, fun w d hd hdhalf hboundary => ?_⟩
  exact ⟨b * Real.sqrt d / 4, hbounds w d hd hdhalf hboundary⟩

/-- **One exterior control for all liquid weights** (the proof of Lemma 5.27 [`lem:moving-first-integration`] with §5.5.2 [`sec:finite-volume-sources`]). There
are `M, b > 0` such that every liquid weight `w` has a `FirstStepFamilyExternalControl w ζ` with
mass exactly `M` and exponent exactly `b`. Contrast `firstStepFamilyExternalControl w`, whose
constants are chosen per weight. -/
theorem firstStepFamilyExternalControl_uniform
    {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2) :
    ∃ M b : ℝ, 0 < M ∧ 0 < b ∧ ∀ w : LiquidHoneycombWeights,
      ∃ E : FirstStepFamilyExternalControl w ζ, E.mass = M ∧ E.exponent = b := by
  obtain ⟨C,b,hC,hb,h⟩ := firstStepFamilyPeriodicExternal_norms_uniform hζ hs
  exact ⟨C,b,hC,hb,fun w => ⟨⟨C,b,hC,hb,h w⟩,rfl,rfl⟩⟩

end TiltedIsing.Impl.RG

/-!
## `firstStepFamilyExternalControl_uniform`

```lean
theorem firstStepFamilyExternalControl_uniform {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2) :
    ∃ M b : ℝ, 0 < M ∧ 0 < b ∧ ∀ w : LiquidHoneycombWeights,
      ∃ E : FirstStepFamilyExternalControl w ζ, E.mass = M ∧ E.exponent = b
```

* Source: `st:first-external` (Step 1 of the proof of Proposition 5.12 [`st:first-external`]: weighted costs `C`, `Cd` of the ordinary and
  interior-black external kernels, constants independent of `d`), used by the class constants of
  the moving first step (the proof of Lemma 5.27 [`lem:moving-first-integration`]); uniformity in the weight is §5.5.2 [`sec:finite-volume-sources`].
* Quantifier order: the profile `ζ` is fixed first (it is the fixed `firstParametersProfile` in the
  moving class); then `M, b`; then every liquid weight. No compact set is needed: the Kasteleyn
  symbol's Gevrey bound is uniform over all liquid weights (`max(a,b,c) = 1`).
* Premises: `ζ` Gevrey-2 with support in the closed ball of radius 2 (properties of the fixed
  profile, discharged by `firstParametersProfile.gevrey`, `.support`). No source premise is added.
-/
