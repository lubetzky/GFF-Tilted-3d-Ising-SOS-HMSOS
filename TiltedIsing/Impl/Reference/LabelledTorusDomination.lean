-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLineJets
public import TiltedIsing.Impl.Reference.GMT17PureLocalGridDecay
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledResidual
public import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
public import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import all TiltedIsing.Impl.Reference.SelectedOrdinaryUniformLineJets
import all TiltedIsing.Impl.Reference.ContinuumShellMass
import TiltedIsing.Impl.Reference.NativeUVInputC3Statement
import TiltedIsing.Impl.Reference.GMT17PureLocalImageComparison
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorShellRows
import TiltedIsing.Impl.RG.InfraredCovarianceSpatialInterpolation
import Mathlib.Tactic

/-! # Pointwise domination of the absorbed torus line uniformly in the period

The absorbed torus line is the antiperiodic image series of the planar line
(`irModeSum_eq_image`). On the fundamental cell `|x₁|, |x₂| ≤ L/2` every image
point `x - Lk` is at least as far from the origin as `x` in the sup norm. Splitting
the stretched exponential decay of the planar line as `3/4 + 1/4`, the first part
is bounded at `x` and the second part pays the image sum, which is bounded by `17²`
once the rescaled period is at least one. -/

public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters

/-- On the fundamental interval each image coordinate is at least as large as
the coordinate itself. -/
theorem abs_le_abs_sub_period_mul {L y : ℝ} (hL : 0 ≤ L) (hy : |y| ≤ L / 2) (k : ℤ) :
    |y| ≤ |y - L * k| := by
  by_cases hk : k = 0
  · simp [hk]
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have h1 : L * |(k : ℝ)| ≤ |y - L * k| + |y| := by
      calc L * |(k : ℝ)| = |L * k| := by rw [abs_mul, abs_of_nonneg hL]
        _ = |-(y - L * k) + y| := by ring_nf
        _ ≤ |-(y - L * k)| + |y| := abs_add_le _ _
        _ = |y - L * k| + |y| := by rw [abs_neg]
    have h2 : L ≤ L * |(k : ℝ)| := le_mul_of_one_le_right hL hk1
    linarith

/-- On the fundamental cell every image point is at least as far from the
origin as the point itself (sup norm). -/
theorem norm_le_norm_sub_image {L : ℝ} (hL : 0 ≤ L) {x : ℝ × ℝ}
    (hx1 : |x.1| ≤ L / 2) (hx2 : |x.2| ≤ L / 2) (k : ℤ × ℤ) :
    ‖x‖ ≤ ‖x - (L * (k.1 : ℝ), L * (k.2 : ℝ))‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  exact max_le_max (abs_le_abs_sub_period_mul hL hx1 k.1) (abs_le_abs_sub_period_mul hL hx2 k.2)

/-- A stretched exponential is dominated by the product lattice weight. -/
theorem exp_neg_sqrt_le_latticeWeight {δ : ℝ} (hδ : 0 < δ) (y : ℝ × ℝ) :
    Real.exp (-δ * √‖y‖) ≤
      ((16 : ℕ).factorial * δ⁻¹ ^ 16 * Real.exp δ) * (latticeWeight y.1 * latticeWeight y.2) := by
  let H : ℝ × ℝ → ℂ := fun y => (Real.exp (-δ * √‖y‖) : ℂ)
  have hH (y : ℝ × ℝ) : ‖H y‖ = Real.exp (-δ * √‖y‖) := by
    simp only [H, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h := planar_moment_le_of_decay (G := H) (C := 1) zero_le_one hδ
    (fun y => by rw [hH, one_mul]) y
  rw [hH, one_mul] at h
  rw [latticeWeight, latticeWeight, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine le_trans ?_ h
  gcongr <;> norm_num

/-- **Pointwise domination of an antiperiodic image series.** If the planar
function decays like `M exp(-δ √(r‖y‖))`, then on the fundamental cell, once
`rL ≥ 1`, the image series is bounded by an `L`-independent multiple of
`exp(-(3δ/4) √(r‖x‖))`. -/
theorem norm_imageSeries_le_stretchedExp {F : ℝ × ℝ → ℂ} {M δ r L : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ) (hr : 0 < r)
    (hF : ∀ y, ‖F y‖ ≤ M * Real.exp (-δ * √(r * ‖y‖))) (hrL : 1 ≤ r * L)
    (x : ℝ × ℝ) (hx1 : |x.1| ≤ L / 2) (hx2 : |x.2| ≤ L / 2) :
    ‖∑' k : ℤ × ℤ, imageSign k * F (x - (L * (k.1 : ℝ), L * (k.2 : ℝ)))‖ ≤
      M * ((16 : ℕ).factorial * (δ / 4)⁻¹ ^ 16 * Real.exp (δ / 4) * 17 ^ 2) *
        Real.exp (-(3 * δ / 4) * √(r * ‖x‖)) := by
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hr.le
  have hrL0 : 0 < r * L := mul_pos hr hL
  set K₁ : ℝ := (16 : ℕ).factorial * (δ / 4)⁻¹ ^ 16 * Real.exp (δ / 4)
  have hK₁ : 0 ≤ K₁ := by positivity
  set E : ℝ := Real.exp (-(3 * δ / 4) * √(r * ‖x‖))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  set f : ℤ × ℤ → ℂ := fun k => imageSign k * F (x - (L * (k.1 : ℝ), L * (k.2 : ℝ)))
  set a : ℤ → ℝ := fun k => latticeWeight (r * x.1 - (r * L) * k)
  set b : ℤ → ℝ := fun k => latticeWeight (r * x.2 - (r * L) * k)
  have ha : Summable a := summable_imageRow_terms hrL0 (r * x.1)
  have hb : Summable b := summable_imageRow_terms hrL0 (r * x.2)
  have ha0 : ∀ k, 0 ≤ a k := fun _ => latticeWeight_nonneg _
  have hb0 : ∀ k, 0 ≤ b k := fun _ => latticeWeight_nonneg _
  have hab : Summable (fun k : ℤ × ℤ => a k.1 * b k.2) := ha.mul_of_nonneg hb ha0 hb0
  have hdom : ∀ k, ‖f k‖ ≤ M * E * K₁ * (a k.1 * b k.2) := by
    intro k
    set y := x - (L * (k.1 : ℝ), L * (k.2 : ℝ))
    have hxy : ‖x‖ ≤ ‖y‖ := norm_le_norm_sub_image hL.le hx1 hx2 k
    have hsplit : Real.exp (-δ * √(r * ‖y‖)) =
        Real.exp (-(3 * δ / 4) * √(r * ‖y‖)) * Real.exp (-(δ / 4) * √(r * ‖y‖)) := by
      rw [← Real.exp_add]; ring_nf
    have h1 : Real.exp (-(3 * δ / 4) * √(r * ‖y‖)) ≤ E := by
      apply Real.exp_le_exp.mpr
      have : √(r * ‖x‖) ≤ √(r * ‖y‖) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hxy hr.le)
      nlinarith
    have hry : ‖r • y‖ = r * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
    have h2 : Real.exp (-(δ / 4) * √(r * ‖y‖)) ≤ K₁ * (a k.1 * b k.2) := by
      have h := exp_neg_sqrt_le_latticeWeight (show 0 < δ / 4 by positivity) (r • y)
      rw [hry] at h
      refine h.trans_eq ?_
      simp only [a, b, y, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
        smul_eq_mul]
      congr 3 <;> ring
    calc ‖f k‖ = ‖F y‖ := by simp only [f, y, norm_mul, norm_imageSign, one_mul]
      _ ≤ M * Real.exp (-δ * √(r * ‖y‖)) := hF y
      _ ≤ M * (E * (K₁ * (a k.1 * b k.2))) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (Real.exp_pos _).le hE) hM
      _ = M * E * K₁ * (a k.1 * b k.2) := by ring
  have hC : 0 ≤ M * E * K₁ := by positivity
  have hfn : Summable (fun k => ‖f k‖) :=
    (hab.mul_left (M * E * K₁)).of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  have hrx1 : |r * x.1| ≤ r * L / 2 := by
    rw [abs_mul, abs_of_pos hr]; nlinarith
  have hrx2 : |r * x.2| ≤ r * L / 2 := by
    rw [abs_mul, abs_of_pos hr]; nlinarith
  have h16 : 16 / (r * L) ^ 2 ≤ 16 := div_le_self (by norm_num) (one_le_pow₀ hrL)
  have hR1 : imageRow (r * L) (r * x.1) ≤ 17 := by
    rw [imageRow_eq_add_imageTail hrL0]
    linarith [latticeWeight_le_one (r * x.1), imageTail_le hrL0 hrx1]
  have hR2 : imageRow (r * L) (r * x.2) ≤ 17 := by
    rw [imageRow_eq_add_imageTail hrL0]
    linarith [latticeWeight_le_one (r * x.2), imageTail_le hrL0 hrx2]
  calc ‖∑' k, f k‖ ≤ ∑' k, ‖f k‖ := norm_tsum_le_tsum_norm hfn
    _ ≤ ∑' k : ℤ × ℤ, M * E * K₁ * (a k.1 * b k.2) :=
        hfn.tsum_le_tsum hdom (hab.mul_left _)
    _ = M * E * K₁ * (imageRow (r * L) (r * x.1) * imageRow (r * L) (r * x.2)) := by
        rw [tsum_mul_left, ← ha.tsum_mul_tsum hb hab]
        rfl
    _ ≤ M * E * K₁ * (17 * 17) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hR1 hR2 (imageRow_nonneg _ _) (by norm_num)) hC
    _ = M * (K₁ * 17 ^ 2) * E := by ring

/-- The differentiated absorbed torus line is the antiperiodic image series of
the differentiated planar line. -/
theorem absorbedTorusShellCoordinate_eq_imageSeries (P : GMT20Parameters)
    {c : ℝ} (hc : 0 < c) (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1/2) (w : ℤˣ) (a b : ℕ)
    {L : ℝ} (hL : 0 < L) (x : ℝ × ℝ) :
    absorbedTorusShellCoordinate P c L j z w a b x =
      ∑' k : ℤ × ℤ, imageSign k *
        shellMultiPartial (shellInverseFourierInterpolation (P.shellMultiplier c j z w))
          (a,b) (x - (L * (k.1 : ℝ), L * (k.2 : ℝ))) := by
  let m (p : ℝ × ℝ) := infraredMomentumPower a b p * P.shellMultiplier c j z w p
  have hDiff := P.contDiff_shellMultiplier c hc j (hz.trans_lt (by norm_num)) w
  have hCompact := P.hasCompactSupport_shellMultiplier c hc j z w
  have hm : ContDiff ℝ ∞ m := (infraredMomentumPower_contDiff a b).mul hDiff
  have hG : shellMultiPartial
      (shellInverseFourierInterpolation (P.shellMultiplier c j z w)) (a,b) =
        shellInverseFourierInterpolation m :=
    shellInverseFourierInterpolation_multiPartial hDiff hCompact a b
  rw [hG, absorbedTorusShellCoordinate]
  change (((L^2)⁻¹ : ℝ) : ℂ) * ∑ n ∈ irModes c L, m (adaptedMode L n) *
      Complex.exp (Complex.I * (momentumPairing (adaptedMode L n) x : ℂ)) = _
  exact irModeSum_eq_image hc m hm (fun q hq => by
    simp [m, P.shellMultiplier_eq_zero_of_le c hc j z w hq]) hL x

/-- **Pointwise `L`-uniform decay of the absorbed torus line.** For a planar
decay `M exp(-δ √(r‖y‖))` of the differentiated planar line, the differentiated
torus line on the fundamental cell, once `rL ≥ 1`, is at most an `L`-independent
multiple of `exp(-(3δ/4) √(r‖x‖))`. -/
theorem norm_absorbedTorusShellCoordinate_le_of_planarDecay (P : GMT20Parameters)
    {c : ℝ} (hc : 0 < c) (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1/2) (w : ℤˣ) (a b : ℕ)
    {M δ r : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hr : 0 < r)
    (hF : ∀ y, ‖shellMultiPartial (shellInverseFourierInterpolation
      (P.shellMultiplier c j z w)) (a,b) y‖ ≤ M * Real.exp (-δ * √(r * ‖y‖)))
    {L : ℝ} (hrL : 1 ≤ r * L) (x : ℝ × ℝ) (hx1 : |x.1| ≤ L / 2) (hx2 : |x.2| ≤ L / 2) :
    ‖absorbedTorusShellCoordinate P c L j z w a b x‖ ≤
      M * ((16 : ℕ).factorial * (δ / 4)⁻¹ ^ 16 * Real.exp (δ / 4) * 17 ^ 2) *
        Real.exp (-(3 * δ / 4) * √(r * ‖x‖)) := by
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hr.le
  rw [absorbedTorusShellCoordinate_eq_imageSeries P hc j hz w a b hL x]
  exact norm_imageSeries_le_stretchedExp hM hδ hr hF hrL x hx1 hx2

/-- The member-uniform stretched exponential decay of one differentiated
planar line, in the C.3 cell coordinate (as in
`selectedOrdinary_coordinateWeightedMass`). -/
theorem selectedOrdinary_planarCoordinate_decay
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) (u v : ℕ) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1/2 → ∀ (w : ℤˣ) (x : ℝ × ℝ),
        let r := ((2 : ℝ)^j)⁻¹
        ‖shellMultiPartial (shellInverseFourierInterpolation (Q.shellMultiplier c j z w))
            (u,v) x‖ ≤ M * r^(1+(u+v)) * Real.exp (-δ * √(r * ‖x‖)) := by
  obtain ⟨A, d, hA, hd, H⟩ :=
    absorbedPlanarShell_coordinateDecay nativeUVC3Parameters (c := 1) zero_lt_one u v
  let c₀ := s.val / (4 * (1+b*s.val))
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity [P.hb, s.property]
  let a := d * Real.sqrt c₀
  have ha : 0 < a := mul_pos hd (Real.sqrt_pos.mpr hc₀)
  let M := nativeUVC3Parameters.sqrtDisc / s.val * A
  have hM : 0 < M := mul_pos (div_pos nativeUVC3Parameters.sqrtDisc_pos s.property) hA
  refine ⟨M, a, hM, ha, ?_⟩
  intro i D Q c j z hz w x r
  have hr : 0 < r := by dsimp only [r]; positivity
  have hcI : c/2 ∈ Set.Icc c₀ (1/2) :=
    (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hc₁ : c ≤ 1 := by linarith only [hcI.2]
  have hcc : c₀ ≤ c := by linarith only [hcI.1, hc₀]
  have hc : 0 < c := hc₀.trans_le hcc
  have hΔ := packet7C3SelectedChart_sqrtDisc_ge P i
  rw [coordinate_change_parameters Q nativeUVC3Parameters rfl hc j z hz w u v,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity [Q.sqrtDisc_pos,
      nativeUVC3Parameters.sqrtDisc_pos])]
  have hscale : √(c₀) * √(r * ‖x‖) ≤ √(r * ‖c • x‖) := by
    rw [← Real.sqrt_mul hc₀.le, norm_smul, Real.norm_of_nonneg hc.le]
    apply Real.sqrt_le_sqrt
    calc
      c₀ * (r * ‖x‖) ≤ c * (r * ‖x‖) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = r * (c * ‖x‖) := by ring
  have he := Real.exp_le_exp.mpr
    (show -d * √(r * ‖c • x‖) ≤ -a * √(r * ‖x‖) by
      dsimp only [a]
      linarith only [mul_le_mul_of_nonneg_left hscale hd.le])
  have hcoeff : c^(1+(u+v)) * nativeUVC3Parameters.sqrtDisc / Q.sqrtDisc ≤
      nativeUVC3Parameters.sqrtDisc / s.val := by
    refine (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left nativeUVC3Parameters.sqrtDisc_pos.le (pow_le_one₀ hc.le hc₁))
      Q.sqrtDisc_pos.le).trans ?_
    exact div_le_div_of_nonneg_left nativeUVC3Parameters.sqrtDisc_pos.le s.property hΔ
  calc
    _ ≤ (nativeUVC3Parameters.sqrtDisc / s.val) *
        (A * r^(1+(u+v)) * Real.exp (-a * √(r * ‖x‖))) :=
      mul_le_mul hcoeff ((H j z hz w (c • x)).trans
        (mul_le_mul_of_nonneg_left he (mul_nonneg hA.le (pow_nonneg hr.le _))))
        (norm_nonneg _) (by positivity [nativeUVC3Parameters.sqrtDisc_pos, s.property])
    _ = _ := by dsimp only [M]; ring

/-- **`L`-uniform pointwise domination of the differentiated absorbed torus
line, uniformly over the member and over derivative orders at most four.**
On the fundamental cell and for `rL ≥ 1`, the torus line is bounded by the
`L`-independent stretched exponential `M r^(1+(u+v)) exp(-(3δ/4) √(r‖y‖))`;
the planar line obeys the same bound with the full exponent `δ`. -/
theorem selectedOrdinary_torusCoordinate_domination
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1/2 → ∀ (w : ℤˣ),
        let r := ((2 : ℝ)^j)⁻¹
        ∀ u v : ℕ, u + v ≤ 4 →
        (∀ x : ℝ × ℝ, ‖shellMultiPartial (shellInverseFourierInterpolation
            (Q.shellMultiplier c j z w)) (u,v) x‖ ≤
              M * r^(1+(u+v)) * Real.exp (-δ * √(r * ‖x‖))) ∧
        ∀ {L : ℝ}, 1 ≤ r * L → ∀ x : ℝ × ℝ, |x.1| ≤ L / 2 → |x.2| ≤ L / 2 →
          ‖absorbedTorusShellCoordinate Q c L j z w u v x‖ ≤
            M * r^(1+(u+v)) * Real.exp (-(3 * δ / 4) * √(r * ‖x‖)) := by
  classical
  let I := Fin 5 × Fin 5
  choose M δ hM hδ H using
    (fun k : I => selectedOrdinary_planarCoordinate_decay P k.1.val k.2.val)
  let S : Finset I := Finset.univ
  have hS : S.Nonempty := Finset.univ_nonempty
  let M₀ := S.sup' hS M
  let δ₀ := S.inf' hS δ
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' hS δ
  have hMk (k : I) : M k ≤ M₀ := Finset.le_sup' (f := M) (Finset.mem_univ k)
  have hδk (k : I) : δ₀ ≤ δ k := Finset.inf'_le _ (Finset.mem_univ k)
  have hδ₀ : 0 < δ₀ := by
    change 0 < S.inf' hS δ
    rw [hk₀]
    exact hδ k₀
  have hM₀ : 0 < M₀ := (hM k₀).trans_le (hMk k₀)
  let K₁ : ℝ := (16 : ℕ).factorial * (δ₀ / 4)⁻¹ ^ 16 * Real.exp (δ₀ / 4) * 17 ^ 2
  have hK₁ : 0 ≤ K₁ := by positivity
  refine ⟨M₀ * (1 + K₁), δ₀, by positivity, hδ₀, ?_⟩
  intro i D Q c j z hz w r u v huv
  have hr : 0 < r := by dsimp only [r]; positivity
  have hc : 0 < c :=
    div_pos (mul_pos (by norm_num) D.shell.dStar.property)
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  let k : I := (⟨u, by omega⟩, ⟨v, by omega⟩)
  have hplane (x : ℝ × ℝ) : ‖shellMultiPartial (shellInverseFourierInterpolation
      (Q.shellMultiplier c j z w)) (u,v) x‖ ≤
        M₀ * r^(1+(u+v)) * Real.exp (-δ₀ * √(r * ‖x‖)) := by
    refine (H k i j z hz w x).trans ?_
    gcongr
    · exact hMk k
    · exact hδk k
  refine ⟨fun x => (hplane x).trans ?_, ?_⟩
  · gcongr
    nlinarith [mul_nonneg hM₀.le hK₁]
  · intro L hrL x hx1 hx2
    refine (norm_absorbedTorusShellCoordinate_le_of_planarDecay Q hc j hz w u v
      (by positivity) hδ₀ hr hplane hrL x hx1 hx2).trans ?_
    have hE : 0 ≤ Real.exp (-(3 * δ₀ / 4) * √(r * ‖x‖)) := (Real.exp_pos _).le
    have hpow : 0 ≤ r^(1+(u+v)) := by positivity
    change M₀ * r^(1+(u+v)) * K₁ * Real.exp (-(3 * δ₀ / 4) * √(r * ‖x‖)) ≤ _
    have : M₀ * r^(1+(u+v)) * K₁ ≤ M₀ * (1 + K₁) * r^(1+(u+v)) := by
      nlinarith [mul_nonneg hM₀.le hpow]
    exact mul_le_mul_of_nonneg_right this hE

private theorem count_coordinates_eq (d : List (Fin 2)) : d.count 0 + d.count 1 = d.length := by
  induction d with
  | nil => rfl
  | cons i d ih => fin_cases i <;> simp <;> omega

/-- **`L`-uniform pointwise domination of the labelled torus covariance.**
For each selected chart, ratio and depth `j` with `r = 2^{-j}`, and each total
derivative order `n ≤ 4`, there is one continuous nonnegative `G`, independent
of the period `L`, which is integrable against the Steiner edge weight at every
`κ ≤ κ₀` (with the member-uniform bound `B r^n / r`) and dominates every
labelled entry of that order on the closed ball of radius `T/2 = (c/2)L/2`
once `rL ≥ 1`. -/
theorem selectedOrdinaryLabelledPlacement_torusDomination
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let r := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ n : ℕ, n ≤ 4 →
        ∃ G : ℝ × ℝ → ℝ, Continuous G ∧ (∀ x, 0 ≤ G x) ∧
          (∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
            (∫⁻ x, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) 0) *
              ENNReal.ofReal (G x)) ≤ ENNReal.ofReal (B * r^n / r)) ∧
          ∀ {L : ℝ}, 1 ≤ r * L → ∀ {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ)
            (d e : Fin q → List (Fin 2)) (h k : Fin q),
            (d h).length + (e k).length = n →
            v k - u h ∈ Metric.closedBall (0 : ℝ × ℝ) ((c/2)*L/2) →
            ‖nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e h k‖ ≤
              G (v k - u h) := by
  obtain ⟨M, δ, hM, hδ, H⟩ := selectedOrdinary_torusCoordinate_domination P
  obtain ⟨I, hI, hmass⟩ := weightedShellMass_of_decay hδ
  let C₀ := s.val / (4 * (1+b*s.val))
  let K := max 1 C₀⁻¹
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity [s.property, P.hb]
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨(s.val/2) * K^6 * M * I, δ/4, by positivity [s.property], by positivity, ?_⟩
  intro i g j D c r hz n hn
  let Q := packet7C3Parameters D
  let σ := c/2
  have hr : 0 < r := by dsimp only [r]; positivity
  have hwidth : C₀ ≤ σ ∧ σ ≤ 1/2 :=
    (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hσ : 0 < σ := hC₀.trans_le hwidth.1
  have hσK : σ⁻¹ ≤ K := (inv_le_inv₀ hσ hC₀).mpr hwidth.1 |>.trans (le_max_right _ _)
  have hDstar : D.shell.dStar.val = s.val/2 :=
    congrArg (fun a => a.val/2) (P.chart i.1 i.2).1
  have hσΔ : σ * Q.sqrtDisc = s.val/2 := by
    dsimp only [σ, c, packet7InitialRadius]
    rw [hDstar, ← packet7C3_discriminant_eq]
    change (2*(s.val/2)/Q.sqrtDisc/2) * Q.sqrtDisc = s.val/2
    field_simp [Q.sqrtDisc_pos.ne']
  let p : ℝ := Q.sqrtDisc / σ * (σ⁻¹)^n
  have hp : 0 ≤ p := by positivity [Q.sqrtDisc_pos]
  let G : ℝ × ℝ → ℝ := fun x =>
    p * (M * r^(1+n)) * Real.exp (-(3 * δ / 4) * √(r * ‖σ⁻¹ • x‖))
  have hG0 (x : ℝ × ℝ) : 0 ≤ G x := by dsimp only [G]; positivity
  refine ⟨G, by dsimp only [G]; fun_prop, hG0, ?_, ?_⟩
  · intro κ hκ hκ₀
    -- the cell coordinate is at least twice the physical one
    have hdec (x : ℝ × ℝ) : ENNReal.ofReal (G x) ≤
        ENNReal.ofReal (p * (M * r^(1+n)) * Real.exp (-δ * √((9/8 * r) * ‖x‖))) := by
      apply ENNReal.ofReal_le_ofReal
      dsimp only [G]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have h2 : 2 * ‖x‖ ≤ ‖σ⁻¹ • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hσ).le]
        have : 2 ≤ σ⁻¹ := by
          rw [le_inv_comm₀ (by norm_num) hσ]; linarith [hwidth.2]
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      have hs1 : √((9/8 * r) * ‖x‖) = 3/4 * √(2 * r * ‖x‖) := by
        rw [show (9/8 * r) * ‖x‖ = (3/4)^2 * (2 * r * ‖x‖) by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      have hs2 : √(2 * r * ‖x‖) ≤ √(r * ‖σ⁻¹ • x‖) := by
        apply Real.sqrt_le_sqrt
        nlinarith
      rw [hs1]
      nlinarith
    have hm := hmass (s := 9/8 * r) (A := p * (M * r^(1+n))) (κ := κ) (t := r)
      (by positivity) (by positivity) hκ hκ₀ hr.le (by linarith)
      (fun x => ENNReal.ofReal (G x)) hdec
    refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
    -- constants
    have hpK : p ≤ (s.val/2) * K^6 := by
      have hΔ : Q.sqrtDisc / σ = (s.val/2) * (σ⁻¹)^2 := by
        rw [← hσΔ]; field_simp
      have h1 : (σ⁻¹)^2 ≤ K^2 := pow_le_pow_left₀ (by positivity) hσK _
      have h2 : (σ⁻¹)^n ≤ K^4 :=
        (pow_le_pow_left₀ (by positivity) hσK _).trans (pow_le_pow_right₀ hK hn)
      calc p = (s.val/2) * ((σ⁻¹)^2 * (σ⁻¹)^n) := by dsimp only [p]; rw [hΔ]; ring
        _ ≤ (s.val/2) * (K^2 * K^4) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity [s.property])
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (s.val/2) * K^6 := by ring
    have hr2 : p * (M * r^(1+n)) * I / (9/8 * r)^2 ≤ p * M * I * r^n / r := by
      rw [div_le_div_iff₀ (by positivity) hr]
      have hpos : 0 ≤ p * M * I * r^n * r^2 := by positivity
      have e1 : p * (M * r^(1+n)) * I * r = p * M * I * r^n * r^2 := by ring
      have e2 : p * M * I * r^n * (9/8 * r)^2 = 81/64 * (p * M * I * r^n * r^2) := by ring
      rw [e1, e2]
      linarith
    refine hr2.trans ?_
    apply div_le_div_of_nonneg_right _ hr.le
    have : 0 ≤ M * I * r^n := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hpK this]
  · intro L hrL q χ ψ u v d e h k hlen hball
    have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hr.le
    have he := nativeOrdinaryOccurrenceJet_contract_units D g hL j
      (χ h) (ψ k) (u h) (v k) (d h) (e k)
    change nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e h k = _ at he
    rw [he]
    split
    · rename_i hχ
      let A := (d h).count 0 + (e k).count 0
      let B' := (d h).count 1 + (e k).count 1
      have hOrder : A + B' = n := by
        dsimp only [A, B']
        have h1 := count_coordinates_eq (d h)
        have h2 := count_coordinates_eq (e k)
        omega
      set y := σ⁻¹ • (v k - u h) with hy
      have hxn : ‖v k - u h‖ ≤ σ * L / 2 := by
        have := mem_closedBall_zero_iff.mp hball
        simpa only [σ, mul_div_assoc] using this
      have hcoord (t : ℝ) (ht : |t| ≤ ‖v k - u h‖) : |σ⁻¹ * t| ≤ L / 2 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hσ), inv_mul_le_iff₀ hσ]
        linarith
      have hy1 : |y.1| ≤ L / 2 := hcoord _ (by
        simpa only [Real.norm_eq_abs] using norm_fst_le (v k - u h))
      have hy2 : |y.2| ≤ L / 2 := hcoord _ (by
        simpa only [Real.norm_eq_abs] using norm_snd_le (v k - u h))
      have hT : ‖absorbedTorusShellCoordinate Q c L j (nativeStepRatio D g j)
          (if χ h then 1 else -1) A B' y‖ ≤
            M * r^(1+n) * Real.exp (-(3 * δ / 4) * √(r * ‖y‖)) := by
        have := (H i j (nativeStepRatio D g j) hz (if χ h then 1 else -1) A B'
          (by omega)).2 hrL y hy1 hy2
        rw [hOrder] at this
        exact this
      rw [norm_mul, norm_mul, norm_mul]
      have hn1 : ‖(-(Q.sqrtDisc : ℂ) / (σ : ℂ))‖ = Q.sqrtDisc / σ := by
        rw [norm_div, norm_neg, Complex.norm_of_nonneg Q.sqrtDisc_pos.le,
          Complex.norm_of_nonneg hσ.le]
      have hn2 : ‖((σ : ℂ)⁻¹)^((d h).length + (e k).length)‖ = (σ⁻¹)^n := by
        rw [norm_pow, norm_inv, Complex.norm_of_nonneg hσ.le, hlen]
      have hn3 : ‖(-1 : ℂ)^(d h).length‖ = 1 := by simp
      rw [hn1, hn2, hn3, mul_one]
      change Q.sqrtDisc / σ * (σ⁻¹)^n * ‖absorbedTorusShellCoordinate Q c L j
          (nativeStepRatio D g j) (if χ h then 1 else -1) A B' y‖ ≤
        p * (M * r^(1+n)) * Real.exp (-(3 * δ / 4) * √(r * ‖y‖))
      calc _ = p * ‖absorbedTorusShellCoordinate Q c L j
            (nativeStepRatio D g j) (if χ h then 1 else -1) A B' y‖ := by
            dsimp only [p]
        _ ≤ p * (M * r^(1+n) * Real.exp (-(3 * δ / 4) * √(r * ‖y‖))) :=
            mul_le_mul_of_nonneg_left hT hp
        _ = _ := by ring
    · rw [norm_zero]
      exact hG0 _

end TiltedIsing.Impl.Reference.Packet7R1
