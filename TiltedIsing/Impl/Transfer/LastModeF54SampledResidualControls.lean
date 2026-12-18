-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUniformResidualGrid
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
import all TiltedIsing.Impl.Transfer.LastModeMovingResidualJets
import all TiltedIsing.Impl.Transfer.LastModeMovingResidualRegularity
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import Mathlib.Tactic

/-! # Common residual controls for sampled quadratic normalization -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers MeasureTheory
open scoped ContDiff

/-- The active denominator margin can be chosen from common dispersion
bounds before the chart is selected (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_activeDenominator_uniform_of_dispersionBounds
    {ι : Type*} (chart : ι → AdaptedInfraredCutoffData) (d : {x : ℝ // 0 < x})
    {I c A B : ℝ} (hI : 0 < I) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (hinv : ∀ i, ‖(chart i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hscale : ∀ i, (chart i).shell.dStar.val = d.val)
    (hdisp : ∀ i ν q, let D := chart i;
      c * momentumNorm q ≤ ‖linearDispersion D.shell ν q‖ ∧
      ‖D.shell.differential ν‖ ≤ B ∧
      ‖iteratedFDeriv ℝ 2 D.shell.D q‖ ≤ A ∧
      ‖localDispersion D.shell ν q - linearDispersion D.shell ν q‖ ≤
        A * momentumNorm q ^ 2 ∧
      ∀ j, adaptedInfraredCutoff D j q ≠ 0 →
        c * momentumNorm q ≤ ‖localDispersion D.shell ν q‖) :
    ∃ ε c : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ 0 < c ∧
      ∀ i,
      let D := chart i;
      (∀ ν, 4 * ε * ‖D.shell.differential ν‖ ≤ c) ∧
      ∀ (z Z : ℕ → ℝ), Z 0 = 1 →
      (∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) →
      ∀ j, (∀ k ≤ j, |z k| ≤ ε) →
      ∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D j q ≠ 0 →
      ∀ a : ℝ, |a| ≤ ε →
        c * Z j * momentumNorm q ≤
          ‖(Z j : ℂ) * (1 + (a : ℂ) * (adaptedInfraredCutoff D j q : ℂ)) *
            linearDispersion D.shell ν q +
            (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖ := by
  let K := 2 * Real.sqrt 2 * (I + 1)
  have hTwo : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hK : 0 < K := by dsimp only [K]; positivity
  let e := min (1 / 4) (c / (16 * B))
  have he : 0 < e := by dsimp [e]; positivity
  have he₁ : e ≤ 1 / 4 := min_le_left _ _
  have he₂ : 16 * B * e ≤ c := by
    have h := min_le_right (1 / 4) (c / (16 * B))
    rw [le_div_iff₀ (by positivity)] at h
    simpa only [e, mul_comm (16 * B)] using h
  let t := c / (4 * A * K)
  have ht : 0 < t := by dsimp [t]; positivity
  have htEq : A * K * t = c / 4 := by dsimp [t]; field_simp
  obtain ⟨η, hη, -, hregime⟩ := criticalNormalization_regime d.property
    (show 0 < t / 2 by positivity) he
  refine ⟨min η e, c / 4, lt_min hη he, (min_le_right _ _).trans he₁, by positivity, ?_⟩
  intro i D
  have hDstar : D.shell.dStar.val = d.val := hscale i
  have hupper (ν : Fin 2) : ‖D.shell.differential ν‖ ≤ B := (hdisp i ν 0).2.1
  refine ⟨?_, ?_⟩
  · intro ν
    have hb := mul_le_mul (min_le_right η e) (hupper ν)
      (norm_nonneg _) he.le
    linarith
  intro z Z hZ₀ hstep j hz ν q hq hχ a ha
  obtain ⟨hZ, hreg⟩ := hregime z Z hZ₀ hstep j
    (fun k hk => (hz k hk).trans (min_le_left _ _))
  let s := infraredScale D.shell j
  let χ := adaptedInfraredCutoff D j q
  let L := linearDispersion D.shell ν q
  let d := localDispersion D.shell ν q
  let m := momentumNorm q
  have hm : 0 < m := (norm_pos_iff.mpr hq).trans_le (momentumProductNorm_le q)
  have hχbounds : 0 ≤ χ ∧ χ ≤ 1 := infraredCutoff_value_bounds _ _
  have hnorm : ‖q‖ ≤ 2 * ‖D.A.symm.toContinuousLinearMap‖ * s :=
    le_of_not_gt fun h => hχ ((lastMode_adaptedCutoff_bounds D j q).2.2 h)
  have hInv : ‖D.A.symm.toContinuousLinearMap‖ ≤ I := hinv i
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨hL, _, _, hTaylor, hd⟩ := hdisp i ν q
  have hL' : ‖L‖ ≤ B * m :=
    ((D.shell.differential ν).le_opNorm q).trans (mul_le_mul (hupper ν)
      (momentumProductNorm_le q) (norm_nonneg _) hB.le)
  have haχ : ‖(a : ℂ) * (χ : ℂ)‖ ≤ e := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hχbounds.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hχbounds.2).trans (ha.trans (min_le_right _ _))
  let b := (Z j : ℂ) * (1 + (a : ℂ) * (χ : ℂ))
  let U := b * L + (d - L)
  change c / 4 * Z j * m ≤ ‖U‖
  rcases hreg with hclose | hsmall
  · have hZhi : Z j ≤ 2 := by linarith [(abs_le.mp hclose).2]
    have hb : ‖b - 1‖ ≤ 3 * e := by
      rw [show b - 1 = ((Z j : ℂ) - 1) + (Z j : ℂ) * ((a : ℂ) * (χ : ℂ)) by
        dsimp [b]; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have haux := mul_le_mul hZhi haχ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hdiff : U - (b - 1) * L = d := by dsimp [U]; ring
    have htri := norm_sub_le U ((b - 1) * L)
    rw [hdiff, norm_mul] at htri
    have hdq := hd j hχ
    have hu := mul_le_mul hb hL' (norm_nonneg _) (show 0 ≤ 3 * e by positivity)
    have hbound : 3 * e * B ≤ c / 2 := by nlinarith
    have herror := mul_le_mul_of_nonneg_right hbound hm.le
    have hfirst := mul_le_mul_of_nonneg_right hZhi
      (show 0 ≤ c / 4 * m by positivity)
    nlinarith only [htri, hdq, hu, herror, hfirst]
  · have hms : m ≤ K * s := by
      calc
        m ≤ Real.sqrt 2 * ‖q‖ := momentumNorm_le_sqrt_two_mul_productNorm q
        _ ≤ Real.sqrt 2 * (2 * ‖D.A.symm.toContinuousLinearMap‖ * s) :=
          mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt 2 * (2 * I * s) := by gcongr
        _ ≤ K * s := by dsimp only [K]; nlinarith only [mul_nonneg hTwo.le hs.le]
    have hsZ : s ≤ t * Z j := by
      simpa only [s, infraredScale, hDstar, pow_succ, div_mul_eq_div_div, div_le_div_iff_of_pos_right
        (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div] using hsmall
    have hb : Z j / 2 ≤ ‖b‖ := by
      have he' := norm_sub_le (1 + (a : ℂ) * (χ : ℂ)) ((a : ℂ) * (χ : ℂ))
      rw [add_sub_cancel_right, norm_one] at he'
      rw [show ‖b‖ = Z j * ‖1 + (a : ℂ) * (χ : ℂ)‖ by
        simp only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]]
      have hh := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 2 ≤
        ‖1 + (a : ℂ) * (χ : ℂ)‖) hZ.le
      linarith
    have hrem : ‖d - L‖ ≤ (c / 4 * Z j) * m := by
      have hmZ : m ≤ K * (t * Z j) := hms.trans (mul_le_mul_of_nonneg_left hsZ hK.le)
      calc
        _ ≤ A * m ^ 2 := hTaylor
        _ ≤ A * (K * (t * Z j)) * m := by
          rw [pow_two, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmZ hA.le) hm.le
        _ = _ := by rw [← htEq]; ring
    have hdiff : U - (d - L) = b * L := by dsimp [U]; ring
    have htri := norm_sub_le U (d - L)
    rw [hdiff, norm_mul] at htri
    have hlo := mul_le_mul hb hL (by positivity : 0 ≤ c * m) (norm_nonneg b)
    linarith only [htri, hrem, hlo]

/-- Second directional derivatives of the log residual, at common cutoff
and dispersion bounds (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_planarResidual_hessian_uniform_of_dispersionBounds
    {ι : Type*} (chart : ι → AdaptedInfraredCutoffData) (d : {x : ℝ // 0 < x})
    {I c₀ P L : ℝ} (hI : 0 < I) (hc₀ : 0 < c₀) (hP : 0 < P) (hL : 0 < L)
    (hinv : ∀ i, ‖(chart i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hscale : ∀ i, (chart i).shell.dStar.val = d.val)
    (hdisp : ∀ i ν q, let D := chart i;
      c₀ * momentumNorm q ≤ ‖linearDispersion D.shell ν q‖ ∧
      ‖D.shell.differential ν‖ ≤ L ∧
      ‖iteratedFDeriv ℝ 2 D.shell.D q‖ ≤ P ∧
      ‖localDispersion D.shell ν q - linearDispersion D.shell ν q‖ ≤
        P * momentumNorm q ^ 2 ∧
      ∀ j, adaptedInfraredCutoff D j q ≠ 0 →
        c₀ * momentumNorm q ≤ ‖localDispersion D.shell ν q‖)
    {U C R : ℝ} (hU : 0 < U) (hC : 0 < C) (hR : 0 < R)
    (hforward : ∀ i, ‖(chart i).A.toContinuousLinearMap‖ ≤ U)
    (hcutoff : ∀ i n x, ‖iteratedFDeriv ℝ n (fun x => ((chart i).shell.chi x : ℂ)) x‖ ≤
      C * R ^ n * (Nat.factorial n : ℝ)^2) :
    ∃ ε > 0, ∃ B > 0,
      ∀ i,
      let D := chart i;
      ∀ (Z : ℕ → ℝ), Z 0 = 1 → (∀ k, 0 < Z k) → ∀ j : ℕ,
        let z k := Z (k + 1) / Z k - 1
        (∀ k ≤ j, |z k| ≤ ε) → ∀ (ν : Fin 2) (q v : ℝ × ℝ), q ≠ 0 →
        let f := fun t : ℝ => lastModeGridQuadraticLog D (Z j) (z j) j ν (q + t • v) -
          lastModeGridSmoothLog D (z j) j (q + t • v)
        ‖iteratedDeriv 2 f 0‖ ≤ B * |z j| * (Z j)⁻¹ * ‖v‖^2 / ‖q‖ := by
  obtain ⟨ε, c, hε, hε₁, hc, hden⟩ :=
    lastMode_activeDenominator_uniform_of_dispersionBounds chart d hI hc₀ hP hL hinv hscale hdisp
  let A := P / c₀ + 2 * P * L / c₀^2 + 2 * P * L^2 / c₀^3
  let B := 1 + C * (R * U) + 4 * C * (R * U)^2
  let Ainv := 2 * I
  let S := d.val
  let K := (min (1 / 2 : ℝ) (c / L))⁻¹
  let E := 1 + B * Ainv + B * Ainv^2
  let J₀ := E + A * Ainv * S
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hI' : 0 ≤ Ainv := by dsimp only [Ainv]; positivity
  have hS : 0 ≤ S := d.property.le
  have hK : 0 < K := inv_pos.mpr (lt_min (by norm_num) (div_pos hc hL))
  have hE : 0 < E := by dsimp [E]; positivity
  have hJ : 0 < J₀ := add_pos_of_pos_of_nonneg hE (mul_nonneg (mul_nonneg hA.le hI') hS)
  refine ⟨ε, hε, K^2 * (4 * E * A) + 2 * K^3 * (2 * E * A) * J₀, by positivity, ?_⟩
  intro i D Z hZ₀ hZ
  obtain ⟨hεc, hactive⟩ := hden i
  have hlower (ν : Fin 2) (q : ℝ × ℝ) :
      c₀ * ‖q‖ ≤ ‖linearDispersion D.shell ν q‖ :=
    (mul_le_mul_of_nonneg_left (momentumProductNorm_le q) hc₀.le).trans (hdisp i ν q).1
  have hupper (ν : Fin 2) : ‖D.shell.differential ν‖ ≤ L :=
    (hdisp i ν 0).2.1
  have hcurv := lastMode_curvature_line_jets_of_bounds D.shell hP hc₀ hL
    (fun q => (hdisp i 0 q).2.2.1) (fun ν q _ => hlower ν q) hupper
  have hcut := lastMode_cutoff_line_jets_of_bounds D hC hR hU.le
    (hforward i) (hcutoff i)
  refine lastMode_planarResidual_hessian_of_bounds D hε hε₁ hc hεc hA hB hL hI' hS
    hupper ?_ (hscale i).le (fun ν q _ hq => (mul_pos hc₀ hq).trans_le (hlower ν q))
    hactive hcurv hcut Z hZ₀ hZ
  exact mul_le_mul_of_nonneg_left (hinv i) (by norm_num)

/-- The periodic residual is regular away from its center, with an error
coefficient common to the family (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_residual_regular_uniform_of_dispersionBounds
    {ι : Type*} (chart : ι → AdaptedInfraredCutoffData) (d : {x : ℝ // 0 < x})
    {I c A B : ℝ} (hI : 0 < I) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (hinv : ∀ i, ‖(chart i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hscale : ∀ i, (chart i).shell.dStar.val = d.val)
    (hdisp : ∀ i ν q, let D := chart i;
      c * momentumNorm q ≤ ‖linearDispersion D.shell ν q‖ ∧
      ‖D.shell.differential ν‖ ≤ B ∧
      ‖iteratedFDeriv ℝ 2 D.shell.D q‖ ≤ A ∧
      ‖localDispersion D.shell ν q - linearDispersion D.shell ν q‖ ≤
        A * momentumNorm q ^ 2 ∧
      ∀ j, adaptedInfraredCutoff D j q ≠ 0 →
        c * momentumNorm q ≤ ‖localDispersion D.shell ν q‖) :
    ∃ ε > 0, ∃ B > 0,
      ∀ i,
      let D := chart i;
      ∀ (Z : ℕ → ℝ), Z 0 = 1 → (∀ k, 0 < Z k) → ∀ j : ℕ,
      let z k := Z (k + 1) / Z k - 1
      (∀ k ≤ j, |z k| ≤ ε) → ∀ ν : Fin 2,
      let f := lastModePeriodicLogResidual D (Z j) (z j) j ν
      Continuous f ∧
        (∀ x, rgFourierProjection x ≠ rgFourierProjection (D.shell.p ν) →
          ContDiffAt ℝ ∞ (fun x => f (rgFourierProjection x)) x) ∧
        ∀ k, ‖f k‖ ≤ B * |z j| * (Z j)⁻¹ *
          dist k (rgFourierProjection (D.shell.p ν)) := by
  obtain ⟨ε, c', hε, hε₁, hc', hactiveFamily⟩ :=
    lastMode_activeDenominator_uniform_of_dispersionBounds chart d hI hc hA hB hinv hscale hdisp
  refine ⟨ε, hε, 2 * (A / c') * Real.sqrt 2, by positivity, ?_⟩
  intro i D Z hZ₀ hZpos j z hzero ν f
  obtain ⟨hεc, hactive⟩ := hactiveFamily i
  have hTaylor (q : ℝ × ℝ) : ‖localDispersion D.shell ν q -
      linearDispersion D.shell ν q‖ ≤ A * momentumNorm q ^ 2 := (hdisp i ν q).2.2.2.1
  let a : ℕ → ℝ := fun k => match k with
    | 0 => 0
    | n + 1 => z n
  have hstep (k : ℕ) : Z (k + 1) = Z k * (1 + a (k + 1)) := by
    have hZn : Z k ≠ 0 := (hZpos k).ne'
    change Z (k + 1) = Z k * (1 + (Z (k + 1) / Z k - 1))
    field_simp
    ring
  have hz : |z j| ≤ 1 / 4 := (hzero j le_rfl).trans hε₁
  have hZ : 0 < Z j := hZpos j
  have hden (q : ℝ × ℝ) (hq : q ≠ 0) (hχ : adaptedInfraredCutoff D j q ≠ 0) :
      c' * Z j * momentumNorm q ≤ ‖(Z j : ℂ) * linearDispersion D.shell ν q +
        (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖ := by
    have ha (k : ℕ) (hk : k ≤ j) : |a k| ≤ ε := by
      cases k with
      | zero => simpa only [a, abs_zero] using hε.le
      | succ k => exact hzero k (by omega)
    simpa using hactive a Z hZ₀ hstep j ha ν q hq hχ 0 (by simpa using hε.le)
  have hsmall : 4 * |z j| * ‖D.shell.differential ν‖ ≤ c' := by
    calc
      _ ≤ 4 * ε * ‖D.shell.differential ν‖ := by gcongr; exact hzero j le_rfl
      _ ≤ _ := hεc ν
  exact lastMode_periodicResidual_regular_of_denominator D j ν hZ hz hc' hA
    hsmall hTaylor hden

/-- The active denominator estimate in the outgoing shell units of the
sampled recursion. At cutoff index `j+1` the residual uses `R.Z j`
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledActiveDenominator_uniform_of_dispersionBounds
    {ι : Type*} (chart : ι → AdaptedInfraredCutoffData) (d : {x : ℝ // 0 < x})
    {I c A B : ℝ} (hI : 0 < I) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (hinv : ∀ i, ‖(chart i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hscale : ∀ i, (chart i).shell.dStar.val = d.val)
    (hdisp : ∀ i ν q, let D := chart i;
      c * momentumNorm q ≤ ‖linearDispersion D.shell ν q‖ ∧
      ‖D.shell.differential ν‖ ≤ B ∧
      ‖iteratedFDeriv ℝ 2 D.shell.D q‖ ≤ A ∧
      ‖localDispersion D.shell ν q - linearDispersion D.shell ν q‖ ≤
        A * momentumNorm q ^ 2 ∧
      ∀ j, adaptedInfraredCutoff D j q ≠ 0 →
        c * momentumNorm q ≤ ‖localDispersion D.shell ν q‖) :
    ∃ ε c' : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ 0 < c' ∧
      ∀ i (Hflow : SourceCriticalHistory),
        let D := chart i
        let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
        (∀ j, |R.z (j + 1)| ≤ ε) →
        (∀ j, 0 < R.Z j) ∧
        ∀ j (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D (j + 1) q ≠ 0 →
          ∀ a : ℝ, |a| ≤ ε →
          c' * R.Z j * momentumNorm q ≤ ‖(R.Z j : ℂ) *
            (1 + (a : ℂ) * (adaptedInfraredCutoff D (j + 1) q : ℂ)) * linearDispersion D.shell ν q +
            (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖ := by
  obtain ⟨ε, c', hε, hquarter, hc', hden⟩ :=
    lastMode_activeDenominator_uniform_of_dispersionBounds chart d hI hc hA hB hinv hscale hdisp
  refine ⟨ε, c', hε, hquarter, hc', ?_⟩
  intro i Hflow D R hratio
  have hR (j : ℕ) : 0 < R.Z j := by
    induction j with
    | zero => rw [R.Z_zero]; norm_num
    | succ j ih =>
      rw [(R.step j).2]
      have hz := (abs_le.mp ((hratio j).trans hquarter)).1
      exact mul_pos ih (by linarith)
  refine ⟨hR, ?_⟩
  let Z k := R.Z (k - 1)
  let z k := R.z (k - 1)
  have hZ₀ : Z 0 = 1 := R.Z_zero
  have hstep (k : ℕ) : Z (k + 1) = Z k * (1 + z (k + 1)) := by
    cases k with
    | zero => simp only [Z, z, Nat.add_sub_cancel, Nat.zero_sub, R.z_zero, add_zero, mul_one]
    | succ k => exact (R.step k).2
  have hz (k : ℕ) : |z k| ≤ ε := by
    unfold z
    generalize k - 1 = n
    cases n with
    | zero => simpa only [R.z_zero, abs_zero] using hε.le
    | succ n => exact hratio n
  intro j ν q hq hcut a ha
  simpa only [Z, Nat.add_sub_cancel] using
    (hden i).2 z Z hZ₀ hstep (j + 1) (fun k _ => hz k) ν q hq hcut a ha

end TiltedIsing.Impl.Transfer
