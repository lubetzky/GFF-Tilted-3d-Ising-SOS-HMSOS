-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgScaledCompensatingJets
import TiltedIsing.Impl.RG.DressedDispersionSourcePeriodization
import TiltedIsing.Impl.RG.FirstIntegrationSymbolGevrey
import TiltedIsing.Impl.RG.InfraredAdaptedCutoffCovariance
import TiltedIsing.Impl.RG.ReferenceLatticeGMT20Bridge
import Mathlib.Tactic

/-! # Scale-dependent derivatives of the actual periodic dressed symbol -/

public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped ContDiff Topology

/-- A centered torus chart preserves each given derivative bound on a
local correction supported strictly inside the period seam. The bound
can have a different dependence on scale at every derivative order
(§5.4.3 [`sec:physical-matching`]). -/
theorem coefficientRg_periodizedCorrection_deriv_le
    {f : ℝ × ℝ → ℂ} {R B : ℝ} (hR : 0 ≤ R) (hRπ : R < Real.pi)
    (hzero : ∀ q, R < momentumNorm q → f q = 0)
    (p : ℝ × ℝ) (n : ℕ) (hB : 0 ≤ B) (hjet : ∀ q, ‖iteratedFDeriv ℝ n f q‖ ≤ B)
    (q : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (fun x => f (physicalTorusChartDifference x p)) q‖ ≤ B := by
  by_cases hseam : physicalChartFloorCoordinate1 p q =
      (⌊physicalChartFloorCoordinate1 p q⌋ : ℤ) ∨
      physicalChartFloorCoordinate2 p q = (⌊physicalChartFloorCoordinate2 p q⌋ : ℤ)
  · have hz := physicalTorusChartDifference_comp_eq_zero_eventually_of_seam R hR hRπ hzero q p hseam
    rw [(hz.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds]
    simpa using hB
  · push Not at hseam
    obtain ⟨m, k, _, he⟩ := physicalTorusChartDifference_eventually_affine q p hseam.1 hseam.2
    let v := p + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (k : ℝ))
    have hf : (fun x => f (physicalTorusChartDifference x p)) =ᶠ[𝓝 q] fun x => f (x - v) := by
      filter_upwards [he] with x hx
      rw [hx]
      congr 1
      dsimp [v]
      abel
    rw [(hf.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds, iteratedFDeriv_comp_sub]
    exact hjet _

/-- In the physical chart, the two exact compensating corrections
have Gevrey bounds of order `s₀ ^ (2 - n)` at derivative order `n`.
The bare symbol and the rescaled chart geometry fix the constants
before the cutoff and the moving parameter (§5.4.3 [`sec:physical-matching`]). -/
theorem coefficientRgDressedSymbol_scaledHigherDerivatives
    {ι : Type*} (P : ι → PhysicalDispersionSetup)
    (χ : (ℝ × ℝ) → ℝ) (hχ : IsGevreyTwo χ)
    (hχsupport : ∀ q, 2 < momentumNorm q → χ q = 0)
    (hprofile : ∀ i, (P i).chi = χ)
    (A : ι → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    {M I Bμ Rμ : ℝ} (hM : 0 < M) (hI : 0 < I) (hBμ : 0 < Bμ) (hRμ : 0 < Rμ)
    (hmap : ∀ i, ‖(A i).toContinuousLinearMap‖ ≤ M)
    (hinv : ∀ i, ‖(A i).symm.toContinuousLinearMap‖ ≤ I)
    (hbareSmooth : ∀ i, ContDiff ℝ ∞ (P i).mu)
    (hbare : ∀ i n q, ‖iteratedFDeriv ℝ n (P i).mu q‖ ≤ Bμ * Rμ ^ n * (Nat.factorial n : ℝ) ^ 2)
    (hgeom : ∀ i q, physicalDispersionCoordinateMap (P i) q = A i q)
    (hscale : ∀ i, (P i).s0.val ≤ 1 ∧ 4 * I * (P i).s0.val < Real.pi)
    (hparam : ∀ i, physicalChartParameterNorm (P i).y ≤ (P i).s0.val) :
    ∃ B R : ℝ, 0 < B ∧ 0 < R ∧ ∀ i n q,
      ‖iteratedFDeriv ℝ (n + 2) (physicalDressedDispersion (P i)) q‖ ≤
        B * (R / (P i).s0.val) ^ n * (Nat.factorial (n + 2) : ℝ) ^ 2 := by
  let s (i : ι) := (P i).s0.val
  have hs (i : ι) : 0 < s i := (P i).s0.property
  let v (iw : ι × Bool) : PhysicalChartParameter :=
    let y := (P iw.1).y
    let r := (s iw.1 : ℂ)⁻¹
    if iw.2 then (r * y.1, r * y.2.1, r * y.2.2)
    else (r * star y.1, -(r * star y.2.1), -(r * star y.2.2))
  have hv (iw : ι × Bool) : physicalChartParameterNorm (v iw) ≤ 1 := by
    obtain ⟨i, w⟩ := iw
    have hfac : ‖((s i : ℝ) : ℂ)⁻¹‖ = (s i)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs i)]
    have hterm : Real.sqrt ((s i)⁻¹ ^ 2 * (‖(P i).y.1‖ ^ 2 +
        ‖(P i).y.2.1‖ ^ 2 + ‖(P i).y.2.2‖ ^ 2)) ≤ 1 := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (hs i).le)]
      exact (mul_le_mul_of_nonneg_left (hparam i) (inv_nonneg.mpr (hs i).le)).trans_eq
        (inv_mul_cancel₀ (hs i).ne')
    cases w <;> simp only [v, Bool.false_eq_true, ↓reduceIte, physicalChartParameterNorm,
      norm_neg, norm_mul, norm_star, hfac] <;>
      convert hterm using 2 <;> ring
  let f (iw : ι × Bool) (q : ℝ × ℝ) :=
    (χ (A iw.1 q) : ℂ) * ((v iw).1 + (v iw).2.1 * (q.1 : ℂ) + (v iw).2.2 * (q.2 : ℂ))
  obtain ⟨Bc, Rc, hBc, hRc, hsm, hj⟩ :=
    coefficientRgCompensatingJet_scaledGevrey χ hχ hχsupport (fun iw : ι × Bool => A iw.1)
      hM hI (fun iw => hmap iw.1) (fun iw => hinv iw.1) v hv
  let F (iw : ι × Bool) (q : ℝ × ℝ) :=
    ((s iw.1 : ℂ) ^ 2) • f iw ((s iw.1)⁻¹ • q)
  have hlocal (i : ι) (w : Bool) (q : ℝ × ℝ) :
      F (i, w) q = (physicalDispersionAdaptedCutoff (P i) q : ℂ) *
        (if w then physicalDispersionJetPlus (P i) q else physicalDispersionJetMinus (P i) q) := by
    have hχeq : χ (A i ((s i)⁻¹ • q)) = physicalDispersionAdaptedCutoff (P i) q := by
      unfold physicalDispersionAdaptedCutoff
      rw [hprofile, hgeom, map_smul]
      congr 1
      ext <;> simp [s, div_eq_mul_inv, mul_comm]
    have hc : (↑(s i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs i).ne'
    cases w <;> simp only [F, f, v, Bool.false_eq_true, ↓reduceIte, hχeq,
      smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_neg,
      physicalDispersionJetPlus, physicalDispersionJetMinus,
      star_add, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal] <;>
      change _ = _ <;> unfold s at hc ⊢ <;> field_simp
  have hFzero (iw : ι × Bool) (q : ℝ × ℝ) (hq : 4 * I * s iw.1 < momentumNorm q) : F iw q = 0 := by
    let x := (s iw.1)⁻¹ • q
    have hx : 4 * I < momentumNorm x := by
      rw [show x = (s iw.1)⁻¹ • q from rfl,
        referenceLattice_momentumNorm_smul (inv_pos.mpr (hs iw.1)), ← div_eq_inv_mul]
      exact (lt_div_iff₀ (hs iw.1)).mpr hq
    have hall : momentumNorm x ≤ 2 * (I * momentumNorm (A iw.1 x)) := by
      have h := (A iw.1).symm.toContinuousLinearMap.le_opNorm (A iw.1 x)
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
      calc
        _ ≤ Real.sqrt 2 * ‖x‖ := momentumNorm_le_sqrt_two_mul_productNorm x
        _ ≤ 2 * (I * momentumNorm (A iw.1 x)) :=
          mul_le_mul ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
            (h.trans (mul_le_mul (hinv iw.1) (momentumProductNorm_le _)
              (norm_nonneg _) hI.le)) (norm_nonneg _) (by norm_num)
    have hχout : 2 < momentumNorm (A iw.1 x) := by
      by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left h hI.le]
    change ((s iw.1 : ℂ) ^ 2) •
      ((χ (A iw.1 x) : ℂ) * ((v iw).1 + (v iw).2.1 * (x.1 : ℂ) + (v iw).2.2 * (x.2 : ℂ))) = 0
    rw [hχsupport _ hχout, Complex.ofReal_zero, zero_mul, smul_zero]
  have hFjet (iw : ι × Bool) (n : ℕ) (q : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ (n + 2) (F iw) q‖ ≤
        Bc * Rc ^ 2 * (Rc / s iw.1) ^ n * (Nat.factorial (n + 2) : ℝ) ^ 2 := by
    have hscale' := infrared_iteratedFDeriv_translate_scale_bound (hsm iw) 0 (s iw.1)⁻¹
      (inv_pos.mpr (hs iw.1)) (n + 2) q
    simp only [zero_add] at hscale'
    have hFs : ContDiff ℝ ∞ (fun q => f iw ((s iw.1)⁻¹ • q)) :=
      (hsm iw).comp (contDiff_id.const_smul _)
    change ‖iteratedFDeriv ℝ (n + 2) (fun q => ((s iw.1 : ℂ) ^ 2) •
      f iw ((s iw.1)⁻¹ • q)) q‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hFs.contDiffAt.of_le (by simp)), norm_smul,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs iw.1)]
    refine (mul_le_mul_of_nonneg_left (hscale'.trans (mul_le_mul_of_nonneg_right
      (hj iw _ _) (pow_nonneg (inv_nonneg.mpr (hs iw.1).le) _))) (sq_nonneg _)).trans_eq ?_
    rw [pow_add Rc n 2, pow_add (s iw.1)⁻¹ n 2, div_pow, inv_pow, inv_pow]
    field_simp [(hs iw.1).ne']
  let R := max Rc Rμ
  refine ⟨Bμ * Rμ ^ 2 + 2 * Bc * Rc ^ 2, R, by positivity, hRc.trans_le (le_max_left _ _), ?_⟩
  intro i n q
  let center (w : Fin 2) := ((physicalDispersionPoint (P i) w).re, (physicalDispersionPoint (P i) w).im)
  let plus (x : ℝ × ℝ) := F (i, true) (physicalTorusChartDifference x (center 0))
  let minus (x : ℝ × ℝ) := F (i, false) (physicalTorusChartDifference x (center 1))
  have hfG (w : Bool) : IsGevreyTwo (F (i, w)) :=
    firstIntegration_isGevreyTwo_const_mul
      (isGevreyTwo_comp_continuousLinearMap (f (i, w)) ⟨hsm _, ⟨Bc, Rc, hBc, hRc, hj _⟩⟩
        ((s i)⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ))) _
  have hPi (w : Bool) (p : ℝ × ℝ) :=
    isGevreyTwo_comp_physicalTorusChartDifference (hfG w) (4 * I * s i)
      (mul_nonneg (by positivity) (hs i).le) (hscale i).2 (fun q hq => hFzero (i,w) q hq) p
  have hplus : ContDiff ℝ ∞ plus := (hPi true (center 0)).1
  have hminus : ContDiff ℝ ∞ minus := (hPi false (center 1)).1
  have hSymbol : physicalDressedDispersion (P i) = fun x => (P i).mu x - plus x - minus x := by
    funext x
    unfold physicalDressedDispersion
    rw [show plus x = _ from hlocal i true _, show minus x = _ from hlocal i false _]
    rfl
  rw [hSymbol]
  change ‖iteratedFDeriv ℝ (n + 2) ((P i).mu - plus - minus) q‖ ≤ _
  rw [iteratedFDeriv_sub_apply (i := n + 2) (x := q) (f := (P i).mu - plus) (g := minus)
    (((hbareSmooth i).sub hplus).contDiffAt.of_le (by simp))
    (hminus.contDiffAt.of_le (by simp)), iteratedFDeriv_sub_apply (i := n + 2)
    (x := q) (f := (P i).mu) (g := plus) ((hbareSmooth i).contDiffAt.of_le (by simp))
    (hplus.contDiffAt.of_le (by simp))]
  have hRc' : Rc / s i ≤ R / s i :=
    div_le_div_of_nonneg_right (le_max_left _ _) (hs i).le
  have hRμ' : Rμ ≤ R / s i := (le_max_right _ _).trans
    ((le_div_iff₀ (hs i)).mpr (mul_le_of_le_one_right (hRc.le.trans (le_max_left _ _)) (hscale i).1))
  let J := (R / s i) ^ n * (Nat.factorial (n + 2) : ℝ) ^ 2
  have hJ : 0 ≤ J := mul_nonneg
    (pow_nonneg (div_nonneg (hRc.le.trans (le_max_left _ _)) (hs i).le) _) (sq_nonneg _)
  have hbound (w : Bool) (p : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ (n + 2) (fun x => F (i, w) (physicalTorusChartDifference x p)) q‖ ≤
        Bc * Rc ^ 2 * J := by
    refine coefficientRg_periodizedCorrection_deriv_le (mul_nonneg (by positivity) (hs i).le) (hscale i).2
      (fun x hx => hFzero (i,w) x hx) p (n + 2) (mul_nonneg (by positivity) hJ)
      (fun x => (hFjet (i,w) n x).trans ?_) q
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hRc.le (hs i).le) hRc' n) (sq_nonneg _)) (by positivity)
  calc
    _ ≤ ‖iteratedFDeriv ℝ (n + 2) (P i).mu q‖ +
         ‖iteratedFDeriv ℝ (n + 2) plus q‖ + ‖iteratedFDeriv ℝ (n + 2) minus q‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ Bμ * Rμ ^ 2 * J + Bc * Rc ^ 2 * J + Bc * Rc ^ 2 * J := by
      refine add_le_add (add_le_add ((hbare i _ q).trans ?_) (hbound true (center 0))) (hbound false (center 1))
      rw [pow_add]
      dsimp [J]
      calc
        _ = Bμ * Rμ ^ 2 * (Rμ ^ n * (Nat.factorial (n + 2) : ℝ) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hRμ.le hRμ' n) (sq_nonneg _)) (by positivity)
    _ = _ := by dsimp [J, s]; ring

end TiltedIsing.Impl.RG
