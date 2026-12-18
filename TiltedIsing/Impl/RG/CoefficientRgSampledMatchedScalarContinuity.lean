-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2Symmetry
import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceRatios
import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrescribedAnalytic
import Mathlib.Tactic

/-! # Continuous scalar absorption on moving sampled charts -/

public section

namespace TiltedIsing.Impl.RG

open Metric Set

private theorem realScalarStep_eq_prescribed
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℝ) (j : ℕ) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
    R.z (j + 1) = (criticalComplexPrescribedScalar D
      (fun k => (l k : ℂ)) (fun k => (R.z k : ℂ)) j).re := by
  intro R
  have hp (a : ℕ → ℝ) (k : ℕ) (hk : k ≤ j) :
      criticalExtendPrefix (fun i : Fin (j + 1) => a i.val) k = a k := by
    simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
  rw [(R.step j).1]
  change criticalReferenceScalarReadout D j
      (criticalCanonicalReferenceUnrescaled D
        (criticalExtendPrefix (fun i : Fin (j + 1) => l i.val))
        (criticalExtendPrefix (fun i : Fin (j + 1) => R.z i.val)) j) = _
  rw [criticalCanonicalReferenceUnrescaled_congr_prefix D j (hp l) (hp R.z),
    criticalCanonicalReferenceUnrescaled_eq_complex D l R.z R.z_zero j]
  rfl

private theorem prescribedScalar_eq_prefix
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ) :
    criticalComplexPrescribedScalar D l z j =
      criticalComplexPrefixScalar D j (fun i => l i, fun i => z i) := by
  have hp (a : ℕ → ℂ) (k : ℕ) (hk : k ≤ j) :
      criticalExtendComplexPrefix (fun i : Fin (j + 1) => a i.val) k = a k := by
    simp only [criticalExtendComplexPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
  simp only [criticalComplexPrefixScalar, criticalComplexPrescribedScalar]
  rw [criticalComplexCanonicalUnrescaled_congr_prefix D (criticalComplexPureHistory l)
    (JetKernel.zero D.shell.p) true j (fun k hk => (hp z k hk).symm),
    criticalComplexCanonicalUnrescaled_pure_congr_quartics D _ j
      (fun k hk => (hp l k hk).symm)]

/-- The scalar normalization on the moving sampled chart is continuous
at every fixed prefix on a common small activity interval. After
transport to one base chart, the only varying reference input is the
quartic history divided by the determinant ratio. The same absorbed
ratios are retained in that comparison (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgSampledCanonicalNormalization_continuous_of_chart
    {X : Type*} [TopologicalSpace X] (D : X → AdaptedInfraredCutoffData) (x₀ : X)
    (hScale : ∀ x, (D x).shell.dStar = (D x₀).shell.dStar)
    (hProfile : ∀ x, (D x).shell.chi = (D x₀).shell.chi)
    (C : JetFlowConstants) (hC : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {d m : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hL : ∀ x, m ≤ ‖linearDispersion (D x).shell 0 (jetMomentumBasis 0)‖)
    (hShell : ∀ x (z : ℕ → ℂ) k, ‖z k‖ ≤ 1 / 96 →
      SourceRGShellBounds (D x) k C.κ C.c₁ C.cΓ (criticalComplexShells (D x) z true k)) :
    let Δ x := |LinearMap.det (D x).A.toLinearEquiv.toLinearMap| /
      |LinearMap.det (D x₀).A.toLinearEquiv.toLinearMap|
    Continuous Δ → (∀ x, d ≤ Δ x) →
    ∃ r : ℝ, 0 < r ∧ ∀ (l : X → ℕ → ℝ),
      (∀ k, Continuous fun x => l x k) → (∀ x k, |l x k| ≤ r) →
      let R x := criticalCausalNormalization (criticalCanonicalNormalizationJet (D x) (l x))
      (∀ j, Continuous fun x => (R x).z j) ∧
        ∀ j, Continuous fun x => (R x).Z j := by
  intro Δ hΔ hΔlower
  obtain ⟨rA, hrA, hanalytic⟩ :=
    coefficientRgPrescribedReferencePrefixes_analytic_of_shellControl C hC hm
      (by norm_num : (0 : ℝ) < 1 / 96) le_rfl
  obtain ⟨rS, hrS, hscaling⟩ :=
    criticalComplexCanonicalUnrescaled_referenceSymbolScalingAt C.κ_pos C.c₁_pos C.cΓ_pos
  obtain ⟨κ, ρ, rP, hκ, hρ, hrP, hphases⟩ :=
    criticalComplexCanonicalUnrescaled_referenceSymbolPhases C.κ_pos C.c₁_pos C.cΓ_pos
  obtain ⟨rR, B, hrR, hB, hratio⟩ :=
    coefficientRgCanonicalReferenceRatios_of_shellControl D (1 / 96) C.κ C.c₁ C.cΓ m
      (by norm_num) C.κ_pos C.c₁_pos C.cΓ_pos hm hL (by
        intro x z k hz hk
        rw [criticalCanonicalReferencePairing_eq_complex _ z hz k]
        exact (hShell x (fun i => (z i : ℂ)) k
          (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hk)).1.2)
  let e := min rA (min rS rP)
  have he : 0 < e := lt_min hrA (lt_min hrS hrP)
  let r := min (min rR (Real.sqrt ((1 / 192) / B))) (min 1 d * (e / 2))
  have hr : 0 < r := lt_min (lt_min hrR (Real.sqrt_pos.mpr (by positivity)))
    (mul_pos (lt_min zero_lt_one hd) (half_pos he))
  refine ⟨r, hr, ?_⟩
  intro l hl hsmall R
  have hΔpos (x : X) : 0 < Δ x := hd.trans_le (hΔlower x)
  have hBase (x : X) (k : ℕ) : |l x k / Δ x| ≤ e / 2 := by
    rw [abs_div, abs_of_pos (hΔpos x), div_le_iff₀ (hΔpos x)]
    calc
      _ ≤ r := hsmall x k
      _ ≤ min 1 d * (e / 2) := min_le_right _ _
      _ ≤ e / 2 * Δ x := by
        rw [mul_comm (e / 2)]
        exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (hΔlower x)) (half_pos he).le
  have hChart (x : X) (k : ℕ) : |l x k| ≤ e := by
    calc
      _ ≤ r := hsmall x k
      _ ≤ min 1 d * (e / 2) := min_le_right _ _
      _ ≤ 1 * (e / 2) := mul_le_mul_of_nonneg_right (min_le_left _ _) (half_pos he).le
      _ ≤ e := by linarith
  have hRatioBound : B * r ^ 2 ≤ 1 / 192 := by
    have h := pow_le_pow_left₀ hr.le ((min_le_left _ _ : r ≤ _).trans (min_le_right _ _)) 2
    rw [Real.sq_sqrt (by positivity)] at h
    simpa only [mul_comm B (r ^ 2)] using (le_div_iff₀ hB).mp h
  have hzSmall (x : X) (k : ℕ) : |(R x).z k| < 1 / 96 := by
    obtain ⟨hZ, hR⟩ := hratio x (l x) r hr.le
      ((min_le_left _ _ : r ≤ _).trans (min_le_left _ _)) (hsmall x)
    change (∀ i, 0 < (R x).Z i) at hZ
    cases k with
    | zero => rw [(R x).z_zero]; norm_num
    | succ k =>
      have h := hR k
      change |(R x).Z (k + 1) / (R x).Z k - 1| ≤ _ at h
      rw [((R x).step k).2, mul_comm, mul_div_cancel_right₀ _ (hZ k).ne', add_sub_cancel_left] at h
      exact (h.trans hRatioBound).trans_lt (by norm_num)
  have hStep (x : X) (j : ℕ) :
      (R x).z (j + 1) = (criticalComplexPrefixScalar (D x₀) j
        (fun i => (l x i.val / Δ x : ℝ), fun i => ((R x).z i.val : ℂ))).re := by
    let u (k : ℕ) := (l x k / Δ x : ℝ)
    let z (k : ℕ) := ((R x).z k : ℂ)
    let l₀ (k : ℕ) := (u k : ℂ)
    have hl₀ (k : ℕ) : ‖l₀ k‖ ≤ e := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hBase x k).trans (by linarith)
    have hTransport (k : ℕ) : (Δ x : ℂ) * l₀ k = (l x k : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      change Δ x * (l x k / Δ x) = l x k
      field_simp [(hΔpos x).ne']
    have hz (k : ℕ) : ‖z k‖ ≤ 1 / 96 := by
      simpa only [z, Complex.norm_real, Real.norm_eq_abs] using (hzSmall x k).le
    have hS := hscaling (D x) (D x₀) (hScale x) (hProfile x) l₀ z j e he.le
      ((min_le_right _ _ : e ≤ _).trans (min_le_left _ _))
      (fun k _ => hl₀ k)
      (fun k _ => by
        change ‖(Δ x : ℂ) * l₀ k‖ ≤ e
        rw [hTransport, Complex.norm_real, Real.norm_eq_abs]
        exact hChart x k)
      (fun k _ => hz k) (fun k _ => hShell x z k (hz k))
      (fun k _ => hShell x₀ z k (hz k))
    have hPhys := hphases (D x₀) l₀ z j e he.le
      ((min_le_right _ _ : e ≤ _).trans (min_le_right _ _))
      (fun k _ => hl₀ k) (fun k _ => hz k) (fun k _ => hShell x₀ z k (hz k))
    obtain ⟨c, hc⟩ :=
      hPhys.1.referenceCommonSlope_of_symbolPhases hκ hρ hPhys.2.1 hPhys.2.2
    rw [show (fun k => (Δ x : ℂ) * l₀ k) = (fun k => (l x k : ℂ)) from funext hTransport]
      at hS
    change (R x).z (j + 1) =
      (criticalComplexPrefixScalar (D x₀) j (fun i => l₀ i.val, fun i => z i.val)).re
    rw [realScalarStep_eq_prescribed, ← prescribedScalar_eq_prefix]
    exact (hS.readouts_of_baseSlope hκ hρ hPhys.1 c (hc 0)).1
  have hAnalytic (j : ℕ) : ContinuousOn (criticalComplexPrefixScalar (D x₀) j)
      (ball 0 e ×ˢ ball 0 (1 / 96)) :=
    (hanalytic (D x₀) e he (min_le_left _ _) (hL x₀)
      (fun u hu k => (hShell x₀ (fun _ => u) k hu).1.2) j).1.continuousOn
  have hZ (j : ℕ) : Continuous fun x => (R x).z j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero =>
        simpa only [funext fun x => (R x).z_zero] using
          (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
      | succ j =>
        let p (x : X) : (Fin (j + 1) → ℂ) × (Fin (j + 1) → ℂ) :=
          (fun i => (l x i.val / Δ x : ℝ), fun i => ((R x).z i.val : ℂ))
        have hp : Continuous p := (continuous_pi fun i : Fin (j + 1) =>
          Complex.continuous_ofReal.comp ((hl i.val).div hΔ (fun x => (hΔpos x).ne'))).prodMk
          (continuous_pi fun i : Fin (j + 1) => Complex.continuous_ofReal.comp (ih _ i.isLt))
        have hm (x : X) : p x ∈ ball 0 e ×ˢ ball 0 (1 / 96) := by
          refine ⟨mem_ball_zero_iff.mpr ((pi_norm_lt_iff he).mpr fun i => ?_),
            mem_ball_zero_iff.mpr ((pi_norm_lt_iff (by norm_num)).mpr fun i => ?_)⟩
          · simpa only [p, Complex.norm_real, Real.norm_eq_abs] using
              (hBase x i.val).trans_lt (by linarith : e / 2 < e)
          · simpa only [p, Complex.norm_real, Real.norm_eq_abs] using hzSmall x i.val
        exact (Complex.continuous_re.comp ((hAnalytic j).comp_continuous hp hm)).congr
          (fun x => (hStep x j).symm)
  refine ⟨hZ, fun j => ?_⟩
  induction j with
  | zero =>
    simpa only [funext fun x => (R x).Z_zero] using
      (continuous_const : Continuous (fun _ : X => (1 : ℝ)))
  | succ j ih =>
    exact (ih.mul (continuous_const.add (hZ (j + 1)))).congr (fun x => (((R x).step j).2).symm)

/-- On a compact parameter space, the continuous coordinate map and the
first kinetic row give the common positive determinant and slope bounds
needed by the moving normalization (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgSampledCanonicalNormalization_continuous_of_compactChart
    {X : Type*} [TopologicalSpace X] [CompactSpace X] (D : X → AdaptedInfraredCutoffData) (x₀ : X)
    (hScale : ∀ x, (D x).shell.dStar = (D x₀).shell.dStar)
    (hProfile : ∀ x, (D x).shell.chi = (D x₀).shell.chi)
    (hA : Continuous fun x => (D x).A.toContinuousLinearMap)
    (hKinetic : Continuous fun x => linearDispersion (D x).shell 0 (jetMomentumBasis 0))
    (C : JetFlowConstants) (hC : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (hShell : ∀ x (z : ℕ → ℂ) k, ‖z k‖ ≤ 1 / 96 →
      SourceRGShellBounds (D x) k C.κ C.c₁ C.cΓ (criticalComplexShells (D x) z true k)) :
    ∃ r : ℝ, 0 < r ∧ ∀ (l : X → ℕ → ℝ),
      (∀ k, Continuous fun x => l x k) → (∀ x k, |l x k| ≤ r) →
      let R x := criticalCausalNormalization (criticalCanonicalNormalizationJet (D x) (l x))
      (∀ j, Continuous fun x => (R x).z j) ∧
        ∀ j, Continuous fun x => (R x).Z j := by
  let Δ x := |LinearMap.det (D x).A.toLinearEquiv.toLinearMap| /
    |LinearMap.det (D x₀).A.toLinearEquiv.toLinearMap|
  have hΔ : Continuous Δ := ((ContinuousLinearMap.continuous_det.comp hA).abs).div_const _
  have hΔpos (x : X) : 0 < Δ x := div_pos
    (abs_pos.mpr (D x).A.toLinearEquiv.isUnit_det'.ne_zero)
    (abs_pos.mpr (D x₀).A.toLinearEquiv.isUnit_det'.ne_zero)
  have hKineticPos (x : X) : 0 < ‖linearDispersion (D x).shell 0 (jetMomentumBasis 0)‖ := by
    apply norm_pos_iff.mpr
    intro h
    have h' : (D x).shell.differential 0 (jetMomentumBasis 0) = (D x).shell.differential 0 0 :=
      h.trans (map_zero _).symm
    have he := ((D x).shell.differential_bijective 0).1 h'
    simp [jetMomentumBasis] at he
  have hX : (univ : Set X).Nonempty := ⟨x₀, mem_univ _⟩
  obtain ⟨xd, -, hd⟩ := isCompact_univ.exists_isMinOn hX hΔ.continuousOn
  obtain ⟨xm, -, hm⟩ := isCompact_univ.exists_isMinOn hX hKinetic.norm.continuousOn
  exact coefficientRgSampledCanonicalNormalization_continuous_of_chart D x₀ hScale hProfile C hC
    (hΔpos xd) (hKineticPos xm) (fun x => hm (mem_univ x)) hShell
    hΔ (fun x => hd (mem_univ x))

end TiltedIsing.Impl.RG
