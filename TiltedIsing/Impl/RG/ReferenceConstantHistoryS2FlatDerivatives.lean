-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2CanonicalRestriction
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
public import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrescribedAnalytic
import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceCommonSlope
import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2PrefixScaling
import TiltedIsing.Impl.RG.ReferencePlanarActualSourceShell
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! # Uniform real flat-beta derivatives from the canonical complex recursion -/

public section

namespace TiltedIsing.Impl.RG

open Filter Metric
open scoped ENNReal Topology

/-- Cauchy's estimate for the second real derivative of a real-part
restriction. The surrounding complex circle is inside the common analytic
disc, and its radius stays fixed across the readouts (§5.4.2 [`sec:critical-flow`]). -/
private theorem realFlat_secondDerivative_of_complexDisc
    (f : ℝ → ℝ) (g : ℂ → ℂ) {r B : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ g (ball 0 (4 * r)))
    (hb : ∀ z, ‖z‖ ≤ 3 * r → ‖g z‖ ≤ B * (3 * r) ^ 2)
    (hf : ∀ t : ℝ, |t| ≤ 3 * r → f t = (g (t : ℂ)).re)
    (s : ℝ) (hs : |s| ≤ 2 * r) :
    DifferentiableAt ℝ f s ∧ DifferentiableAt ℝ (deriv f) s ∧
      |deriv (deriv f) s| ≤ 18 * B := by
  have hnear {t : ℝ} (ht : |t| < 3 * r) : ∀ᶠ u : ℝ in 𝓝 t, |u| < 3 * r :=
    (isOpen_lt (continuous_abs : Continuous fun x : ℝ => |x|)
      (continuous_const (y := 3 * r))).mem_nhds (show t ∈ {x : ℝ | |x| < 3 * r} from ht)
  have hlocal {t : ℝ} (ht : |t| < 3 * r) : AnalyticAt ℂ g (t : ℂ) := by
    apply ha
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hfirst {t : ℝ} (ht : |t| < 3 * r) : HasDerivAt f (deriv g (t : ℂ)).re t := by
    refine (hlocal ht).differentiableAt.hasDerivAt.real_of_complex.congr_of_eventuallyEq ?_
    filter_upwards [hnear ht] with u hu using hf u hu.le
  have hs' : |s| < 3 * r := by linarith
  have hsecond : HasDerivAt (deriv f) (deriv (deriv g) (s : ℂ)).re s := by
    refine (hlocal hs').deriv.differentiableAt.hasDerivAt.real_of_complex.congr_of_eventuallyEq ?_
    filter_upwards [hnear hs'] with u hu using (hfirst hu).deriv
  have hn (z : ℂ) (hz : dist z (s : ℂ) ≤ r) : ‖z‖ ≤ 3 * r := by
    calc
      ‖z‖ ≤ ‖z - (s : ℂ)‖ + ‖(s : ℂ)‖ := by simpa only [add_comm] using (norm_le_insert' z (s : ℂ))
      _ ≤ 3 * r := by rw [← dist_eq_norm, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hc : DiffContOnCl ℂ g (ball (s : ℂ) r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro z hz
    exact (ha z (mem_ball_zero_iff.mpr
      ((hn z (mem_closedBall.mp hz)).trans_lt (by linarith)))).differentiableAt.differentiableWithinAt
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr hc
    (fun z hz => hb z (hn z (mem_sphere.mp hz).le))
  have h2 : ‖deriv (deriv g) (s : ℂ)‖ ≤ 18 * B := by
    have he : (2 : ℕ).factorial * (B * (3 * r) ^ 2) / r ^ 2 = 18 * B := by
      norm_num
      field_simp [hr.ne']
      ring
    rw [he] at h
    simpa only [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_zero] using h
  refine ⟨(hfirst hs').differentiableAt, hsecond.differentiableAt, ?_⟩
  rw [hsecond.deriv]
  exact (Complex.abs_re_le_norm _).trans h2

/-- A single disc witnesses the regularity needed in the S2 flat-beta
difference estimate for every shell and every chart with the same shell
bounds and lower kinetic bound (the proof of Lemma 5.22 [`lem:reference-history-derivatives`]). -/
theorem normalizedPureReferenceBeta_flat_secondDerivative_of_shellBounds
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m : ℝ} (hm : 0 < m) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧
      ∀ (D : AdaptedInfraredCutoffData),
        m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
        (∀ (z : ℕ → ℂ) k, ‖z k‖ ≤ 1 / 96 →
          SourceRGShellBounds D k C.κ C.c₁ C.cΓ (criticalComplexShells D z true k)) →
        ∀ (j : ℕ) (s : ℝ), |s| ≤ 2 * r →
          let f := fun t => normalizedPureReferenceBeta D (fun _ => t) j
          DifferentiableAt ℝ f s ∧ DifferentiableAt ℝ (deriv f) s ∧
            |deriv (deriv f) s| ≤ M := by
  have hb : (0 : ℝ) < 1 / 96 := by norm_num
  obtain ⟨rA, hrA, hA⟩ :=
    coefficientRgComplexReferencePrefixes_analytic_of_shellControl C bounds hm hb le_rfl
  obtain ⟨rZ, _, hrZ, _, hZ⟩ :=
    coefficientRgReferenceScalarHistory_le_of_shellControl C bounds hm hb le_rfl
  obtain ⟨rB, B, hrB, hB, hbound⟩ :=
    coefficientRgPrescribedReferenceBeta_le_of_shellControl C bounds hm
  obtain ⟨rS, hrS, hS⟩ := coefficientRgComplexReferenceReadout_uniform_of_shellBounds C bounds hm
  let r := min rA (min rZ (min rB rS)) / 4
  have hr : 0 < r := div_pos (lt_min hrA (lt_min hrZ (lt_min hrB hrS))) (by norm_num)
  have hr₄ : 4 * r = min rA (min rZ (min rB rS)) := by dsimp only [r]; ring
  have hrA' : r ≤ rA := by linarith [hr₄.le.trans (min_le_left rA _)]
  have hrZ' : 3 * r ≤ rZ := by
    linarith [hr₄.le.trans ((min_le_right rA _).trans (min_le_left rZ _))]
  have hrB' : 3 * r ≤ rB := by
    linarith [hr₄.le.trans ((min_le_right rA _).trans
      ((min_le_right rZ _).trans (min_le_left rB rS)))]
  have hrS' : 3 * r ≤ rS := by
    linarith [hr₄.le.trans ((min_le_right rA _).trans
      ((min_le_right rZ _).trans (min_le_right rB rS)))]
  refine ⟨r, 18 * B, hr, by positivity, ?_⟩
  intro D hlin hShell j s hs f
  let diag : ℂ →L[ℂ] (Fin (j + 1) → ℂ) :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ
  let g (z : ℂ) := coefficientRgComplexReferencePrefixBeta D j (diag z)
  let l (z : ℂ) := criticalExtendComplexPrefix (diag z)
  have hl (z : ℂ) (hz : ‖z‖ ≤ 3 * r) (k : ℕ) : ‖l z k‖ ≤ 3 * r := by
    by_cases hk : k < j + 1
    · simpa [l, diag, criticalExtendComplexPrefix, hk] using hz
    · simp [l, criticalExtendComplexPrefix, hk, hr.le]
  have ht (u : ℂ) (hu : ‖u‖ ≤ 1 / 96) (k : ℕ) :=
    (hShell (fun _ => u) k hu).1.2
  have hz₀ (z : ℂ) (hz : ‖z‖ ≤ 3 * r) (k : ℕ) :
      ‖criticalComplexScalarHistory D (l z) k‖ < 1 / 96 :=
    (hZ D (l z) (3 * r) (by positivity) hrZ' hlin (hl z hz) ht k).2
  have hg : AnalyticOnNhd ℂ g (ball 0 (4 * r)) := by
    intro z hz
    apply (hA D r hr hrA' hlin ht j (diag z) ?_).comp
    · exact diag.analyticAt z
    · rw [mem_ball_zero_iff] at hz ⊢
      have h : ‖diag z‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        (fun _ => le_rfl)
      exact h.trans_lt hz
  have hgb (u : ℂ) (hu : ‖u‖ ≤ 3 * r) : ‖g u‖ ≤ B * (3 * r) ^ 2 := by
    let Z := criticalComplexScalarHistory D (l u)
    exact (hbound D (l u) Z j (3 * r) (by positivity) hrB' hlin
      (fun k _ => hl u hu k) (fun k _ => (hz₀ u hu k).le)
      (fun k _ => (hShell Z k (hz₀ u hu k).le).1.2)).2
  have hreal (t : ℝ) (ht : |t| ≤ 3 * r) : f t = (g (t : ℂ)).re := by
    let v : Fin (j + 1) → ℝ := fun _ => t
    let L : ℕ → ℂ := fun k => (criticalExtendPrefix v k : ℂ)
    have he : L = l (t : ℂ) := by
      funext k
      by_cases hk : k < j + 1
      · simp only [L, l, v, diag, criticalExtendPrefix, criticalExtendComplexPrefix,
          dite_eq_left hk, ContinuousLinearMap.pi_apply, ContinuousLinearMap.id_apply]
      · simp only [L, l, criticalExtendPrefix, criticalExtendComplexPrefix, dite_eq_right hk,
          Complex.ofReal_zero]
    have ht' : ‖(t : ℂ)‖ ≤ 3 * r := by simpa only [Complex.norm_real, Real.norm_eq_abs] using ht
    have hsl := (hS D (criticalComplexPureHistory L) (3 * r) (by positivity) hrS' hlin
      (fun k => by rw [show (criticalComplexPureHistory L).lambda = L from rfl, he]; exact hl _ ht' k)
      hShell).reference_slope
    have hζ (k : ℕ) : 1 + criticalComplexScalarHistory D L (k + 1) ≠ 0 := by
      intro hzero
      have hn := hz₀ (t : ℂ) ht' (k + 1)
      rw [← he, show criticalComplexScalarHistory D L (k + 1) = -1 by linear_combination hzero,
        norm_neg, norm_one] at hn
      norm_num at hn
    change normalizedPureReferenceBeta D (fun _ => t) j = _
    rw [normalizedPureReferenceBeta_congr_quarticPrefix D j
      (l' := criticalExtendPrefix v) (fun k hk => by
        simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk), v])]
    exact normalizedPureReferenceBeta_eq_re_complexPrefix_of_commonSlope D j v hsl hζ
  exact realFlat_secondDerivative_of_complexDisc f g hr hg hgb hreal s hs

/-- The physical sampled beta has uniformly bounded second real derivatives
on a common interval. The complex shell constants and calculus reserve are
chosen from the given adapted chart (§5.4.2 [`sec:critical-flow`]). -/
theorem normalizedPureReferenceBeta_flat_secondDerivative
    (D : AdaptedInfraredCutoffData) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧
      ∀ (j : ℕ) (s : ℝ), |s| ≤ 2 * r →
        let f := fun t => normalizedPureReferenceBeta D (fun _ => t) j
        DifferentiableAt ℝ f s ∧ DifferentiableAt ℝ (deriv f) s ∧
          |deriv (deriv f) s| ≤ M := by
  let M : ℝ := max 1 ‖D.A.toContinuousLinearMap‖
  let I : ℝ := max 1 ‖D.A.symm.toContinuousLinearMap‖
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, hShell⟩ :=
    coefficientRgComplexReferenceShellBounds_uniform_of_chart (fun _ : Unit => D) D.shell.chi
      D.shell.chi_gevreyTwo (fun _ => rfl) M I D.shell.dStar.val
      (zero_lt_one.trans_le (le_max_left _ _)) (zero_lt_one.trans_le (le_max_left _ _))
      D.shell.dStar.property (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) (fun _ => le_rfl)
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨a, ha, hC⟩ := jetFlow_choose_calculus_constants
  obtain ⟨C, hCκ, hC₁, hCΓ, bounds⟩ := hC ⟨min a κ, lt_min ha hκ⟩ (min_le_left _ _)
    c₁ cΓ hc₁ hcΓ
  have hm : 0 < ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ := by
    apply norm_pos_iff.mpr
    intro hzero
    have he : D.shell.differential 0 (jetMomentumBasis 0) = D.shell.differential 0 0 := by
      rw [map_zero]
      exact hzero
    simpa [jetMomentumBasis] using (D.shell.differential_bijective 0).injective he
  obtain ⟨r, B, hr, hB, h⟩ := normalizedPureReferenceBeta_flat_secondDerivative_of_shellBounds
    C bounds hm
  refine ⟨r, B, hr, hB, h D le_rfl ?_⟩
  intro z k hz
  obtain ⟨⟨hsupp, ⟨T⟩⟩, hsm⟩ := hShell () z k hz
  exact ⟨⟨hsupp, by
    rw [hCκ, hC₁, hCΓ]
    exact referencePlanar_shellControl_mono T (le_of_lt (lt_min ha hκ)) (min_le_right _ _)⟩, hsm⟩

/-- Literal diagnostic. Use S2 to assemble the literal two-history
estimate from the signed comparison and raw residual bounds on the actual
half chart and matching shells (§5.4.2 [`sec:critical-flow`]). -/
theorem sourceCausalCriticalLiteralTwoHistory_of_S2_and_readoutResidual
    (S2 : TiltedIsing.Impl.RG.S2) (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
    (hsource : F.source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w)
    (y : DressedSourceParameter F.s₀.val F.bStar) (D : AdaptedInfraredCutoffData)
    (hchart : S2PhysicalChart F y D)
    (V : JetKernel D.shell.p) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ ε ρ δ A : ℝ, 0 < ε → 2 * ε ≤ ε₀ → 0 ≤ ρ → 0 ≤ δ → 0 ≤ A →
      let d := criticalHalfCutoff D
      let full := criticalMatchingShell d (adaptedInfraredCutoff D 0) false
      let reference := criticalMatchingShell d (adaptedInfraredCutoff D 0) true
      let f := fun j t => normalizedPureReferenceBeta D (fun _ => t) j
      let fRaw := fun j t => sourceCausalReferenceBeta d reference (fun _ => t) j
      let Q : SourceCriticalHistory → ℕ → JetFlowLocalVector := fun H j =>
        (0, 0, (fRaw j (H.lambda j) : ℂ))
      let R := fun H j => jetFlowLocalEncode (sourceCausalCriticalBeta d full reference V H j) - Q H j
      let size := δ + ε * (ρ + infraredScale d.shell 0) + ε ^ 2
      let lip := ε + infraredScale d.shell 0 + δ / ε
      (∀ j t, |t| ≤ ε → fRaw j t = f j t) →
      (∀ H, SourceCriticalHistoryReal H → SourceCriticalHistorySmall H ε ρ →
        ∀ j, criticalFlowHistoryWeight j * ‖R H j‖ ≤ A * size) →
      (∀ H H', SourceCriticalHistoryReal H → SourceCriticalHistoryReal H' →
        SourceCriticalHistorySmall H ε ρ → SourceCriticalHistorySmall H' ε ρ →
        H.lambda 0 = H'.lambda 0 → ∀ j,
        ENNReal.ofReal (criticalFlowHistoryWeight j * ‖R H j - R H' j‖) ≤
          ENNReal.ofReal (A * lip) * sourceCriticalHistoryDistance H H') →
      SourceCausalCriticalLiteralTwoHistory d full reference V ε ρ δ (A + C) := by
  obtain ⟨r, M, hr, hM, hderiv⟩ := normalizedPureReferenceBeta_flat_secondDerivative D
  obtain ⟨ε₀, C, hε₀, hC, h⟩ :=
    sourceCausalCriticalLiteralTwoHistory_of_S2 S2 w F hsource y D hchart M hM V
  refine ⟨min ε₀ (2 * r), C, lt_min hε₀ (by positivity), hC, ?_⟩
  intro ε ρ δ A hε hε₀' hρ hδ hA d full reference f fRaw Q R size lip hread hsize hdiff
  refine h ε ρ δ A hε (hε₀'.trans (min_le_left _ _)) hρ hδ hA
    (fun j s hs => hderiv j s (hs.trans (hε₀'.trans (min_le_right _ _)))) hread hsize hdiff

end TiltedIsing.Impl.RG
