-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedComparisonGate
public import TiltedIsing.Impl.Reference.GMT17PrintedFunctionalChecks
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceReadoutBound
public import TiltedIsing.Impl.Reference.GMT17NativeChartNormalization
public import TiltedIsing.Impl.Reference.GMT17NativeChartPhysicalEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedEndpoint
public import TiltedIsing.Impl.RG.JetKernelTreeNormedCharts
import TiltedIsing.Impl.Reference.GMT17NativeChartEndpointAdmission
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopReadoutLimits
import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalRealChart
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedEndpointFlow
import Mathlib.Tactic

/-! # The fixed-ratio comparison at the top shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG Filter
open scoped Topology

private theorem topNormalized_bound {f : ℝ → ℂ} {c : ℂ}
    (h : Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 c)) :
    ∀ᶠ a in 𝓝[≠] (0 : ℝ), ‖f a‖ ≤ 1 + ‖c‖ := by
  filter_upwards [h.eventually (Metric.ball_mem_nhds c (by norm_num : (0 : ℝ) < 1))] with a ha
  have hh : ‖f a - c‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using ha
  calc
    ‖f a‖ ≤ ‖f a - c‖ + ‖c‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f a - c) c
    _ ≤ _ := add_le_add hh.le le_rfl

/-- Uniform small-bare bounds for the two actual printed top readouts.
The quartic bound removes the propagated bare term in native units. -/
theorem printedFixedRatioTop_native :
    ∃ r A B : ℝ, 0 < r ∧ 0 < A ∧ 0 < B ∧
      ∀ (a : ℝ), |a| < r → ∀ (U : Action 1) (ell z : ℝ),
        Functional.Step a 0 (fun _ => (bareCoordinate a, 0)) U → Jets 1 U ell z →
        |z| ≤ A * |bareCoordinate a| ∧ |ell - bareCoordinate a| ≤ B * |bareCoordinate a|^2 := by
  obtain ⟨d, hd, hjet⟩ := Functional.printed_top_jets
  have hv : Continuous (fun a : ℝ => |bareCoordinate a|) := by unfold bareCoordinate; fun_prop
  have hsmall : ∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ), |bareCoordinate a| < d :=
    (hv.continuousAt.eventually_lt continuousAt_const
      (show |bareCoordinate 0| < d by simpa [bareCoordinate] using hd)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hnear⟩ := Metric.mem_nhdsWithin_iff.mp
    (hsmall.and ((topNormalized_bound planeTopNormalizedRatio_tendsto).and
      (topNormalized_bound planeTopNormalizedEll_tendsto)))
  let A := 1 + ‖planeTopLinearRatioCoeff‖
  let B := 1 + ‖planeTopQuadraticEllCoeff‖
  refine ⟨r, A, B, hr, by dsimp [A]; positivity, by dsimp [B]; positivity, ?_⟩
  intro a ha U ell z hStep hJets
  by_cases hzero : a = 0
  · subst a
    have hRel : Step 0 0 (fun _ => (bareCoordinate 0, 0)) (fun _ _ => 0) := by
      intro d q
      exact ⟨fun _ => 0, fun τ => by
        simpa [bareCoordinate] using TreeValue.zero 0 d τ q, hasSum_zero⟩
    have hU : U = fun _ _ => 0 :=
      hStep.unique ((Functional.step_iff_relational (fun _ => by norm_num)).mpr hRel)
    subst U
    obtain ⟨he, hz⟩ := hJets.unique (jets_zero 1)
    simp [he, hz, bareCoordinate]
  have hum : a ∈ Metric.ball (0 : ℝ) r ∩ {0}ᶜ :=
    ⟨by simpa [Real.dist_eq] using ha, hzero⟩
  obtain ⟨hd', hratio, hquartic⟩ := hnear hum
  obtain ⟨hE, hZ⟩ := hjet a hd'.le hStep hJets
  have hvne : (bareCoordinate a : ℂ) ≠ 0 := by
    intro h
    have hv₀ : bareCoordinate a = 0 := Complex.ofReal_injective h
    have he := (mul_eq_zero.mp hv₀).resolve_left (by norm_num)
    exact hzero (Real.exp_injective ((sub_eq_zero.mp he).trans Real.exp_zero.symm))
  have hz : ‖(z : ℂ)‖ ≤ A * ‖(bareCoordinate a : ℂ)‖ := by
    rw [hZ, ← div_mul_cancel₀ (planeRatio (planeFastContribution 0 (planeBare a))) hvne, norm_mul]
    exact mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
  have he : ‖(ell : ℂ) - (bareCoordinate a : ℂ)‖ ≤ B * ‖(bareCoordinate a : ℂ)‖^2 := by
    rw [hE, add_sub_cancel_left, ← div_mul_cancel₀ (planeEll (planeFastContribution 0 (planeBare a)))
      (pow_ne_zero 2 hvne), norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right hquartic (sq_nonneg _)
  exact ⟨by simpa only [Complex.norm_real, Real.norm_eq_abs] using hz,
    by simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using he⟩

/-- With both incoming ratios zero, the actual top Taylor scalar and
raw quartic differ from the corresponding printed jets by at most
`A * e` and `Q * e^2`, in per-site units. The common Taylor
shell and slope reserves suffice to choose the bounds before the chart. -/
theorem printedFixedRatioTop_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m : ℝ} (hm : 0 < m) :
    ∃ r R A Q : ℝ, 0 < r ∧ 0 < R ∧ 0 < A ∧ 0 < Q ∧
      ∀ (D : AdaptedInfraredCutoffData),
        m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
        Nonempty (JetKernelTreeShellControl (criticalCanonicalReferencePairing D (fun _ => 0) 0)
          C.κ (infraredScale D.shell 0) C.c₁ C.cΓ) →
        ∀ (a : ℝ), |a| < r → ∀ (u : ℕ → ℝ) (e : ℝ), 0 ≤ e → e ≤ R →
          bareCoordinate a = 4 * u 0 → |u 0| ≤ e →
          ∀ (U : Action 1) (ell z : ℝ),
            Functional.Step a 0 (fun _ => (bareCoordinate a, 0)) U → Jets 1 U ell z →
            ‖criticalComplexPrescribedScalar D (fun k => (u k : ℂ)) (fun _ => 0) 0 - (z : ℂ)‖ ≤
              A * e ∧
            ‖canonicalReferenceRawQuartic D u (fun _ => 0) 0 - (ell : ℂ) / 4‖ ≤ Q * e^2 := by
  obtain ⟨r, A, B, hr, hA, hB, hNative⟩ := printedFixedRatioTop_native
  obtain ⟨K, hK, hTaylor⟩ := coefficientRgPrescribedReferenceReadouts_le_of_shellControl C bounds
  refine ⟨r, min C.ε₀ 1, K / m + 4 * A, K + 4 * B, hr,
    lt_min C.epsilon_pos one_pos, by positivity, by positivity, ?_⟩
  intro D hlin hShell a ha u e he her hu hv V ell z hStep hJets
  have hvc : ‖(u 0 : ℂ)‖ ≤ e := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hv
  let g := fun _ : ℕ => (0 : ℝ)
  let w := fun k => (u k : ℂ)
  have hShell' (k : ℕ) (hk : k ≤ 0) : Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D (fun _ => 0) true k))
      C.κ (infraredScale D.shell k) C.c₁ C.cΓ) := by
    have hz : g 0 = 0 := rfl
    have hcast : (fun k => (g k : ℂ)) = fun _ => 0 := by simp [g]
    obtain rfl := Nat.eq_zero_of_le_zero hk
    rw [← hcast, ← criticalCanonicalReferencePairing_eq_complex D g hz]
    exact hShell
  obtain ⟨hS, hQ⟩ := hTaylor D w (fun _ => 0) 0 e he (her.trans (min_le_left _ _))
    (fun k hk => by simpa only [w, Nat.eq_zero_of_le_zero hk] using hvc)
    (fun _ _ => by norm_num) hShell'
  obtain ⟨hZ, hEll⟩ := hNative a ha V ell z hStep hJets
  have hbare : |bareCoordinate a| ≤ 4 * e := by
    rw [hu, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    gcongr
  have hsz : |z| ≤ 4 * A * e :=
    hZ.trans ((mul_le_mul_of_nonneg_left hbare hA.le).trans_eq (by ring))
  have he1 : e ≤ 1 := her.trans (min_le_right _ _)
  have he2 : e^2 ≤ e := by nlinarith [mul_nonneg he (sub_nonneg.mpr he1)]
  have eU := criticalCanonicalReferenceUnrescaled_eq_complex D u g rfl 0
  have hcast : (fun k => (g k : ℂ)) = fun _ => 0 := by simp [g]
  rw [hcast] at eU
  have hT : ‖criticalComplexPrescribedScalar D w (fun _ => 0) 0‖ ≤ K / m * e := by
    refine hS.trans ?_
    calc
      K * e^2 / ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ ≤ K * e^2 / m :=
        div_le_div_of_nonneg_left (by positivity) hm hlin
      _ = K / m * e^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he2 (by positivity)
  have hQT : ‖canonicalReferenceRawQuartic D u g 0 - (u 0 : ℂ)‖ ≤ K * e^2 := by
    simpa only [canonicalReferenceRawQuartic, eU, criticalComplexPrescribedQuartic,
      sourceRGAction_localPart_mk, w] using hQ
  have hQN : ‖(u 0 : ℂ) - (ell : ℂ) / 4‖ ≤ 4 * B * e^2 := by
    have hEq : (u 0 : ℂ) - (ell : ℂ) / 4 =
        -(((ell - bareCoordinate a : ℝ) : ℂ) / 4) := by
      push_cast
      rw [show (bareCoordinate a : ℂ) = 4 * (u 0 : ℂ) from by exact_mod_cast hu]
      ring
    rw [hEq, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
      show ‖(4 : ℂ)‖ = 4 by norm_num]
    exact (div_le_div_of_nonneg_right
      (hEll.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hbare 2) hB.le))
      (by norm_num)).trans_eq (by ring)
  have hsz' : ‖(z : ℂ)‖ ≤ 4 * A * e := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hsz
  exact ⟨(norm_sub_le _ _).trans ((add_le_add hT hsz').trans_eq (by ring)),
    (norm_sub_le_norm_sub_add_norm_sub _ (u 0 : ℂ) _).trans
      ((add_le_add hQT hQN).trans_eq (by ring))⟩

end TiltedIsing.Impl.Reference.GMT17Printed

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The actual checkerboard bare endpoint satisfies the strict joined
input bound required by the prescribed native item-4 theorem. -/
theorem chartTwoStartUnit_bare_joinedAdmission (D : InfraredShellData)
    {κ b E : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b) (hE : 0 < E) :
    ∃ r > 0, ∀ (Q : JetKernelTreeNormParameters), Q.κ ≤ κ → Q.ρ ≤ b →
      Q.s = infraredScale D 0 → ∀ a : ℝ, |a| < r →
      (chartPhysicalBare a).fermiPoint = (chartTwoStartUnitCandidate D).p ∧
      wickJoinedNormAt (chartCellBare a) Q.κ Q.ρ Q.s < ENNReal.ofReal E := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  let δ : ConditionalRGDegreeParameter :=
    ⟨(2 * b)⁻¹, by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hbδ : b ≤ δ.val⁻¹ := by
    change b ≤ ((2 * b)⁻¹)⁻¹
    rw [inv_inv]
    linarith
  obtain ⟨r, A, hr, hA, hBare⟩ := chartPhysicalBare_admitted δ D.dStar (κ / Real.sqrt 2)
    (by positivity)
  have hθ : (⟨Real.sqrt 2 * (κ / Real.sqrt 2), by positivity⟩ : {r : ℝ // 0 < r}) =
      ⟨κ, hκ⟩ := by
    apply Subtype.ext
    dsimp only
    field_simp
  refine ⟨min r (E / A), lt_min hr (div_pos hE hA), ?_⟩
  intro Q hQκ hQρ hQs a ha
  refine ⟨rfl, ?_⟩
  have hm := (hBare a (ha.trans_le (min_le_left _ _))).2.2
  rw [hθ] at hm
  have hv : A * |a| < E := by
    have h := (lt_div_iff₀ hA).mp (ha.trans_le (min_le_right _ _))
    simpa only [mul_comm] using h
  refine (wickJoinedNormAt_mono_rate (chartCellBare a) hQκ Q.ρ Q.s Q.scale_pos.le).trans_lt ?_
  rw [← chartPhysicalBare_toJetKernel, hQs, show infraredScale D 0 = D.dStar.val by simp [infraredScale]]
  exact ((wickJoinedNormAt_toJetKernel_le_endpointNorm (chartPhysicalBare a)
    δ D.dStar ⟨κ, hκ⟩ Q.ρ Q.rho_pos.le (hQρ.trans hbδ)).trans hm).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hE).mpr hv)

end TiltedIsing.Impl.Reference.GMT17Native
