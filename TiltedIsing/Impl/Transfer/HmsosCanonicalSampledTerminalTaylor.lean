-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalMixed
public import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalMixed
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalScalar
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalSummability
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic

/-! # Taylor rows of the sampled terminal mixed action -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG Metric Set
open scoped Classical ENNReal FirstSourceGaussianBanach

private theorem sampledTerminal_fderiv_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {x : E} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hf : AnalyticOnNhd ℂ f (closedBall x r)) (hb : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ M / r := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hM hr.le)
  intro v hv
  let g (z : ℂ) := f (x + z • v)
  have hx (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : x + z • v ∈ closedBall x r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one]
    exact mem_closedBall_zero_iff.mp hz
  have hg : DifferentiableOn ℂ g (closedBall 0 r) := by
    intro z hz
    exact ((hf _ (hx z hz)).differentiableAt.comp z
      ((differentiableAt_const x).add (differentiableAt_id.smul_const v))).differentiableWithinAt
  have hg₀ : HasDerivAt g (fderiv ℂ f x v) 0 := by
    have hline : HasDerivAt (fun z : ℂ => x + z • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add x
    have hfx : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by
      simpa only [zero_smul, add_zero] using (hf x (mem_closedBall_self hr.le)).differentiableAt.hasFDerivAt
    exact hfx.comp_hasDerivAt 0 hline
  rw [← hg₀.deriv]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hg.mono closure_ball_subset_closedBall).diffContOnCl
    (fun z hz => hb _ (hx z (sphere_subset_closedBall hz)))

private theorem sampledTerminal_iteratedFDeriv_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {R M : ℝ} (hM : 0 ≤ M)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hb : ∀ x ∈ closedBall (0 : E) R, ‖f x‖ ≤ M)
    {r : ℝ} (hr : 0 < r) (m : ℕ) (x : E) (hx : ‖x‖ + m * r ≤ R) :
    ‖iteratedFDeriv ℂ m f x‖ ≤ M / r ^ m := by
  induction m generalizing x with
  | zero =>
    simpa using hb x (mem_closedBall_zero_iff.mpr (by simpa using hx))
  | succ m ih =>
    have hsmall : closedBall x r ⊆ closedBall 0 R := by
      intro y hy
      apply mem_closedBall_zero_iff.mpr
      have h := norm_le_insert' y x
      have hy' : ‖y - x‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hy
      have hm : 0 ≤ (m : ℝ) * r := by positivity
      push_cast at hx
      linarith
    rw [← norm_fderiv_iteratedFDeriv]
    refine (sampledTerminal_fderiv_le hr (by positivity) ((hf.iteratedFDeriv m).mono hsmall)
      (fun y hy => ih y ?_)).trans_eq (by rw [div_div, pow_succ])
    have hy' : ‖y - x‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hy
    have h := norm_le_insert' y x
    push_cast at hx
    linarith

private theorem sampledTerminal_taylorNorm_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hb : ∀ x ∈ closedBall (0 : E) R, ‖f x‖ ≤ M)
    (m : ℕ) (hm : 0 < m) :
    ((m.factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℂ m f (0 : E)‖ ≤
      M * (Real.exp 1 / R) ^ m := by
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr : 0 < R / (m : ℝ) := div_pos hR hm₀
  have hx : ‖(0 : E)‖ + (m : ℝ) * (R / (m : ℝ)) ≤ R := by
    simp [mul_div_cancel₀, hm₀.ne']
  have h := sampledTerminal_iteratedFDeriv_le hM hf hb hr m 0 hx
  have hfac := Real.pow_div_factorial_le_exp (m : ℝ) hm₀.le m
  have hfac₀ : 0 ≤ (m.factorial : ℝ)⁻¹ := by positivity
  calc
    _ ≤ (m.factorial : ℝ)⁻¹ * (M / (R / (m : ℝ)) ^ m) :=
      mul_le_mul_of_nonneg_left h hfac₀
    _ = (M / R ^ m) * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
      rw [div_pow, div_div_eq_mul_div]
      ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ M / R ^ m) using 1
      rw [show Real.exp (m : ℝ) = (Real.exp 1) ^ m by simp [← Real.exp_nat_mul], div_pow]
      ring

set_option backward.isDefEq.respectTransparency false in
private noncomputable def sampledTerminalLogSeries :
    FormalMultilinearSeries ℂ (Algebra 2) (Algebra 2) :=
  fun n => normalizedLogWeight n • ContinuousMultilinearMap.mkPiAlgebraFin ℂ n (Algebra 2)

set_option backward.isDefEq.respectTransparency false in
private theorem sampledTerminal_log_analytic :
    AnalyticOnNhd ℂ (fun X : Algebra 2 => ∑' n : ℕ, normalizedLogWeight n • X ^ n)
      (ball 0 1) := by
  let algebraNormOne : NormOneClass (Algebra 2) := firstSourceFiniteAlgebra_normOne _
  have hnorm (n : ℕ) : ‖sampledTerminalLogSeries n‖ ≤ 1 := by
    unfold sampledTerminalLogSeries
    rw [norm_smul, ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one]
    exact normalizedLogWeight_norm_le n
  have hp : HasFPowerSeriesOnBall
      (fun X : Algebra 2 => ∑' n : ℕ, normalizedLogWeight n • X ^ n)
      sampledTerminalLogSeries 0 1 := by
    refine ⟨sampledTerminalLogSeries.le_radius_of_bound 1 (r := 1) (by simpa using hnorm),
      zero_lt_one, fun {X} hX => ?_⟩
    have hX' : ‖X‖ < 1 := by
      simpa only [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one] using hX
    have hs : Summable (fun n : ℕ => ‖normalizedLogWeight n • X ^ n‖) := by
      refine (summable_geometric_of_lt_one (norm_nonneg X) hX').of_nonneg_of_le
        (fun _ => norm_nonneg _) fun n => ?_
      rw [norm_smul]
      simpa only [one_mul] using mul_le_mul (normalizedLogWeight_norm_le n)
        (norm_pow_le X n) (norm_nonneg _) zero_le_one
    simpa only [sampledTerminalLogSeries, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
      zero_add] using hs.of_norm.hasSum
  intro X hX
  apply hp.analyticAt_of_mem
  simpa only [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one,
    mem_ball_zero_iff] using hX

set_option backward.isDefEq.respectTransparency false in
private theorem sampledTerminal_log_shift
    (X : Algebra 2) (hX : ‖X‖ ≤ 1 / 2) :
    (∑' n : ℕ, normalizedLogWeight (n + 1) • X ^ (n + 1)) =
      ∑' n : ℕ, normalizedLogWeight n • X ^ n := by
  let algebraNormOne : NormOneClass (Algebra 2) := firstSourceFiniteAlgebra_normOne _
  have hs : Summable (fun n : ℕ => normalizedLogWeight n • X ^ n) := by
    apply Summable.of_norm
    refine (summable_geometric_of_lt_one (norm_nonneg X) (hX.trans_lt (by norm_num))).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => ?_
    rw [norm_smul]
    exact (mul_le_mul (normalizedLogWeight_norm_le n) (norm_pow_le X n)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  simp [normalizedLogWeight]

set_option backward.isDefEq.respectTransparency false in
/-- Analyticity of the physical mixed readout follows from analyticity of
the incoming active shell fields and the same bounded terminal Gaussian
that defines the actual connected coefficients. The open disc is shared
by the source-dependent and zero-source moments. -/
theorem hmsosCanonicalSampledTerminalMixed_analytic_of_active
    (b : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η η₀ : ℝ, 0 < η ∧ 0 < η₀ ∧
      ∀ {T : RGTorusShape} {d m n : ℕ}
        (M : HmsosCanonicalSampledTerminalMoments T d m)
        (e : Fin n ↪ Fin m) (g : Fin m → ℂ),
        n ≤ b → M.covariance = Matrix.diagonal g →
        (∀ i ∉ Set.range e, g i = 0) → (∀ a, ‖g (e a)‖ ≤ B) →
        ∀ (P : (RGTorusEdgeOrbit T → ℂ) → Algebra 2) (Z t : ℂ)
          (E : Finset CoefficientRgEdge) (R : ℝ), 0 < R →
          let Mₜ := M.selectedUnits t
          let src := torusFirstStepProjectSources T E
          let S := (M.toReadouts P).rescale Z (T.scale : ℂ) t
          AnalyticOnNhd ℂ (fun A => Mₜ.activeInteraction e (src A)) (ball 0 R) →
          (∀ A ∈ ball (0 : CoefficientRgFiniteSource E) R,
            ‖M.activeInteraction e (src A)‖ ≤ η₀ ∧ ‖Mₜ.activeInteraction e (src A)‖ ≤ η) →
          AnalyticOnNhd ℂ (S.mixed E) (ball 0 R) := by
  obtain ⟨K, hK, hop⟩ := terminalGaussian_bound_uniform b B hB
  obtain ⟨η₀, hη₀, hsum⟩ := hmsosCanonicalSampledTerminalSummability_of_activeBound b B hB
  have hK₀ := zero_lt_one.trans_le hK
  refine ⟨1 / (4 * K), η₀, by positivity, hη₀, ?_⟩
  intro T d m n M e g hn hdiag hinactive hbound P Z t E R hR Mₜ src S ha hsmall
  let F := firstSourceGaussianContinuous (d := 2) (Matrix.diagonal (g ∘ e))
  let Q : Algebra 2 →L[ℂ] Algebra 2 :=
    (LinearMap.id - (Algebra.linearMap ℂ (Algebra 2)).comp (grassmannScalarPart 2)).toContinuousLinearMap
  let G (A : CoefficientRgFiniteSource E) := Mₜ.activeInteraction e (src A)
  let X (A : CoefficientRgFiniteSource E) := F (NormedSpace.exp (G A)) - 1
  let log (V : Algebra 2) := ∑' j : ℕ, normalizedLogWeight j • V ^ j
  let jointNormOne : NormOneClass (GaussianExternalAlgebra n 2) := firstSourceFiniteAlgebra_normOne _
  let selectedNormOne : NormOneClass (Algebra 2) := firstSourceFiniteAlgebra_normOne _
  have hF : F 1 = 1 := by
    rw [firstSourceGaussianContinuous_apply, ← externalCovarianceFunctional_doubled]
    simp
  have hFbound (V : GaussianExternalAlgebra n 2) : ‖F V‖ ≤ K * ‖V‖ :=
    hop n hn (g ∘ e) hbound V
  have hlog (A : CoefficientRgFiniteSource E) (hA : A ∈ ball 0 R) :
      ‖X A‖ ≤ 1 / 2 ∧
        (∑' j, Mₜ.logCoefficient (src A) j) = log (X A) := by
    unfold X
    rw [sampledTerminal_connectedSum_eq Mₜ e g hdiag hinactive (src A)]
    obtain ⟨hX, hlog⟩ := connectedSum_of_smallMoment F hF hK hFbound (G A) (hsmall A hA).2
    refine ⟨hX, hlog.trans ?_⟩
    exact sampledTerminal_log_shift _ hX
  have hzero : (0 : CoefficientRgFiniteSource E) ∈ ball 0 R := mem_ball_self hR
  have hs₀ := (hsum M e g hn hdiag hinactive hbound (src 0) (hsmall 0 hzero).1).of_norm
  have hsrc : src 0 = 0 := by
    funext x
    simp [src, torusFirstStepProjectSources]
  have heq (A : CoefficientRgFiniteSource E) (hA : A ∈ ball 0 R) :
      S.mixed E A = Q (log (X A) - log (X 0)) := by
    have hsa := (hsum M e g hn hdiag hinactive hbound (src A) (hsmall A hA).1).of_norm
    rw [M.selectedUnits_mixed_of_summable Z t P E A hsa (hsrc ▸ hs₀)]
    let U := ∑' j, Mₜ.logCoefficient (src A) j
    let V := ∑' j, Mₜ.logCoefficient 0 j
    have hU : U = log (X A) := (hlog A hA).2
    have hV : V = log (X 0) := by simpa only [hsrc, V] using (hlog 0 hzero).2
    rw [← hU, ← hV]
    change (U - grassmannScalarPart 2 U • 1 + Mₜ.quadratic) -
      (V - grassmannScalarPart 2 V • 1 + Mₜ.quadratic) =
      U - V - algebraMap ℂ (Algebra 2) (grassmannScalarPart 2 (U - V))
    rw [Algebra.algebraMap_eq_smul_one, map_sub, sub_smul]
    abel
  apply (analyticOnNhd_congr isOpen_ball (fun A hA => (heq A hA).symm)).mp
  intro A hA
  have hexp : AnalyticOnNhd ℂ (fun A => NormedSpace.exp (G A)) (ball 0 R) :=
    fun a ha' => (NormedSpace.exp_analytic (𝕂 := ℂ) (G a)).comp (ha a ha')
  have hX (a) (ha' : a ∈ ball 0 R) : AnalyticAt ℂ X a :=
    ((F.comp_analyticOnNhd hexp) a ha').sub analyticAt_const
  have hout : AnalyticOnNhd ℂ (fun a => log (X a) - log (X 0)) (ball 0 R) := by
    intro a ha'
    have hmem : X a ∈ ball (0 : Algebra 2) 1 :=
      mem_ball_zero_iff.mpr ((hlog a ha').1.trans_lt (by norm_num))
    exact ((sampledTerminal_log_analytic (X a) hmem).comp (hX a ha')).sub analyticAt_const
  exact (Q.comp_analyticOnNhd hout) A hA

set_option backward.isDefEq.respectTransparency false in
/-- The Taylor coefficient of the actual terminal mixed action at one
ordered source tuple. The single source factorial accounts for the
ordered sum, including repeated edges. -/
@[expose] noncomputable def hmsosSampledTerminalTaylorCoefficient
    {E : Finset CoefficientRgEdge} (S : HmsosCanonicalStoppedSourceReadouts)
    {m : ℕ} (e : Fin m → E) : Algebra 2 :=
  ((m.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ m (S.mixed E) 0 (fun i => Pi.single (e i) 1)

set_option backward.isDefEq.respectTransparency false in
/-- At the physical stop, each ordered positive source Taylor tuple has
degree-two and degree-four mass bounded in normalized field units by
`s ^ (1/2 - f/2)`. The incoming sampled shell map supplies the marked
`1/2` bound in the rescaled active fields and its analyticity on the
common disc. The terminal integration preserves this exponent. Only the fixed discarded count, covariance cap and compact
shape and stop bounds enter the prefactor. The Cauchy cost is exponential
in source degree. Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
theorem hmsosCanonicalSampledTerminalTaylorMass_of_activeReserve
    (b : ℕ) (B v hi : ℝ) (hB : 0 ≤ B) (hv : 0 ≤ v) :
    ∃ η η₀ C : ℝ, 0 < η ∧ 0 < η₀ ∧ 0 < C ∧
      ∀ R L : ℝ, 0 < R → 0 ≤ L →
      ∀ {T : RGTorusShape} {d m n : ℕ}
        (M : HmsosCanonicalSampledTerminalMoments T d m)
        (e : Fin n ↪ Fin m) (g : Fin m → ℂ),
        n ≤ b → M.covariance = Matrix.diagonal g →
        (∀ i ∉ Set.range e, g i = 0) → (∀ a, ‖g (e a)‖ ≤ B) →
        ∀ (P : (RGTorusEdgeOrbit T → ℂ) → Algebra 2) (Z t : ℂ)
          (D : InfraredShellData) (E : Finset CoefficientRgEdge),
          let s := infraredScale D (M.J + 1)
          let src := torusFirstStepProjectSources T E
          let Mₜ := M.selectedUnits t
          let S := (M.toReadouts P).rescale Z (T.scale : ℂ) t
          (T.scale : ℝ) * s ≤ hi →
          coefficientRgCanonicalVolume T ≤ v * (T.scale : ℝ) ^ 2 →
          AnalyticOnNhd ℂ (fun A => Mₜ.activeInteraction e (src A)) (ball 0 R) →
          (∀ A ∈ ball (0 : CoefficientRgFiniteSource E) R,
            ‖M.activeInteraction e (src A)‖ ≤ η₀ ∧ ‖Mₜ.activeInteraction e (src A)‖ ≤ η ∧
            ‖Mₜ.activeInteraction e (src A) - Mₜ.activeInteraction e 0‖ ≤ L * s ^ (1 / 2 : ℝ)) →
          ∀ k : ℕ, 0 < k → ∀ edges : Fin k → E, ∀ f ∈ ({2, 4} : Finset ℕ),
            hmsosSampledTerminalDegreeMass T f (hmsosSampledTerminalTaylorCoefficient S edges) ≤
              C * L * (Real.exp 1 / (R / 2)) ^ k * s ^ (1 / 2 - (f : ℝ) / 2) := by
  classical
  obtain ⟨ηa, η₀a, hηa, hη₀a, hanalytic⟩ :=
    hmsosCanonicalSampledTerminalMixed_analytic_of_active b B hB
  obtain ⟨ηb, η₀b, C₀, hηb, hη₀b, hC₀, hbound⟩ :=
    hmsosCanonicalSampledTerminalMixedReadout_of_activeReserve b B v hi hB hv
  let C₁ := sampledTerminalCoordinateBound * C₀
  let F f := (Real.sqrt (v * hi)) ^ f * C₁
  let C := 1 + ∑ f ∈ ({2, 4} : Finset ℕ), F f
  have hF f : 0 ≤ F f := by dsimp only [F, C₁]; positivity [sampledTerminalCoordinateBound_nonneg]
  refine ⟨min ηa ηb, min η₀a η₀b, C, lt_min hηa hηb, lt_min hη₀a hη₀b,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun f _ => hF f), ?_⟩
  intro R L hR hL T d m n M e g hn hdiag hinactive hcov P Z t D E s src Mₜ S
    hstop hvol ha hsmall k hk edges f hf
  have hA0 : (0 : CoefficientRgFiniteSource E) ∈ ball 0 R := mem_ball_self hR
  have hsrc : src 0 = 0 := by
    funext x
    simp [src, torusFirstStepProjectSources]
  have han : AnalyticOnNhd ℂ (S.mixed E) (ball 0 R) :=
    hanalytic M e g hn hdiag hinactive hcov P Z t E R hR ha
      (fun A hA => ⟨(hsmall A hA).1.trans (min_le_left _ _),
        (hsmall A hA).2.1.trans (min_le_left _ _)⟩)
  have hnorm (A : CoefficientRgFiniteSource E) (hA : A ∈ ball 0 R) :
      ‖S.mixed E A‖ ≤ C₀ * L * s ^ (1 / 2 : ℝ) := by
    have h0 := hsmall 0 hA0
    rw [hsrc] at h0
    obtain ⟨hnorm, _, _⟩ := hbound L hL M e g hn hdiag hinactive hcov P Z t D E A hstop hvol
      (h0.1.trans (min_le_right _ _)) ((hsmall A hA).1.trans (min_le_right _ _))
      (h0.2.1.trans (min_le_right _ _)) ((hsmall A hA).2.1.trans (min_le_right _ _))
      (hsmall A hA).2.2
    exact hnorm
  have hsub : closedBall (0 : CoefficientRgFiniteSource E) (R / 2) ⊆ ball 0 R :=
    closedBall_subset_ball (half_lt_self hR)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hcoeff : ‖hmsosSampledTerminalTaylorCoefficient S edges‖ ≤
      (C₀ * L * s ^ (1 / 2 : ℝ)) * (Real.exp 1 / (R / 2)) ^ k := by
    let K := iteratedFDeriv ℂ k (S.mixed E) 0
    have harg (i : Fin k) : ‖(Pi.single (edges i) (1 : ℂ) : CoefficientRgFiniteSource E)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      by_cases h : j = edges i <;> simp [h]
    have heval : ‖K (fun i => Pi.single (edges i) (1 : ℂ))‖ ≤ ‖K‖ := by
      refine (K.le_opNorm _).trans ?_
      exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
        (fun _ _ => norm_nonneg _) (fun i _ => harg i))
    rw [hmsosSampledTerminalTaylorCoefficient, norm_smul, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left heval (by positivity)).trans
      (sampledTerminal_taylorNorm_le (half_pos hR) (by positivity) (han.mono hsub)
        (fun A hA => hnorm A (hsub hA)) k hk)
  have hFle : F f ≤ C :=
    (Finset.single_le_sum (f := F) (fun i _ => hF i) hf).trans (le_add_of_nonneg_left zero_le_one)
  let x := (Real.exp 1 / (R / 2)) ^ k
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  calc
    _ ≤ (Real.sqrt (coefficientRgCanonicalVolume T / (T.scale : ℝ))) ^ f *
        (sampledTerminalCoordinateBound * ‖hmsosSampledTerminalTaylorCoefficient S edges‖) :=
      sampledTerminalDegreeMass_le T f _
    _ ≤ (Real.sqrt (coefficientRgCanonicalVolume T / (T.scale : ℝ))) ^ f *
        ((C₁ * L * x) * s ^ (1 / 2 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (mul_le_mul_of_nonneg_left hcoeff sampledTerminalCoordinateBound_nonneg).trans_eq ?_
      dsimp only [C₁, x]; ring
    _ ≤ (Real.sqrt (v * hi)) ^ f * (C₁ * L * x) * s ^ (1 / 2 - (f : ℝ) / 2) :=
      sampledTerminal_reserve_power (Nat.cast_pos.mpr T.scale.pos) hs hvol hstop hv
        (mul_nonneg (mul_nonneg (mul_nonneg sampledTerminalCoordinateBound_nonneg hC₀.le) hL) hx) f
    _ = F f * L * x * s ^ (1 / 2 - (f : ℝ) / 2) := by dsimp only [F]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFle hL) hx) (by positivity)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the terminal Taylor coefficients on a smaller disc
recovers the full mixed action. Each source order is summed over ordered
physical edge tuples. The test along a complex line stays inside the
analytic disc of the same terminal readout. -/
theorem hmsosSampledTerminalTaylor_hasSum_of_analytic
    {E : Finset CoefficientRgEdge} (S : HmsosCanonicalStoppedSourceReadouts)
    {R : ℝ} (hR : 0 < R)
    (hS : AnalyticOnNhd ℂ (S.mixed E) (ball 0 R))
    (A : CoefficientRgFiniteSource E) (hA : ‖A‖ < R / 2) :
    HasSum (fun m : ℕ => ∑ e : Fin m → E,
      (∏ i, A (e i)) • hmsosSampledTerminalTaylorCoefficient S e) (S.mixed E A) := by
  classical
  let F := S.mixed E
  let u : ℂ →L[ℂ] CoefficientRgFiniteSource E := (ContinuousLinearMap.id ℂ ℂ).smulRight A
  let U := ball (0 : CoefficientRgFiniteSource E) R
  have hu (z : ℂ) : u z = z • A := rfl
  have hU : IsOpen U := isOpen_ball
  have hpre : IsOpen (u ⁻¹' U) := hU.preimage u.continuous
  have hz : u 0 ∈ U := by rw [map_zero]; exact mem_ball_self hR
  have hclosed (z : ℂ) (hz : z ∈ closedBall 0 2) : u z ∈ U := by
    apply mem_ball_zero_iff.mpr
    rw [hu, norm_smul]
    have hzn : ‖z‖ ≤ 2 := mem_closedBall_zero_iff.mp hz
    exact (mul_le_mul_of_nonneg_right hzn (norm_nonneg A)).trans_lt (by linarith)
  have hd : DifferentiableOn ℂ (F ∘ u) (closedBall 0 2) :=
    fun z hz => ((hS _ (hclosed z hz)).differentiableAt.comp z u.differentiableAt).differentiableWithinAt
  have hp := hd.hasFPowerSeriesOnBall (R := 2) (by norm_num)
  have h1 : (1 : ℂ) ∈ eball 0 (2 : ℝ≥0∞) := by norm_num [Metric.mem_eball, edist_dist]
  have hsum := hp.hasSum_iteratedFDeriv h1
  have hderiv (m : ℕ) :
      iteratedFDeriv ℂ m (F ∘ u) (0 : ℂ) (fun _ => 1) =
        iteratedFDeriv ℂ m F (0 : CoefficientRgFiniteSource E) (fun _ => A) := by
    have hSmooth : ContDiffOn ℂ (m : WithTop ℕ∞) F U :=
      hS.analyticOn.contDiffOn hU.uniqueDiffOn
    have h := u.iteratedFDerivWithin_comp_right hSmooth hU.uniqueDiffOn hpre.uniqueDiffOn hz le_rfl
    rw [iteratedFDerivWithin_of_isOpen m hpre hz, iteratedFDerivWithin_of_isOpen m hU hz, map_zero] at h
    rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp only [hu, one_smul]
  have hrepr : ∑ e : E, A e • Pi.single e (1 : ℂ) = A := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  have horder (m : ℕ) :
      (∑ e : Fin m → E, (∏ i, A (e i)) • hmsosSampledTerminalTaylorCoefficient S e) =
        ((m.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ m F 0 (fun _ => A) := by
    let K := iteratedFDeriv ℂ m F 0
    have hK : K (fun _ => A) = ∑ e : Fin m → E, (∏ i, A (e i)) •
        K (fun i => Pi.single (e i) 1) := by
      conv_lhs => rw [← hrepr]
      have he := K.toMultilinearMap.map_sum
        (fun (_ : Fin m) (e : E) => A e • Pi.single e (1 : ℂ))
      refine he.trans (Finset.sum_congr rfl fun e _ => ?_)
      exact K.toMultilinearMap.map_smul_univ (fun i => A (e i)) (fun i => Pi.single (e i) 1)
    change _ = _ • K (fun _ => A)
    rw [hK, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  simpa only [horder, hderiv, zero_add, Function.comp_apply, hu, one_smul] using hsum

end TiltedIsing.Impl.Transfer

end
