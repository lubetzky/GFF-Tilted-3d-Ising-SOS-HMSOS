-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelCanonicalFlow
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceNormalSeries
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceSpatialBound
import TiltedIsing.Impl.RG.JetKernelOneStepCovariance
import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost
import TiltedIsing.Impl.RG.TruncatedExpectationPhysical
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksOneStepIdentification
import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import TiltedIsing.Impl.RG.JetKernelOneStepWickCanonicalIntegration
import Mathlib.Tactic

/-! # Normal summation of analytic ordinary Wick contractions

Theorem 5.17 [`thm:conditional-renormalized-trees`]; §5.4.2 [`sec:critical-flow`]. Use the circle majorant and pinned tree
estimate from the reference proof with independently varying signed
pairings. The step and its sums are the canonical Gaussian integration.
-/

public section

open Classical Filter Metric
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem physicalReplica_analyticAt {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype V] [LinearOrder V]
    {q : ℕ} (b w : Fin q → V) (C : E → Matrix (Fin q) (Fin q) ℂ) (x : E)
    (hC : ∀ i j, AnalyticAt ℂ (fun u => C u i j) x) :
    AnalyticAt ℂ (fun u => gaussianReplicaConnectedMoment b w (C u)) x := by
  classical
  simp only [gaussianReplicaConnectedMoment, Complex.real_smul, Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro P _
  refine analyticAt_const.mul ?_
  apply Finset.analyticAt_fun_sum
  intro σ _
  refine analyticAt_const.mul ?_
  apply Finset.analyticAt_fun_prod
  intro i _
  by_cases h : P (b (σ i)) (w i)
  · simpa only [gaussianReplicaMatrix, ite_eq_left h] using hC (σ i) i
  · simpa only [gaussianReplicaMatrix, ite_eq_right h] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : ℂ)) x)

/-- The complete spatial summand of the actual canonical Wick
contraction is analytic for analytic local histories and incoming
coefficients and signed shell entries. -/
private theorem physicalCompleteWick_analyticAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (y : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (K : E → (i : Fin s) →
      (Fin (a.words i).length → JetLeg) → (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (g : E → (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ) (x : E)
    (hg : ∀ l m, AnalyticAt ℂ (fun u => g u l m) x)
    (hK : ∀ i l p, AnalyticAt ℂ (fun u => K u i l p) x) :
    let positions (i : Fin (q + q)) := y (Fin.castAdd n i)
    AnalyticAt ℂ (fun u => jetKernelOneStepInputProduct a (K u) y *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance (g u) positions)) x := by
  classical
  intro positions
  let C (u : E) := jetKernelOneStepCovariance (g u) positions
  have hC (i j : Fin q) : AnalyticAt ℂ (fun u => C u i j) x :=
    hg _ _
  have hW (A : Matrix (Fin q) (Fin q) ℂ) :
      renormalizedVertexCumulant a A = a.wickSign * gaussianReplicaConnectedMoment
        a.blackVertex a.whiteVertex A := by
    rw [renormalizedVertexCumulant, a.physical_cumulant id id (renormalizedExternalVectors n) A heven,
      Matrix.submatrix_id_id, renormalizedExternalVectors_monomial, map_smul]
    change (a.wickSign * gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex A) *
      (monomialBasis n).coord (renormalizedExternalMonomial n)
        (monomialBasis n (renormalizedExternalMonomial n)) = _
    simp [Module.Basis.coord_apply]
  simp_rw [hW]
  apply AnalyticAt.mul
  · unfold jetKernelOneStepInputProduct
    exact Finset.analyticAt_fun_prod _ (fun i _ => hK i _ _)
  · exact analyticAt_const.mul (physicalReplica_analyticAt a.blackVertex a.whiteVertex C x hC)

/-- A uniform bound on the absolute internal sum on the circle gives
analyticity of the actual selected contraction on the inner disc.
Both the incoming coefficients and the shell propagator may vary
along the path. The absolute bound is the input to be supplied by
the pinned tree estimate for the chosen datum. -/
private theorem physicalContraction_analytic_of_circle
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (K : ℂ → (i : Fin s) →
      (Fin (a.words i).length → JetLeg) → (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (g : ℂ → (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (c : ℂ) {r B : ℝ} (hr : 0 < r)
    (hg : ∀ u ∈ closedBall c r, ∀ l m, AnalyticAt ℂ (fun t => g t l m) u)
    (hK : ∀ u ∈ closedBall c r, ∀ i l p, AnalyticAt ℂ (fun t => K t i l p) u) :
    (∀ u ∈ sphere c r, ∀ T : Finset (Fin (q + q) → JetLeg × (ℤ × ℤ)),
      ∑ v ∈ T, ‖jetKernelOneStepInputProduct a (K u) (jetKernelOneStepOccurrences v α x) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance (g u) v)‖ ≤ B) →
    AnalyticOnNhd ℂ (fun u => jetKernelOneStepContraction a (g u) (K u) α x) (ball c (r / 2)) := by
  intro habs
  let F (v : Fin (q + q) → JetLeg × (ℤ × ℤ)) (u : ℂ) :=
    jetKernelOneStepInputProduct a (K u) (jetKernelOneStepOccurrences v α x) *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance (g u) v)
  have hF (v : Fin (q + q) → JetLeg × (ℤ × ℤ)) :
      DifferentiableOn ℂ (F v) (closedBall c r) := by
    intro u hu
    have hw := physicalCompleteWick_analyticAt a heven (jetKernelOneStepOccurrences v α x) K g u
      (hg u hu) (hK u hu)
    have hterm : AnalyticAt ℂ (F v) u := by
      simpa only [F, jetKernelOneStepOccurrences, Fin.append_left] using hw
    exact hterm.differentiableAt.differentiableWithinAt
  exact coefficientRgReference_series_analytic_of_circle F c hr hF habs

set_option backward.isDefEq.respectTransparency false in
/-- A selected coefficient of the actual Gaussian step is analytic
along a complex path whose incoming coefficients are analytic. The
absolute internal-position bound follows from the primitive shell
control and incoming chart norms on the surrounding circle. -/
private theorem physicalColorContraction_analytic_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1))
    (K : ℂ → Fin (r + 1) → JetKernel p) (g : ℂ → JetKernelOneStepPairingData p)
    (c : ℂ) {R κ ρ s c₁ cΓ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hs : 0 < s)
    (hg : ∀ u ∈ closedBall c R, ∀ l m, AnalyticAt ℂ (fun t => (g t).value l m) u)
    (hcoeff : ∀ u ∈ closedBall c R, ∀ i a x,
      AnalyticAt ℂ (fun t => (K t i).value (d.family.words i).length a x) u)
    (M : Fin (r + 1) → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hK : ∀ u ∈ sphere c R, ∀ i, (K u i).normAt κ ρ s ≤ ENNReal.ofReal (M i))
    (hS : ∀ u ∈ sphere c R, Nonempty (JetKernelTreeShellControl (g u) κ s c₁ cΓ))
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    AnalyticOnNhd ℂ
      (fun u => (JetKernel.oneStepColorContraction (g u) (r + 1) d (K u)).value d.external α x)
      (ball c (R / 2)) := by
  let F (u : ℂ) := jetKernelOneStepMaskedInput d.family d.mask (K u)
  let heven := fun i => (d.length i).symm ▸ d.even i
  let pin : Fin d.external := ⟨0, by have hh := d.nonconstant; change 2 ≤ d.external at hh; omega⟩
  have hKanalytic (u : ℂ) (hu : u ∈ closedBall c R) (i : Fin (r + 1)) (a y) :
      AnalyticAt ℂ (fun t => F t i a y) u := by
    unfold F jetKernelOneStepMaskedInput
    split_ifs
    · exact hcoeff u hu i a y
    · exact analyticAt_const
  have hpinned (a : Fin d.external → JetLeg) (y : Fin d.external → ℤ × ℤ)
      (hy : y pin = 0) :
      AnalyticOnNhd ℂ (fun u => jetKernelOneStepContraction d.family (g u).value (F u) a y)
        (ball c (R / 2)) := by
    obtain ⟨B, hB⟩ :=
      coefficientRgReferenceWick_sum_le_of_shellControl d κ ρ s c₁ cΓ hρ hs a y hy M hM
    exact physicalContraction_analytic_of_circle d.family heven a y F (fun u => (g u).value) c
      (B := B) hR hg hKanalytic (fun u hu T => hB (g u) (hS u hu).some (K u) (hK u hu) T)
  have hraw (a : Fin d.external → JetLeg) (y : Fin d.external → ℤ × ℤ) :
      AnalyticOnNhd ℂ (fun u => jetKernelOneStepContraction d.family (g u).value (F u) a y)
        (ball c (R / 2)) := by
    let t := y pin
    let y₀ : Fin d.external → ℤ × ℤ := fun i => y i - t
    have heq (u : ℂ) :
        jetKernelOneStepContraction d.family (g u).value (F u) a y =
          jetKernelOneStepContraction d.family (g u).value (F u) a y₀ *
            renormalizedLatticeCharacter (jetWordMomentum p a) t := by
      have ht := jetKernelOneStepContraction_translate d.family heven (g u).value t
        (fun l => renormalizedLatticeCharacter
          (infraredSignedMomentum l.1 (p (infraredLabelFlavor l.1))) t)
        ((g u).translate t)
        ((g u).phase t)
        (F u) (fun i b v => by
          simpa only [jetWordMomentum, renormalizedLatticeCharacter_sum] using
            jetKernelOneStepMaskedInput_translate d.family d.mask (K u) i b v t)
        a y₀
      simpa only [y₀, sub_add_cancel, jetWordMomentum, renormalizedLatticeCharacter_sum] using! ht
    intro u hu
    rw [funext heq]
    exact (hpinned a y₀ (sub_self t) u hu).mul analyticAt_const
  intro u hu
  simp only [JetKernel.oneStepColorContraction_value, jetKernelOneStepAlternatingContraction,
    jetKernelOneStepAlternating, jetKernelOneStepNormalizedContraction]
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_sum
  intro π _
  exact analyticAt_const.mul (analyticAt_const.mul (hraw (α ∘ π) (x ∘ π) u hu))

private theorem physicalCoefficient_weight_inv_nonneg
    (Q : JetKernelTreeNormParameters) (n : ℕ)
    (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
    0 ≤ (jetKernelTreeFullCoefficientWeight Q n a x)⁻¹ := by
  apply inv_nonneg.mpr
  unfold jetKernelTreeFullCoefficientWeight
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (pow_nonneg Q.rho_pos.le _) (Real.rpow_nonneg Q.scale_pos.le _))
      (inv_nonneg.mpr (Nat.cast_nonneg _)))
    (mul_nonneg (pow_nonneg Q.scale_pos.le _) (Real.exp_pos _).le)

private theorem physicalCoefficient_finset_sum_le
    {p : Fin 2 → ℝ × ℝ} {I : Type*}
    (Q : JetKernelTreeNormParameters) (K : I → JetKernel p)
    {u : I → ℝ} (hu : Summable u) (hun : ∀ i, 0 ≤ u i)
    (hK : ∀ i, (K i).normAt Q.κ Q.ρ Q.s ≤ ENNReal.ofReal (u i))
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ)
    (T : Finset I) :
    ∑ i ∈ T, ‖(K i).value (n + 2) a x‖ ≤
      (jetKernelTreeFullCoefficientWeight Q n a x)⁻¹ * ∑' i, u i := by
  let w := (jetKernelTreeFullCoefficientWeight Q n a x)⁻¹
  have hw : 0 ≤ w := physicalCoefficient_weight_inv_nonneg Q n a x
  have hi (i : I) : ‖(K i).value (n + 2) a x‖ ≤ w * u i := by
    let F : JetKernelTreeFullSpace p Q := ⟨K i, (hK i).trans_lt ENNReal.ofReal_lt_top⟩
    refine (jetKernelTreeFullSpace_coefficient_bound Q n a x F).trans (mul_le_mul_of_nonneg_left ?_ hw)
    change ((K i).normAt Q.κ Q.ρ Q.s).toReal ≤ u i
    simpa only [ENNReal.toReal_ofReal (hun i)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK i)
  calc
    _ ≤ ∑ i ∈ T, w * u i := Finset.sum_le_sum (fun i _ => hi i)
    _ = w * ∑ i ∈ T, u i := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hu.sum_le_tsum _ (fun i _ => hun i)) hw

set_option backward.isDefEq.respectTransparency false in
/-- The actual unrescaled canonical integration has analytic
coefficients on the incoming scalar disc, uniformly as a domain over
the output degree and positions. Inputs may vary along with the
ordinary shell. -/
theorem coefficientRgPhysicalIntegration_coeff_analytic_of_shellControl
    {p : Fin 2 → ℝ × ℝ} (k : ℕ) (V : ℂ → JetKernel p)
    (g : ℂ → JetKernelOneStepPairingData p) (c : ℂ) {R κ ρ s c₁ cΓ M : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hM : 0 ≤ M) (hreserve : 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hsmall : (c₁ / cΓ) * M ≤ 1)
    (hgAnalytic : ∀ u ∈ ball c R, ∀ l m, AnalyticAt ℂ (fun t => (g t).value l m) u)
    (hcoeff : ∀ u ∈ ball c R, ∀ n a x, AnalyticAt ℂ (fun t => (V t).value n a x) u)
    (hV : ∀ u ∈ ball c R, (V u).normAt κ ρ s ≤ ENNReal.ofReal M)
    (hS : ∀ u ∈ ball c R, Nonempty (JetKernelTreeShellControl (g u) κ s c₁ cΓ)) :
    let U (u : ℂ) := (jetKernelCanonicalIntegration (fun _ => g u)).integration k (V u)
    (∀ n a x, AnalyticOnNhd ℂ (fun u => (U u).value n a x) (ball c R)) ∧
      ∀ u ∈ ball c R, (U u).normAt κ ρ (s / 2) ≤ ENNReal.ofReal
        (2 * M + (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 * M +
          2 * (c₁ / cΓ) * M ^ 2)) := by
  intro U
  have hlocal (u : ℂ) (hu : u ∈ ball c R) :
      ∃ t > 0, closedBall u t ⊆ ball c R := by
    let t := (R - dist u c) / 2
    have ht : 0 < t := half_pos (sub_pos.mpr (mem_ball.mp hu))
    refine ⟨t, ht, fun v hv => mem_ball.mpr ?_⟩
    have h := dist_triangle v u c
    have hb := mem_closedBall.mp hv
    dsimp only [t] at hb
    linarith [mem_ball.mp hu]
  have hdata {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (n a x) :
      AnalyticOnNhd ℂ (fun u =>
        (JetKernel.oneStepColorContraction (g u) (r + 1) d (fun _ => V u)).value n a x)
        (ball c R) := by
    by_cases hn : n = d.external
    · subst n
      intro u hu
      obtain ⟨t, ht, hu'⟩ := hlocal u hu
      exact physicalColorContraction_analytic_of_shellControl d (fun v _ => V v) g
        u ht hρ hs (fun v hv => hgAnalytic v (hu' hv)) (fun v hv _ => hcoeff v (hu' hv) _)
        (fun _ => M) (fun _ => hM) (fun v hv _ => hV v (hu' (sphere_subset_closedBall hv)))
        (fun v hv => hS v (hu' (sphere_subset_closedBall hv))) a x u (mem_ball_self (half_pos ht))
    · have he (u : ℂ) :
          (JetKernel.oneStepColorContraction (g u) (r + 1) d (fun _ => V u)).value n a x = 0 := by
        unfold JetKernel.oneStepColorContraction JetKernel.oneStepMaskedContraction
        exact dite_eq_right hn
      rw [funext he]
      exact fun _ _ => analyticAt_const
  let I := JetPropagatorMarkOneStepIndex
  let J (u : ℂ) : I → JetKernel p := jetPropagatorMarkOneStepDatum (g u) (g u) (V u) 1 0
  have hg (u : ℂ) : (g u).perturb (g u) 0 = g u := by
    cases g u
    simp [JetKernelOneStepPairingData.perturb]
  have hJ (i : I) (n a x) :
      AnalyticOnNhd ℂ (fun u => (J u i).value n a x) (ball c R) := by
    intro u hu
    rcases i with d | ⟨r, d⟩
    · simpa only [J, jetPropagatorMarkOneStepDatum, jetPropagatorMarkNormalizedDatum,
        hg, JetKernel.normalize, JetKernel.smul, zero_add, Nat.factorial_one, Nat.cast_one, inv_one,
        one_pow, one_mul] using hdata d.datum n a x u hu
    · simp only [J, jetPropagatorMarkOneStepDatum, jetPropagatorMarkNormalizedDatum, hg,
        JetKernel.normalize, JetKernel.smul, inv_one, one_pow, one_mul]
      exact analyticAt_const.mul (hdata d n a x u hu)
  let Q : JetKernelTreeNormParameters := ⟨κ, ρ, s / 2, hρ, half_pos hs⟩
  let B := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 * M +
    2 * (c₁ / cΓ) * M ^ 2
  have hmass (u : ℂ) (hu : u ∈ ball c R) :
      ∃ U : I → ℝ, Summable U ∧ (∀ i, 0 ≤ U i) ∧ (∑' i, U i) ≤ B ∧
        ∀ i, (J u i).normAt Q.κ Q.ρ Q.s ≤ ENNReal.ofReal (U i) := by
    let U := jetPropagatorMarkOneStepEnvelope (V u) κ ρ s c₁ cΓ 1
    have hb := jetPropagatorMarkOneStepEnvelope_summable (V u) κ ρ s c₁ cΓ 0 M 1
      hρ hs hc₁.le hcΓ hM (by norm_num) (by simp) hreserve (hV u hu) hsmall
    let S := (hS u hu).some
    have hfin : (V u).FiniteAt κ ρ s := (hV u hu).trans_lt ENNReal.ofReal_lt_top
    have hpre (i : I) : (J u i).pretrimNorm κ ρ s ≤ ENNReal.ofReal (U i) := by
      rcases i with d | ⟨r, d⟩
      · simpa only [J, U, jetPropagatorMarkOneStepDatum, jetPropagatorMarkNormalizedDatum, hg,
          jetPropagatorMarkOneStepEnvelope] using
          jetPropagatorMarkCanonicalEnvelope_pretrim_bound d.datum (g u) κ ρ s c₁ cΓ 1 S hρ one_ne_zero
            (fun _ => V u) (fun _ => hfin)
      · simpa only [J, U, jetPropagatorMarkOneStepDatum, jetPropagatorMarkNormalizedDatum, hg,
          jetPropagatorMarkOneStepEnvelope] using
          jetPropagatorMarkCanonicalEnvelope_pretrim_bound d (g u) κ ρ s c₁ cΓ 1 S hρ one_ne_zero
            (fun _ => V u) (fun _ => hfin)
    have hn (i : I) : 0 ≤ U i := by
      rcases i with d | ⟨r, d⟩
      · exact jetPropagatorMarkCanonicalEnvelope_nonneg d.datum (fun _ => V u) κ ρ s c₁ cΓ 1 hρ hs hc₁.le hcΓ.le
      · exact jetPropagatorMarkCanonicalEnvelope_nonneg d (fun _ => V u) κ ρ s c₁ cΓ 1 hρ hs hc₁.le hcΓ.le
    exact ⟨U, hb.1, hn, hb.2, fun i =>
      ((J u i).normAt_half_le_pretrimNorm κ ρ s hκ hs.le).trans (hpre i)⟩
  have hfinite (u : ℂ) (hu : u ∈ ball c R) : (∑' i, (J u i).normAt Q.κ Q.ρ Q.s) < ⊤ := by
    obtain ⟨U, hU, hn, _, hm⟩ := hmass u hu
    apply (ENNReal.tsum_le_tsum hm).trans_lt
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hU]
    exact ENNReal.ofReal_lt_top
  have hid (u : ℂ) (hu : u ∈ ball c R) :
      (jetKernelCanonicalIntegration (fun _ => g u)).integration k (V u) =
        (V u).add (JetKernel.tsum (J u)) := by
    have hh := jetPropagatorMarkOneStepDatum_tsum_eq (g u) (g u) (V u) 1 0
      (jetKernelTree_coefficient_summable_all _ Q.κ Q.ρ Q.s Q.rho_pos Q.scale_pos (hfinite u hu))
    apply JetKernel.ext_value
    funext n a x
    have hv := congrArg (fun K : JetKernel p => K.value n a x) hh
    simp only [JetKernelIntegration.betaKernel, hg, JetKernel.normalize,
      inv_one, one_pow, one_mul, JetKernel.add] at hv
    simp only [JetKernelIntegration.integration, JetKernel.add, add_assoc]
    exact congrArg ((V u).value n a x + ·) hv.symm
  constructor
  swap
  · intro u hu
    obtain ⟨E, hE, hn, hB, hm⟩ := hmass u hu
    have hBn : 0 ≤ B := (tsum_nonneg hn).trans hB
    have hJsum : (∑' i, (J u i).normAt Q.κ Q.ρ Q.s) ≤ ENNReal.ofReal B := by
      apply (ENNReal.tsum_le_tsum hm).trans
      rw [← ENNReal.ofReal_tsum_of_nonneg hn hE]
      exact ENNReal.ofReal_le_ofReal hB
    have hcarry := ((V u).normAt_half_le_pretrimNorm κ ρ s hκ hs.le).trans
      (((V u).pretrimNorm_le_twice_normAt κ ρ s hρ hs).trans
        (mul_le_mul_right (hV u hu) 2))
    change (U u).normAt κ ρ (s / 2) ≤ ENNReal.ofReal (2 * M + B)
    change ((jetKernelCanonicalIntegration (fun _ => g u)).integration k (V u)).normAt κ ρ (s / 2) ≤ _
    rw [hid u hu, ENNReal.ofReal_add (by positivity : 0 ≤ 2 * M) hBn]
    refine (JetKernel.add_normAt_le _ _ κ ρ (s / 2) (half_pos hs).le).trans (add_le_add ?_ ?_)
    · simpa only [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat] using! hcarry
    · exact (JetKernel.tsum_normAt_le _ Q.κ Q.ρ Q.s).trans hJsum
  intro n a x u hu
  obtain ⟨t, ht, ht'⟩ := hlocal u hu
  have heq : (fun v => ((V v).add (JetKernel.tsum (J v))).value n a x) =ᶠ[𝓝 u]
      (fun v => ((jetKernelCanonicalIntegration (fun _ => g v)).integration k (V v)).value n a x) := by
    filter_upwards [isOpen_ball.mem_nhds hu] with v hv
    exact congrArg (fun K : JetKernel p => K.value n a x) (hid v hv).symm
  apply AnalyticAt.congr _ heq
  simp only [JetKernel.add, JetKernel.tsum]
  apply (hcoeff u hu n a x).add
  rcases n with _ | _ | n
  · have hzero (v : ℂ) (i : I) : (J v i).value 0 a x = 0 := (J v i).support 0 a (by omega) x
    simpa only [hzero, tsum_zero] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) u)
  · have hzero (v : ℂ) (i : I) : (J v i).value 1 a x = 0 := (J v i).support 1 a (by omega) x
    simpa only [hzero, tsum_zero] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) u)
  · let w := (jetKernelTreeFullCoefficientWeight Q n a x)⁻¹
    have hw : 0 ≤ w := physicalCoefficient_weight_inv_nonneg Q n a x
    apply coefficientRgReference_series_analytic_of_circle (fun i v => (J v i).value (n + 2) a x)
      u (B := w * B) ht _ _ u (mem_ball_self (half_pos ht))
    · intro i v hv
      exact (hJ i (n + 2) a x v (ht' hv)).differentiableAt.differentiableWithinAt
    · intro v hv T
      obtain ⟨U, hU, hn, hB, hm⟩ := hmass v (ht' (sphere_subset_closedBall hv))
      exact (physicalCoefficient_finset_sum_le Q (J v) hU hn hm n a x T).trans
        (mul_le_mul_of_nonneg_left hB hw)

end TiltedIsing.Impl.RG
