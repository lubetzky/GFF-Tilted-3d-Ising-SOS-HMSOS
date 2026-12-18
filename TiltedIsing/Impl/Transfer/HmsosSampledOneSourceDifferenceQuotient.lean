-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialEnvelope
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceEnvelopeCarry
import TiltedIsing.Impl.RG.JetKernelCanonicalFlow
import TiltedIsing.Impl.RG.JetKernelFlowMajorant
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Differentiation at zero from marked difference bounds -/

public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped Topology ENNReal

/-- Summable linear bounds on the zero-subtracted values justify the
derivative of the signed sum at zero. The ordinary value at zero is
summed separately. The same bound controls the zero-subtracted sum
before differentiation (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSource_tsum_atZero_of_differenceMass
    {I : Type*} {R : ℝ} (hR : 0 < R) (f : I → ℂ → ℂ) (df : I → ℂ) (m : I → ℝ)
    (hm₀ : ∀ i, 0 ≤ m i) (hm : Summable m) (hbase : Summable (fun i => ‖f i 0‖))
    (hvalue : ∀ i t, t ∈ Metric.ball (0 : ℂ) R → ‖f i t - f i 0‖ ≤ m i * ‖t‖)
    (hderiv : ∀ i, HasDerivAt (f i) (df i) 0) :
    HasDerivAt (fun t => ∑' i, f i t) (∑' i, df i) 0 ∧
    ∀ t, t ∈ Metric.ball (0 : ℂ) R →
      (Summable fun i => ‖f i t‖) ∧ ‖(∑' i, f i t) - ∑' i, f i 0‖ ≤ (∑' i, m i) * ‖t‖ := by
  have hdiff (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) R) :
      Summable fun i => ‖f i t - f i 0‖ :=
    (hm.mul_right ‖t‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hvalue i t ht)
  have hfull (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) R) :
      Summable fun i => ‖f i t‖ := by
    refine ((hdiff t ht).add hbase).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
    simpa only [sub_add_cancel] using norm_add_le (f i t - f i 0) (f i 0)
  have hball : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ Metric.ball (0 : ℂ) R :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hR)
  have hbound : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), ∀ i, ‖t⁻¹ • (f i t - f i 0)‖ ≤ m i := by
    filter_upwards [hball] with t ht i
    by_cases h : t = 0
    · simpa [h] using hm₀ i
    · rw [norm_smul, norm_inv]
      calc
        _ ≤ ‖t‖⁻¹ * (m i * ‖t‖) :=
          mul_le_mul_of_nonneg_left (hvalue i t ht) (inv_nonneg.mpr (norm_nonneg _))
        _ = m i := by rw [mul_comm (m i), ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h), one_mul]
  have hlim : Tendsto (fun t : ℂ => ∑' i, t⁻¹ • (f i t - f i 0)) (𝓝[≠] 0) (𝓝 (∑' i, df i)) :=
    tendsto_tsum_of_dominated_convergence hm
      (fun i => by simpa only [zero_add] using (hderiv i).tendsto_slope_zero) hbound
  constructor
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add]
    apply hlim.congr'
    filter_upwards [hball] with t ht
    simp only [smul_eq_mul, tsum_mul_left, (hfull t ht).of_norm.tsum_sub hbase.of_norm]
  · intro t ht
    refine ⟨hfull t ht, ?_⟩
    rw [← (hfull t ht).of_norm.tsum_sub hbase.of_norm, ← tsum_mul_right]
    exact (norm_tsum_le_tsum_norm (hdiff t ht)).trans
      ((hdiff t ht).tsum_le_tsum (fun i => hvalue i t ht) (hm.mul_right ‖t‖))

/-- The weighted value envelope controls the derivative at zero
with the same coefficient majorant. This applies to the physical
source increment, which vanishes at zero (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSource_derivative_summable_of_valueEnvelope
    (G : ℂ → SourceRGRawKernel) {R : ℝ} (hR : 0 < R)
    (w : HmsosSampledSourceCoefficient → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h₀ : G 0 = fun _ _ _ => 0) (hE : HmsosSampledSourceValueEnvelope G R w) :
    Summable fun i => w i * ‖deriv (fun t => G t i.1 i.2.1 i.2.2) 0‖ := by
  obtain ⟨A, hA, hsum, hval⟩ := hE
  refine hsum.of_nonneg_of_le (fun i => mul_nonneg (hw i) (norm_nonneg _)) (fun i => ?_)
  apply mul_le_mul_of_nonneg_left _ (hw i)
  apply norm_deriv_le_of_lip' (hA i)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with t ht
  simpa only [h₀, sub_zero] using hval i t ht

/-- Every fixed coefficient row of the running derivative has finite
absolute anchored mass once the physical source value envelope is
available. This supplies the row summability used by the physical local
readout and the marked representative (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSource_derivative_rows_of_valueEnvelope
    (G : ℂ → SourceRGRawKernel) {R κ ρ s : ℝ} (hR : 0 < R)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (origin : ℤ × ℤ)
    (h₀ : G 0 = fun _ _ _ => 0)
    (hE : HmsosSampledSourceValueEnvelope G R (hmsosSampledSourceDiscWeight κ ρ s origin))
    (n : ℕ) (α : Fin n → JetLeg) :
    let U (x : Fin n → ℤ × ℤ) := deriv (fun t => G t n α x) 0
    Summable (fun x => sourceAnchoredAreaWeight κ s origin x * ‖U x‖) ∧ Summable U := by
  intro U
  have hW (i : HmsosSampledSourceCoefficient) : 0 ≤ hmsosSampledSourceDiscWeight κ ρ s origin i := by
    unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  have h := hmsosSampledSource_derivative_summable_of_valueEnvelope G hR _ hW h₀ hE
  let X := Fin n → ℤ × ℤ
  let e (x : X) : HmsosSampledSourceCoefficient := ⟨n, α, x⟩
  have he : Function.Injective e := fun _ _ h => congrArg Prod.snd (Sigma.mk.inj h).2.eq
  let c := ((ρ * Real.sqrt s) ^ n / (n.factorial : ℝ)) * s ^ jetWordOrder α
  have hc : 0 < c := by unfold c; positivity
  have hsum : Summable (fun x => sourceAnchoredAreaWeight κ s origin x * ‖U x‖) := by
    refine ((h.comp_injective he).div_const c).congr fun x => ?_
    change c * sourceAnchoredAreaWeight κ s origin x * ‖U x‖ / c =
      sourceAnchoredAreaWeight κ s origin x * ‖U x‖
    field_simp
  refine ⟨hsum, Summable.of_norm ?_⟩
  refine (hsum.mul_left (s ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_)
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (norm_nonneg _)
  unfold sourceAnchoredAreaWeight jetPositionWeight
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]
  exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))

/-- The zero-subtracted product keeps one marked increment. The
other slots use a common value bound on the disc, so the nonnegative
majorant has one anchored mark even when several inputs vary
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawWickProduct_difference_norm_le {I : Type*} [DecidableEq I]
    (S : Finset I) (V W : I → ℂ) (A B : I → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hV : ∀ i, ‖V i‖ ≤ B i) (hW : ∀ i, ‖W i‖ ≤ B i)
    (hA : ∀ i, 0 ≤ A i) (hd : ∀ i, ‖V i - W i‖ ≤ A i * t) :
    ‖(∏ i ∈ S, V i) - ∏ i ∈ S, W i‖ ≤
      (∑ i ∈ S, A i * ∏ j ∈ S.erase i, B j) * t := by
  have hB i : 0 ≤ B i := (norm_nonneg (V i)).trans (hV i)
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have he : V i * (∏ j ∈ S, V j) - W i * (∏ j ∈ S, W j) =
        (V i - W i) * (∏ j ∈ S, V j) + W i * ((∏ j ∈ S, V j) - ∏ j ∈ S, W j) := by ring
    have hvprod : ‖∏ j ∈ S, V j‖ ≤ ∏ j ∈ S, B j := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hV j)
    have hnorm := norm_add_le ((V i - W i) * (∏ j ∈ S, V j))
      (W i * ((∏ j ∈ S, V j) - ∏ j ∈ S, W j))
    simp only [norm_mul] at hnorm
    have hf (k : I) (hk : k ∈ S) :
        A k * (∏ j ∈ (insert i S).erase k, B j) =
          B i * (A k * ∏ j ∈ S.erase k, B j) := by
      have hki : i ≠ k := fun e => hi (e.symm ▸ hk)
      rw [Finset.erase_insert_of_ne hki,
        Finset.prod_insert (fun h => hi (Finset.mem_of_mem_erase h))]
      ring
    have hsum :
        (∑ k ∈ insert i S, A k * ∏ j ∈ (insert i S).erase k, B j) =
          A i * (∏ j ∈ S, B j) + B i * ∑ k ∈ S, A k * ∏ j ∈ S.erase k, B j := by
      rw [Finset.sum_insert hi, Finset.erase_insert hi, Finset.mul_sum]
      exact congrArg (A i * (∏ j ∈ S, B j) + ·) (Finset.sum_congr rfl hf)
    rw [he, hsum]
    refine hnorm.trans ((add_le_add
      (mul_le_mul (hd i) hvprod (norm_nonneg _) (mul_nonneg (hA i) ht))
      (mul_le_mul (hW i) ih (norm_nonneg _) (hB i))).trans_eq ?_)
    ring

/-- Absolute bounds for the ordinary value and the linear source
increment of each signed term in a contraction series. -/
structure HmsosSampledSourceDifferenceMass {I : Type*}
    (R : ℝ) (f : I → ℂ → ℂ) (df : I → ℂ) where
  mass : I → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  summable : Summable mass
  base : Summable (fun i => ‖f i 0‖)
  difference_bound : ∀ i t, t ∈ Metric.ball (0 : ℂ) R → ‖f i t - f i 0‖ ≤ mass i * ‖t‖
  derivative : ∀ i, HasDerivAt (f i) (df i) 0

/-- Apply the dominated difference bound to a signed series. -/
theorem HmsosSampledSourceDifferenceMass.sumAtZero
    {I : Type*} {R : ℝ} (hR : 0 < R) {f : I → ℂ → ℂ} {df : I → ℂ}
    (B : HmsosSampledSourceDifferenceMass R f df) :
    HasDerivAt (fun t => ∑' i, f i t) (∑' i, df i) 0 ∧
      ∀ t, t ∈ Metric.ball (0 : ℂ) R →
        ‖(∑' i, f i t) - ∑' i, f i 0‖ ≤ (∑' i, B.mass i) * ‖t‖ := by
  obtain ⟨hd, hv⟩ := hmsosSampledSource_tsum_atZero_of_differenceMass hR f df B.mass
    B.nonneg B.summable B.base B.difference_bound B.derivative
  exact ⟨hd, fun t ht => (hv t ht).2⟩

/-- Summing over a dependent inner index keeps the marked difference
bound and the exact derivative at zero (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
noncomputable def HmsosSampledSourceDifferenceMass.sumInner
    {I : Type*} {J : I → Type*} {R : ℝ} (hR : 0 < R)
    {f : (i : I) → J i → ℂ → ℂ} {df : (i : I) → J i → ℂ}
    (B : HmsosSampledSourceDifferenceMass R (fun z : Σ i, J i => f z.1 z.2)
      (fun z : Σ i, J i => df z.1 z.2)) :
    HmsosSampledSourceDifferenceMass R (fun i t => ∑' j, f i j t) (fun i => ∑' j, df i j) := by
  obtain ⟨hInner, hOuter⟩ := (summable_sigma_of_nonneg B.nonneg).mp B.summable
  obtain ⟨hBase, hBaseOuter⟩ := (summable_sigma_of_nonneg
    (fun z : Σ i, J i => norm_nonneg (f z.1 z.2 0))).mp B.base
  have h (i : I) :=
    hmsosSampledSource_tsum_atZero_of_differenceMass hR (f i) (df i) (fun j => B.mass ⟨i, j⟩)
      (fun j => B.nonneg ⟨i, j⟩) (hInner i) (hBase i)
      (fun j => B.difference_bound ⟨i, j⟩) (fun j => B.derivative ⟨i, j⟩)
  exact ⟨fun i => ∑' j, B.mass ⟨i, j⟩, fun i => tsum_nonneg fun j => B.nonneg ⟨i, j⟩,
    hOuter, hBaseOuter.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => norm_tsum_le_tsum_norm (hBase i)), fun i t ht => ((h i).2 t ht).2,
    fun i => (h i).1⟩

set_option backward.isDefEq.respectTransparency false in
/-- Differentiate one canonical signed datum from its internal
difference bounds. The finitely many external permutations retain
their signs and the derivative keeps the actual marked endpoint in
each internal summand (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawColorContraction_atZero_of_internalDifferenceMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (V : ℂ → SourceRGRawKernel) (U : SourceRGRawKernel) {R : ℝ} (hR : 0 < R)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    let Z := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
    let P (π : Equiv.Perm (Fin d.external)) (z : Z) (W : Fin r → SourceRGRawKernel) :=
      jetKernelOneStepInputProduct d.family
        (sourceRGRawMaskedInput d.family d.mask W)
        (jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)) *
        renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value z)
    let F (π : Equiv.Perm (Fin d.external)) (z : Z) (t : ℂ) := P π z (fun _ => V t)
    let T (π : Equiv.Perm (Fin d.external)) (z : Z) (l : Fin r) :=
      P π z (Function.update (fun _ => V 0) l U)
    ∀ B : (π : Equiv.Perm (Fin d.external)) →
      HmsosSampledSourceDifferenceMass R (F π) (fun z => ∑ l, T π z l),
    (∀ π l, Summable (fun z => T π z l)) →
    let A (t : ℂ) := sourceRGRawColorContraction g r d (fun _ => V t) d.external α x
    let c := (d.external.factorial : ℂ)⁻¹
    let C (π : Equiv.Perm (Fin d.external)) :=
      (Equiv.Perm.sign π : ℂ) * jetKernelOneStepDatumNormalization d.family
    HasDerivAt A (∑ l : Fin r, sourceRGRawColorContraction g r d
      (Function.update (fun _ => V 0) l U) d.external α x) 0 ∧
    (∀ t, t ∈ Metric.ball (0 : ℂ) R →
      ‖A t - A 0‖ ≤ (‖c‖ * ∑ π, ‖C π‖ * ∑' z, (B π).mass z) * ‖t‖) := by
  intro Z P F T B hT A c C
  have h (π : Equiv.Perm (Fin d.external)) := (B π).sumAtZero hR
  have hD (π : Equiv.Perm (Fin d.external)) :
      HasDerivAt (fun t => ∑' z, F π z t) (∑ l, ∑' z, T π z l) 0 := by
    have h₁ := (h π).1
    rw [Summable.tsum_finsetSum (fun l _ => hT π l)] at h₁
    exact h₁
  have hRaw (W : Fin r → SourceRGRawKernel) :
      sourceRGRawColorContraction g r d W d.external α x =
        c * ∑ π, C π * ∑' z, P π z W := by
    change sourceRGRawSector (n := d.external)
      (jetKernelOneStepAlternatingContraction (q := d.pairs) d.family g.value
        (sourceRGRawMaskedInput d.family d.mask W)) d.external α x = _
    rw [sourceRGRawSector, dite_eq_left rfl]
    simp only [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
      jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, c, C, P, mul_assoc]
    rfl
  constructor
  · have hsum := (HasDerivAt.fun_sum
      (u := Finset.univ) (fun π _ => (hD π).const_mul (C π))).const_mul c
    convert hsum using 1
    · funext t
      exact hRaw (fun _ => V t)
    · simp_rw [hRaw, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro π _
      rw [Finset.mul_sum]
  · intro t ht
    let D (π : Equiv.Perm (Fin d.external)) := (∑' z, F π z t) - ∑' z, F π z 0
    have he : A t - A 0 = c * ∑ π, C π * D π := by
      simp only [A, hRaw, ← mul_sub, ← Finset.sum_sub_distrib, D, F]
    rw [he, norm_mul]
    calc
      _ ≤ ‖c‖ * ∑ π : Equiv.Perm (Fin d.external), ‖C π‖ * ((∑' z, (B π).mass z) * ‖t‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro π _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((h π).2 t ht) (norm_nonneg _)
      _ = _ := by
        simp only [← mul_assoc, ← Finset.sum_mul]

/-- The norm of the translation-invariant ordinary input
supplies the unweighted base sums at every specified output row.
These are the base values of both signed series in the source
difference bound (Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawContractedStep_base_summable_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ x₀ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (hx : 0 ≤ x₀) (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x₀)
    (hsmall : (c₁ / cΓ) * x₀ ≤ 1)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (Summable (fun z : JetKernelOneStepCanonicalSelfIndex =>
      ‖sourceRGRawColorContraction g 1 z.datum (fun _ => V.value) n α x‖)) ∧
    (Summable (fun z : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) =>
      ‖(Nat.factorial (z.1 + 2) : ℂ)⁻¹ *
        sourceRGRawColorContraction g (z.1 + 2) z.2 (fun _ => V.value) n α x‖)) := by
  by_cases hn : 2 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    let J := jetKernelCanonicalIntegration (fun _ => g)
    have hA := G.oneStepEstimate ρ 0 1 hρ (by norm_num)
    have hA' : J.OneStepEstimate 0 κ ρ s c₁ cΓ jetKernelOneStepSelfConstant 0 1 := hA
    have hself := (hA (by simp) hreserve).2 V
    have hS := JetKernel.coefficient_summable_of_sum_pretrimNorm_lt_top
      (fun z : JetKernelOneStepCanonicalSelfIndex => (JetKernel.oneStepCanonicalSelf g z V).normalize 1)
      κ ρ s G.kappa_nonneg hρ G.scale_pos
      (hself.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (hV.trans_lt ENNReal.ofReal_lt_top))) m α x
    have hB := J.branching_coefficient_summable_of_oneStepNormEstimate 0 κ ρ s c₁ cΓ
      jetKernelOneStepSelfConstant 0 1 hA' (by simp) hreserve G.kappa_nonneg hρ G.scale_pos
      V x₀ hx hV (div_nonneg G.line_pos.le G.gram_pos.le) hsmall m α x
    refine ⟨hS.norm.congr (fun z => ?_), hB.norm.congr (fun z => ?_)⟩
    · rw [show ((JetKernel.oneStepCanonicalSelf g z V).normalize 1).value (m + 2) α x =
          sourceRGRawColorContraction g 1 z.datum (fun _ => V.value) (m + 2) α x by
        simp only [JetKernel.normalize, inv_one, one_pow, one_mul]
        rfl]
    · change ‖((((JetKernel.oneStepColorContraction g (z.1 + 2) z.2 (fun _ => V)).smul
          ((Nat.factorial (z.1 + 2) : ℂ)⁻¹)).normalize 1).value (m + 2) α x)‖ = _
      simp only [JetKernel.normalize, inv_one, one_pow, one_mul, JetKernel.smul]
      rfl
  · have hzero {r : ℕ} (d : JetKernelOneStepColorDatum r) :
        sourceRGRawColorContraction g r d (fun _ => V.value) n α x = 0 := by
      change sourceRGRawSector (n := d.external) _ n α x = 0
      have hd : n ≠ d.external := fun h => hn (h.symm ▸ d.nonconstant)
      simp only [sourceRGRawSector, dite_eq_right hd]
    simp only [hzero, norm_zero, mul_zero, summable_zero, and_self]

/-- The weighted mass used in the finite-scale induction. Each
difference retains one source mark. Its ordinary base is summed
only at the specified coefficient (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
structure HmsosSampledSourceWeightedDifferenceMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (G : ℂ → SourceRGRawKernel) (U : SourceRGRawKernel) (R : ℝ) (ζ : ℂ)
    (w : HmsosSampledSourceCoefficient → ℝ) where
  self (i : HmsosSampledSourceCoefficient) :
    HmsosSampledSourceDifferenceMass R
      (fun z : JetKernelOneStepCanonicalSelfIndex => fun t =>
        sourceRGRawColorContraction g 1 z.datum (fun _ => G t) i.1 i.2.1 i.2.2)
      (fun z => sourceRGRawColorContraction g 1 z.datum (fun _ => U) i.1 i.2.1 i.2.2)
  branch (i : HmsosSampledSourceCoefficient) :
    HmsosSampledSourceDifferenceMass R
      (fun z : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) => fun t =>
        (Nat.factorial (z.1 + 2) : ℂ)⁻¹ *
          sourceRGRawColorContraction g (z.1 + 2) z.2 (fun _ => G t) i.1 i.2.1 i.2.2)
      (fun z => (Nat.factorial (z.1 + 2) : ℂ)⁻¹ * ∑ l : Fin (z.1 + 2),
        sourceRGRawColorContraction g (z.1 + 2) z.2
          (Function.update (fun _ => G 0) l U) i.1 i.2.1 i.2.2)
  summable : Summable fun i =>
    (w i * ‖ζ⁻¹‖ ^ (i.1 / 2)) * ((∑' l, (self i).mass l) + ∑' l, (branch i).mass l)

private theorem sampledSource_twoSums_atZero
    {I J : Type*} {R : ℝ} (hR : 0 < R) {f : I → ℂ → ℂ} {df : I → ℂ}
    {g : J → ℂ → ℂ} {dg : J → ℂ}
    (S : HmsosSampledSourceDifferenceMass R f df) (B : HmsosSampledSourceDifferenceMass R g dg) :
    let P (t : ℂ) := (∑' i, f i t) + ∑' j, g j t
    HasDerivAt P ((∑' i, df i) + ∑' j, dg j) 0 ∧
      ∀ t, t ∈ Metric.ball (0 : ℂ) R →
        ‖P t - P 0‖ ≤ ((∑' i, S.mass i) + ∑' j, B.mass j) * ‖t‖ := by
  intro P
  have hS := S.sumAtZero hR
  have hB := B.sumAtZero hR
  refine ⟨hS.1.add hB.1, fun t ht => ?_⟩
  simp only [P, add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hS.2 t ht) (hB.2 t ht))

set_option backward.isDefEq.respectTransparency false in
/-- The signed contracted step differentiates at zero with the exact
single marked input. Its zero-subtracted value is bounded by the
same two absolute masses used for the derivative
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem HmsosSampledSourceWeightedDifferenceMass.contracted
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {G : ℂ → SourceRGRawKernel} {U : SourceRGRawKernel} {R : ℝ} (hR : 0 < R)
    {ζ : ℂ} {w : HmsosSampledSourceCoefficient → ℝ}
    (B : HmsosSampledSourceWeightedDifferenceMass g G U R ζ w) (i : HmsosSampledSourceCoefficient) :
    let P (t : ℂ) := sourceRGRawContractedStep g (G t) i.1 i.2.1 i.2.2
    let M := (∑' l, (B.self i).mass l) + ∑' l, (B.branch i).mass l
    HasDerivAt P (sourceRGRawMarkedContraction g (G 0) U i.1 i.2.1 i.2.2) 0 ∧
    ∀ t, t ∈ Metric.ball (0 : ℂ) R → ‖P t - P 0‖ ≤ M * ‖t‖ := by
  intro P M
  let S := B.self i
  let A := HmsosSampledSourceDifferenceMass.sumInner hR
    (f := fun (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) t =>
      (Nat.factorial (r + 2) : ℂ)⁻¹ *
        sourceRGRawColorContraction g (r + 2) d (fun _ => G t) i.1 i.2.1 i.2.2)
    (df := fun (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) =>
      (Nat.factorial (r + 2) : ℂ)⁻¹ * ∑ l : Fin (r + 2),
        sourceRGRawColorContraction g (r + 2) d
          (Function.update (fun _ => G 0) l U) i.1 i.2.1 i.2.2)
    (B.branch i)
  have hMass : (∑' r : ℕ, A.mass r) = ∑' l, (B.branch i).mass l := by
    obtain ⟨hInner, _⟩ := (summable_sigma_of_nonneg (B.branch i).nonneg).mp (B.branch i).summable
    exact ((B.branch i).summable.tsum_sigma' hInner).symm
  have h := sampledSource_twoSums_atZero hR S A
  exact ⟨h.1, fun t ht => by
    have hb := h.2 t ht
    change ‖P t - P 0‖ ≤ ((∑' l, S.mass l) + ∑' r : ℕ, A.mass r) * ‖t‖ at hb
    rwa [hMass] at hb⟩

/-- Finite-scale source value propagation also works directly with
difference bounds and differentiability at zero. In particular the
contracted derivative used in the physical source carrier is justified
on this same step. The induction need only pass the absolute envelope
and zero derivatives to the successor (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceValueEnvelope_succ_of_weightedDifferenceMass
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (j : ℕ) (h₀ : δ₀ 0 = fun _ _ _ => 0)
    {R : ℝ} (hR : 0 < R) (w w' : HmsosSampledSourceCoefficient → ℝ)
    (hw' : ∀ i, 0 ≤ w' i) {C : ℝ} (_hC : 0 ≤ C)
    (hcarry : ∀ i, w' i * ‖(H.normalization j)⁻¹‖ ^ (i.1 / 2) ≤ C * w i) :
    let δ (t : ℂ) := sourceRGSourceFieldDifference D shells H V₀ δ₀ j (t • a)
    let δ' (t : ℂ) := sourceRGSourceFieldDifference D shells H V₀ δ₀ (j + 1) (t • a)
    let V := (sourceRGSourceFreeInput D shells H V₀ j).value
    let G (t : ℂ) := sourceRGRawAdd V (δ t)
    let U := sourceRGRawOneSource (sourceRGSourceFieldDifference D shells H V₀ δ₀ j) a
    (∀ n α x, DifferentiableAt ℂ (fun t : ℂ => δ t n α x) 0) →
    HmsosSampledSourceValueEnvelope δ R w →
    HmsosSampledSourceWeightedDifferenceMass (sourceRGPairing D shells j) G U R (H.normalization j) w' →
    CoefficientRgPhysicalSourceContractedDerivative D shells H V₀ δ₀ a j ∧
      (∀ n α x, DifferentiableAt ℂ (fun t : ℂ => δ' t n α x) 0) ∧
      HmsosSampledSourceValueEnvelope δ' R w' := by
  intro δ δ' V G U hd hE B
  have hG₀ : G 0 = V := by
    funext n α x
    simp only [G, δ, sourceRGRawAdd, zero_smul,
      sourceRGSourceFieldDifference_zero D shells H V₀ δ₀ h₀ j, add_zero]
  have hDiff : CoefficientRgPhysicalSourceContractedDerivative D shells H V₀ δ₀ a j := by
    intro n α x
    have h := (B.contracted hR ⟨n, α, x⟩).1
    rwa [hG₀] at h
  let g := sourceRGPairing D shells j
  have he (i : HmsosSampledSourceCoefficient) (t : ℂ) :
      δ' t i.1 i.2.1 i.2.2 = (H.normalization j)⁻¹ ^ (i.1 / 2) *
        (δ t i.1 i.2.1 i.2.2 + (sourceRGRawContractedStep g (G t) i.1 i.2.1 i.2.2 -
          sourceRGRawContractedStep g (G 0) i.1 i.2.1 i.2.2)) := by
    rw [hG₀]
    change (H.normalization j)⁻¹ ^ (i.1 / 2) *
      (sourceRGRawGaussianStep g (G t) i.1 i.2.1 i.2.2 -
        sourceRGRawGaussianStep g V i.1 i.2.1 i.2.2) = _
    congr 1
    simp only [sourceRGRawGaussianStep, sourceRGRawContractedStep]
    rw [show G t i.1 i.2.1 i.2.2 = V i.1 i.2.1 i.2.2 + δ t i.1 i.2.1 i.2.2 from rfl]
    abel
  refine ⟨hDiff, ?_, ?_⟩
  · intro n α x
    let i : HmsosSampledSourceCoefficient := ⟨n, α, x⟩
    simp_rw [show ∀ t, δ' t n α x = _ from he i]
    exact ((hd n α x).add (((B.contracted hR i).1.differentiableAt).sub_const _)).const_mul _
  obtain ⟨A, hA, hASum, hAVal⟩ := hE
  let Z (i : HmsosSampledSourceCoefficient) := ‖(H.normalization j)⁻¹‖ ^ (i.1 / 2)
  let M (i : HmsosSampledSourceCoefficient) := (∑' l, (B.self i).mass l) + ∑' l, (B.branch i).mass l
  have hM i : 0 ≤ M i := add_nonneg (tsum_nonneg (B.self i).nonneg) (tsum_nonneg (B.branch i).nonneg)
  have hZ i : 0 ≤ Z i := pow_nonneg (norm_nonneg _) _
  have hCarrySum : Summable (fun i => (w' i * Z i) * A i) :=
    (hASum.mul_left C).of_nonneg_of_le
      (fun i => mul_nonneg (mul_nonneg (hw' i) (hZ i)) (hA i))
      (fun i => (mul_le_mul_of_nonneg_right (hcarry i) (hA i)).trans_eq (mul_assoc _ _ _))
  refine ⟨fun i => Z i * (A i + M i), fun i => mul_nonneg (hZ i) (add_nonneg (hA i) (hM i)),
    (hCarrySum.add B.summable).congr (fun i => by dsimp only [M, Z]; ring), ?_⟩
  intro i t ht
  rw [he i t, norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (hAVal i t ht) ((B.contracted hR i).2 t ht)))
    (hZ i)).trans_eq (by simp only [M, add_mul, mul_assoc, Z])

/-- A successor difference mass suffices for the physical induction.
The auxiliary disc may shrink at each step. It yields the exact
contracted derivative and the absolute rows of the running source
derivative at every finite scale (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceRecursion_of_weightedDifferenceMasses
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (h₀ : δ₀ 0 = fun _ _ _ => 0)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (u : ℤ × ℤ)
    (hζ : ∀ j, ‖(H.normalization j)⁻¹‖ ≤ 2) :
    let δ (j : ℕ) (t : ℂ) := sourceRGSourceFieldDifference D shells H V₀ δ₀ j (t • a)
    let V (j : ℕ) := (sourceRGSourceFreeInput D shells H V₀ j).value
    let G (j : ℕ) (t : ℂ) := sourceRGRawAdd (V j) (δ j t)
    let U (j : ℕ) := sourceRGRawOneSource (sourceRGSourceFieldDifference D shells H V₀ δ₀ j) a
    let w (j : ℕ) := hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) u
    let DifferentiableRows (j : ℕ) := ∀ n α x, DifferentiableAt ℂ (fun t : ℂ => δ j t n α x) 0
    DifferentiableRows 0 →
    (∃ R > 0, HmsosSampledSourceValueEnvelope (δ 0) R (w 0)) →
    (∀ j R, 0 < R → DifferentiableRows j → HmsosSampledSourceValueEnvelope (δ j) R (w j) →
      ∃ r > 0, r ≤ R ∧ Nonempty (HmsosSampledSourceWeightedDifferenceMass
        (sourceRGPairing D shells j) (G j) (U j) r (H.normalization j) (w (j + 1)))) →
    (∀ j, DifferentiableRows j ∧ ∃ R > 0, HmsosSampledSourceValueEnvelope (δ j) R (w j)) ∧
    (∀ j, CoefficientRgPhysicalSourceContractedDerivative D shells H V₀ δ₀ a j) ∧
    ∀ j n α, Summable (U j n α) := by
  intro δ V G U w DifferentiableRows hd₀ hv₀ hstep
  have hs (j : ℕ) : 0 < infraredScale D.shell j :=
    div_pos D.shell.dStar.property (by positivity)
  have hw (j : ℕ) (i : HmsosSampledSourceCoefficient) : 0 ≤ w j i := by
    unfold w hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity [hs j]
  have hcarry (j : ℕ) (i : HmsosSampledSourceCoefficient) :
      w (j + 1) i * ‖(H.normalization j)⁻¹‖ ^ (i.1 / 2) ≤ 4 * w j i := by
    dsimp only [w]
    rw [infraredScale_succ]
    exact hmsosSampledSourceDiscWeight_normalized_half_le hκ hρ.le (hs j) u _ (hζ j) i
  have hnext (j : ℕ) (hd : DifferentiableRows j)
      (hv : ∃ R > 0, HmsosSampledSourceValueEnvelope (δ j) R (w j)) :
      CoefficientRgPhysicalSourceContractedDerivative D shells H V₀ δ₀ a j ∧
      DifferentiableRows (j + 1) ∧ ∃ R > 0, HmsosSampledSourceValueEnvelope (δ (j + 1)) R (w (j + 1)) := by
    obtain ⟨R, hR, henv⟩ := hv
    obtain ⟨r, hr, hrR, ⟨B⟩⟩ := hstep j R hR hd henv
    have henv' : HmsosSampledSourceValueEnvelope (δ j) r (w j) := by
      obtain ⟨A, hA, hASum, hAVal⟩ := henv
      exact ⟨A, hA, hASum, fun i t ht => hAVal i t (Metric.ball_subset_ball hrR ht)⟩
    obtain ⟨hk, hd', hv'⟩ := hmsosSampledSourceValueEnvelope_succ_of_weightedDifferenceMass
      D shells H V₀ δ₀ a j h₀ hr (w j) (w (j + 1)) (hw (j + 1)) (by norm_num)
      (hcarry j) hd henv' B
    exact ⟨hk, hd', r, hr, hv'⟩
  have hAll (j : ℕ) :
      DifferentiableRows j ∧ ∃ R > 0, HmsosSampledSourceValueEnvelope (δ j) R (w j) := by
    induction j with
    | zero => exact ⟨hd₀, hv₀⟩
    | succ j ih => exact (hnext j ih.1 ih.2).2
  refine ⟨hAll, fun j => (hnext j (hAll j).1 (hAll j).2).1, fun j n α => ?_⟩
  obtain ⟨R, hR, henv⟩ := (hAll j).2
  have hδ₀ : δ j 0 = fun _ _ _ => 0 := by
    simpa only [δ, zero_smul] using sourceRGSourceFieldDifference_zero D shells H V₀ δ₀ h₀ j
  exact (hmsosSampledSource_derivative_rows_of_valueEnvelope (δ j) hR hκ hρ (hs j) u
    hδ₀ henv n α).2

end TiltedIsing.Impl.RG
