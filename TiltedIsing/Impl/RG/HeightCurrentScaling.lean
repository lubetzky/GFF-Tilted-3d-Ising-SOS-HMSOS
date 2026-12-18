-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HeightCurrentInverse
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Removing the apparent scale singularity of the current symbol (the proof of Theorem 5.58 [`thm:dimer-height-gff`]). -/

@[expose] public section

open Filter MeasureTheory Set Module FourierTransform
open TiltedIsing.Impl.Height
open scoped ComplexConjugate FourierTransform ContDiff RealInnerProductSpace SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Factor the exponential increment through the origin with a smooth quotient. -/
theorem packet10_exp_sub_one_factor :
    ∃ G : ℂ → ℂ, ContDiff ℝ ∞ G ∧ G 0 = 1 ∧
      ∀ z : ℂ, Complex.exp z - 1 = z * G z := by
  have h : AnalyticAt ℂ Complex.exp 0 := analyticAt_cexp
  obtain ⟨G, hG, hfac⟩ := h.exists_eq_sum_add_pow_mul 1
  have hfac' (z : ℂ) : Complex.exp z - 1 = z * G z := by
    have hz := hfac z
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, iteratedDeriv_zero, Complex.exp_zero, pow_one,
      smul_eq_mul] at hz
    rw [hz]
    ring
  have hG0 : G 0 = 1 := by
    have hd : HasDerivAt (fun z : ℂ => Complex.exp z - 1) (1 : ℂ) 0 := by
      simpa using (Complex.hasDerivAt_exp (0 : ℂ)).sub_const 1
    have hprod := (hasDerivAt_id (0 : ℂ)).mul hG.differentiableAt.hasDerivAt
    have heq : (fun z : ℂ => Complex.exp z - 1) = fun z => z * G z := funext hfac'
    rw [heq] at hd
    simpa using hprod.unique hd
  refine ⟨G, contDiff_iff_contDiffAt.mpr fun z => ?_, hG0, hfac'⟩
  by_cases hz : z = 0
  · subst z
    exact (hG.restrictScalars (𝕜 := ℝ)).contDiffAt
  · have he : G =ᶠ[𝓝 z] (fun w => (Complex.exp w - 1) / w) := by
      filter_upwards [eventually_ne_nhds hz] with w hw
      rw [hfac', mul_comm, mul_div_cancel_right₀ _ hw]
    have hdiff : ContDiffAt ℝ ∞ (fun w : ℂ => (Complex.exp w - 1) / w) z := by
      rw [show (fun w : ℂ => (Complex.exp w - 1) / w) =
        (fun w : ℂ => Complex.exp w - 1) * Inv.inv by ext w; exact div_eq_mul_inv _ _]
      exact (Complex.contDiff_exp.sub contDiff_const).contDiffAt.mul (contDiffAt_id.inv hz)
    exact hdiff.congr_of_eventuallyEq he

/-- A jointly smooth normalized symbol that extends the divided difference to scale zero. -/
noncomputable def packet10NormalizedGradient (t : ℝ) (q : Plane) (i : Fin 2) : ℂ :=
  Complex.I * (q i : ℂ) * packet10_exp_sub_one_factor.choose (Complex.I * ((t * q i : ℝ) : ℂ))

theorem packet10NormalizedGradient_contDiff (i : Fin 2) :
    ContDiff ℝ ∞ (fun tq : ℝ × Plane => packet10NormalizedGradient tq.1 tq.2 i) := by
  unfold packet10NormalizedGradient
  have hq : ContDiff ℝ ∞ (fun tq : ℝ × Plane => tq.2 i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).contDiff.comp contDiff_snd
  have h₁ := (contDiff_const (c := Complex.I)).mul (Complex.ofRealCLM.contDiff.comp hq)
  have h₂ := (contDiff_const (c := Complex.I)).mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul hq))
  exact h₁.mul (packet10_exp_sub_one_factor.choose_spec.1.comp h₂)

theorem packet10NormalizedGradient_zero (q : Plane) (i : Fin 2) :
    packet10NormalizedGradient 0 q i = Complex.I * (q i : ℂ) := by
  simp [packet10NormalizedGradient, packet10_exp_sub_one_factor.choose_spec.2.1]

theorem packet10NormalizedGradient_mul (t : ℝ) (q : Plane) (i : Fin 2) :
    (t : ℂ) * packet10NormalizedGradient t q i = packet10DiscreteGradientSymbol (t • q) i := by
  rw [packet10NormalizedGradient, packet10DiscreteGradientSymbol, packet10_exp_sub_one_factor.choose_spec.2.2]
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- The normalized current multiplier is jointly smooth at every point of the fixed annulus
on the small-scale chart, including reciprocal scale zero. -/
theorem packet10NormalizedCurrentMultiplier_contDiffAt (t : ℝ) (q : Plane)
    (hq : q ≠ 0) (hsmall : ∀ i, |(t • q) i| ≤ Real.pi) (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun tq : ℝ × Plane =>
      packet10CurrentMultiplier (packet10NormalizedGradient tq.1 tq.2) 1 i *
        packet10CellFactor (tq.1 • tq.2)) (t, q) := by
  let N : ℝ × Plane → ℝ := fun tq => packet10CurrentSymbolNormSq
    (packet10NormalizedGradient tq.1 tq.2)
  have hN : ContDiff ℝ ∞ N := by
    unfold N packet10CurrentSymbolNormSq
    simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    apply ContDiff.sum
    intro j _
    have hj := packet10NormalizedGradient_contDiff j
    exact (Complex.reCLM.contDiff.comp hj).mul (Complex.reCLM.contDiff.comp hj) |>.add
      ((Complex.imCLM.contDiff.comp hj).mul (Complex.imCLM.contDiff.comp hj))
  have hn : N (t, q) ≠ 0 := by
    intro hzero
    have hall (j : Fin 2) : packet10NormalizedGradient t q j = 0 := by
      have hj := Finset.single_le_sum (f := fun j => ‖packet10NormalizedGradient t q j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j)
      change (∑ j, ‖packet10NormalizedGradient t q j‖ ^ 2) = 0 at hzero
      rw [hzero] at hj
      apply norm_eq_zero.mp
      nlinarith [norm_nonneg (packet10NormalizedGradient t q j)]
    by_cases ht : t = 0
    · subst t
      apply hq
      ext j
      have hj := hall j
      rw [packet10NormalizedGradient_zero, mul_eq_zero] at hj
      exact Complex.ofReal_eq_zero.mp (hj.resolve_left Complex.I_ne_zero)
    · apply packet10CurrentSymbolNormSq_ne_zero (t • q) hsmall (smul_ne_zero ht hq)
      unfold packet10CurrentSymbolNormSq
      simp [← packet10NormalizedGradient_mul, hall]
  have hNc : ContDiff ℝ ∞ (fun tq => (N tq : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hN
  have hdiv := (packet10NormalizedGradient_contDiff i).contDiffAt.mul
    (hNc.contDiffAt.inv (Complex.ofReal_ne_zero.mpr hn))
  have hB := packet10CellFactor_contDiff.comp
    (show ContDiff ℝ ∞ (fun tq : ℝ × Plane => tq.1 • tq.2) from by fun_prop)
  simpa only [N, packet10CurrentMultiplier, mul_one, div_eq_mul_inv, Function.comp_apply, Pi.inv_apply] using hdiv.mul hB.contDiffAt

/-- Compact support in the spatial variable and joint smoothness give uniform Schwartz seminorms
on a compact interval of the parameter. -/
private theorem uniformSchwartzSlices (H : ℝ × Plane → ℂ) (hH : ContDiff ℝ ∞ H)
    {K : Set Plane} (hK : IsCompact K)
    (hs : ∀ t, Function.support (fun q => H (t, q)) ⊆ K)
    {T : Set ℝ} (hT : IsCompact T) :
    ∃ a : ℝ → 𝓢(Plane, ℂ),
      (∀ t q, a t q = H (t, q)) ∧
      ∀ p n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ t ∈ T, SchwartzMap.seminorm ℂ p n (a t) ≤ C := by
  let a (t : ℝ) : 𝓢(Plane, ℂ) :=
    (HasCompactSupport.of_support_subset_isCompact hK (hs t)).toSchwartzMap
      (hH.comp (by fun_prop))
  refine ⟨a, fun t q => rfl, fun p n => ?_⟩
  obtain ⟨C, hC⟩ := (hT.prod hK).bddAbove_image
    (show ContinuousOn (fun tq : ℝ × Plane => ‖tq.2‖ ^ p *
        ‖iteratedFDeriv ℝ n H tq‖) (T ×ˢ K) from
      (continuous_snd.norm.pow p |>.mul
        (hH.continuous_iteratedFDeriv (by simp)).norm).continuousOn)
  refine ⟨max 0 C, le_max_left _ _, fun t ht => ?_⟩
  apply SchwartzMap.seminorm_le_bound ℂ p n _ (le_max_left _ _)
  intro q
  by_cases hq : q ∈ K
  · let J := ContinuousLinearMap.inr ℝ ℝ Plane
    have hD : iteratedFDeriv ℝ n (a t) q =
        (iteratedFDeriv ℝ n H (t, q)).compContinuousLinearMap (fun _ => J) := by
      let G : ℝ × Plane → ℂ := fun y => H ((t, 0) + y)
      have heq : ⇑(a t) = G ∘ J := by
        ext y
        change H (t, y) = H ((t, 0) + J y)
        simp [J]
      rw [heq]
      have hG : ContDiff ℝ ∞ G := by
        exact hH.comp (show ContDiff ℝ ∞ (fun y : ℝ × Plane => (t, (0 : Plane)) + y) from by
          fun_prop)
      rw [J.iteratedFDeriv_comp_right hG q (i := n) (by simp),
        show iteratedFDeriv ℝ n G (J q) = iteratedFDeriv ℝ n H ((t, 0) + J q) from
          iteratedFDeriv_comp_add_left n (t, 0) (J q)]
      simp [J]
    have hnorm := (iteratedFDeriv ℝ n H (t, q)).norm_compContinuousLinearMap_le
      (fun _ => J)
    have hnorm' : ‖iteratedFDeriv ℝ n (a t) q‖ ≤ ‖iteratedFDeriv ℝ n H (t, q)‖ := by
      rw [hD]
      exact hnorm.trans (by simp [J, ContinuousLinearMap.norm_inr])
    exact ((mul_le_mul_of_nonneg_left hnorm' (by positivity)).trans
      (hC ⟨(t, q), ⟨ht, hq⟩, rfl⟩)).trans (le_max_right _ _)
  · have he : (⇑(a t)) =ᶠ[𝓝 q] (0 : Plane → ℂ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hq] with y hy
      exact Function.notMem_support.mp (fun hh => hy (hs t hh))
    have hz := (he.iteratedFDeriv ℝ n).eq_of_nhds
    simpa only [hz, iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero] using (le_max_left (0 : ℝ) C)

/-- The normalized profile spectra lie in a bounded subset of Schwartz space at a fixed annulus. -/
theorem packet10_normalizedCurrentSpectra_uniform (F : 𝓢(Plane, ℝ))
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hF : tsupport (packet10TestSpectrum F) ⊆ {q : Plane | ε ≤ ‖q‖ ∧ ‖q‖ ≤ R})
    (i : Fin 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ a : ℝ → 𝓢(Plane, ℂ),
      (∀ t, |t| ≤ δ → ∀ q, a t q =
        packet10CurrentMultiplier (packet10NormalizedGradient t q) 1 i *
          packet10CellFactor (t • q) * packet10TestSpectrum F q) ∧
      (∀ t, tsupport (a t) ⊆ {q : Plane | ε ≤ ‖q‖ ∧ ‖q‖ ≤ R}) ∧
      (∀ p n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ t, |t| ≤ δ → SchwartzMap.seminorm ℂ p n (a t) ≤ C) := by
  let δ := Real.pi / (2 * R)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let b : ContDiffBump (0 : ℝ) := ⟨δ, 2 * δ, hδ, by linarith⟩
  let τ : ℝ → ℝ := fun t => t * b t
  have hτ : ContDiff ℝ ∞ τ := contDiff_id.mul b.contDiff
  have hτbound (t : ℝ) : |τ t| ≤ 2 * δ := by
    by_cases ht : |t| < 2 * δ
    · rw [show τ t = t * b t by rfl, abs_mul, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg t) b.le_one).trans ht.le
    · have hz : b t = 0 := by
        apply Function.notMem_support.mp
        rwa [b.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      simp [τ, hz, hδ.le]
  have hτeq (t : ℝ) (ht : |t| ≤ δ) : τ t = t := by
    rw [show τ t = t * b t by rfl, b.one_of_mem_closedBall, mul_one]
    simpa [Metric.mem_closedBall, Real.norm_eq_abs] using ht
  let K : Set Plane := {q | ε ≤ ‖q‖ ∧ ‖q‖ ≤ R}
  have hclosed : IsClosed K := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hK : IsCompact K := (isCompact_closedBall (0 : Plane) R).of_isClosed_subset hclosed
    (fun q hq => mem_closedBall_zero_iff.mpr hq.2)
  let H : ℝ × Plane → ℂ := fun tq =>
    packet10CurrentMultiplier (packet10NormalizedGradient (τ tq.1) tq.2) 1 i *
      packet10CellFactor (τ tq.1 • tq.2) * packet10TestSpectrum F tq.2
  have hH : ContDiff ℝ ∞ H := by
    apply contDiff_iff_contDiffAt.mpr
    rintro ⟨t, q⟩
    by_cases hq : q ∈ K
    · have hq0 : q ≠ 0 := by intro h; have := hq.1; simp [h] at this; linarith
      have hp (j : Fin 2) : |(τ t • q) j| ≤ Real.pi := by
        calc
          |(τ t • q) j| ≤ ‖τ t • q‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (τ t • q) j
          _ = |τ t| * ‖q‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ (2 * δ) * R := mul_le_mul (hτbound t) hq.2 (norm_nonneg _) (by positivity)
          _ = Real.pi := by dsimp [δ]; field_simp
      have hcomp : ContDiff ℝ ∞ (fun tq : ℝ × Plane => (τ tq.1, tq.2)) :=
        (hτ.comp contDiff_fst).prodMk contDiff_snd
      exact ((packet10NormalizedCurrentMultiplier_contDiffAt (τ t) q hq0 hp i).comp
        (x := (t, q)) hcomp.contDiffAt).mul ((packet10TestSpectrum F).smooth'.comp
          contDiff_snd).contDiffAt
    · have he : H =ᶠ[𝓝 (t, q)] (0 : ℝ × Plane → ℂ) := by
        have hn : ∀ᶠ w : ℝ × Plane in 𝓝 (t, q), w.2 ∈ Kᶜ :=
          continuous_snd.continuousAt (hclosed.isOpen_compl.mem_nhds hq)
        filter_upwards [hn] with w hw
        have hf : packet10TestSpectrum F w.2 = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm => hw (hF hm))
        simp [H, hf]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hs (t : ℝ) : Function.support (fun q => H (t, q)) ⊆ K := by
    intro q hq
    by_contra hn
    have hf : packet10TestSpectrum F q = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => hn (hF hm))
    exact hq (by simp [H, hf])
  obtain ⟨a, ha, hbd⟩ := uniformSchwartzSlices H hH hK hs
    (isCompact_Icc (a := -δ) (b := δ))
  refine ⟨δ, hδ, a, ?_, ?_, ?_⟩
  · intro t ht q
    rw [ha]
    dsimp only [H]
    rw [hτeq t ht]
  · intro t
    apply closure_minimal _ hclosed
    rw [show ⇑(a t) = (fun q => H (t, q)) from funext (ha t)]
    exact hs t
  · exact fun p n => by simpa only [mem_Icc, ← abs_le] using hbd p n

/-- Exact two-dimensional scaling of the physical inverse transform for a current profile. -/
theorem packet10InverseMomentum_currentScale (t : ℝ) (ht : 0 < t)
    (g : Plane → ℂ) (x : Plane) :
    packet10InverseMomentum (fun p => (t : ℂ)⁻¹ * g (t⁻¹ • p)) x =
      t • packet10InverseMomentum g (t • x) := by
  let h : Plane → ℂ := fun q => packet10MomentumPhase q (t • x) * g q
  have he (p : Plane) : packet10MomentumPhase p x * ((t : ℂ)⁻¹ * g (t⁻¹ • p)) =
      (t : ℂ)⁻¹ * h (t⁻¹ • p) := by
    dsimp [h]
    have hphase : packet10MomentumPhase (t⁻¹ • p) (t • x) =
        packet10MomentumPhase p x := by
      unfold packet10MomentumPhase
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      congr 2
      field_simp
    rw [hphase]
    ring
  unfold packet10InverseMomentum
  simp_rw [he, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume h ht.le]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Complex.real_smul,
    Complex.ofReal_pow, Complex.ofReal_inv]
  change _ = (t : ℂ) * (_ * ∫ q, h q)
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp

/-- Rescaling of the multiplier on the spectral side. -/
theorem packet10_currentSpectrum_rescaled (k : ℕ+) (F : 𝓢(Plane, ℝ))
    (q : Plane) (i : Fin 2) :
    let t := (((k : ℕ) : ℝ)⁻¹)
    (t : ℂ) * packet10CurrentSpectrum k F i (t • q) =
      packet10CurrentMultiplier (packet10NormalizedGradient t q) 1 i *
        packet10CellFactor (t • q) * packet10TestSpectrum F q := by
  let a : ℝ := ((k : ℕ) : ℝ)
  let t := a⁻¹
  have ha : 0 < a := by dsimp [a]; exact_mod_cast k.pos
  have ht : 0 < t := inv_pos.mpr ha
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let D := packet10NormalizedGradient t q
  have hd : packet10DiscreteGradientSymbol (t • q) = fun j => (t : ℂ) * D j :=
    funext fun j => (packet10NormalizedGradient_mul t q j).symm
  have hN : packet10CurrentSymbolNormSq (packet10DiscreteGradientSymbol (t • q)) =
      t ^ 2 * packet10CurrentSymbolNormSq D := by
    rw [hd, packet10CurrentSymbolNormSq, packet10CurrentSymbolNormSq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, mul_pow]
  change (t : ℂ) * packet10CurrentSpectrum k F i (t • q) = _
  unfold packet10CurrentSpectrum packet10CurrentMultiplier packet10CellSpectrum
  change (t : ℂ) * (packet10DiscreteGradientSymbol (t • q) i /
      (packet10CurrentSymbolNormSq (packet10DiscreteGradientSymbol (t • q)) : ℂ) *
      (packet10CellFactor (t • q) * packet10TestSpectrum F (a • (t • q)))) = _
  rw [hN, hd, smul_smul, show a * t = 1 from mul_inv_cancel₀ ha.ne', one_smul]
  push_cast
  change (t : ℂ) * (((t : ℂ) * D i) /
      ((t : ℂ) ^ 2 * (packet10CurrentSymbolNormSq D : ℂ)) *
      (packet10CellFactor (t • q) * packet10TestSpectrum F q)) =
    D i / (packet10CurrentSymbolNormSq D : ℂ) * 1 *
      packet10CellFactor (t • q) * packet10TestSpectrum F q
  by_cases hn : ((packet10CurrentSymbolNormSq D : ℝ) : ℂ) = 0
  · simp only [hn, mul_zero, div_zero, zero_mul]
  · field_simp
    <;> ring

/-- The physical inverse Fourier transform is a continuous linear map on Schwartz space. -/
noncomputable def packet10InverseMomentumCLM : 𝓢(Plane, ℂ) →L[ℂ] 𝓢(Plane, ℂ) :=
  let U := ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := Plane)
    (Units.mk0 (2 * Real.pi) (by positivity))
  (fourierCLE ℂ (𝓢(Plane, ℂ))).symm.toContinuousLinearMap ∘L
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U

theorem packet10InverseMomentumCLM_apply (s : 𝓢(Plane, ℂ)) (x : Plane) :
    packet10InverseMomentumCLM s x = packet10InverseMomentum s x := by
  rw [packet10_inverseMomentum_eq_mathlib]
  simp only [packet10InverseMomentumCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, fourierCLE_symm_apply, SchwartzMap.fourierInv_coe]
  rfl

/-- A continuous linear map between Schwartz spaces carries a family bounded in every seminorm
to a family bounded in every seminorm. -/
private theorem boundedSchwartzCLM {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedSpace 𝕜 E₂]
    (L : 𝓢(Plane, E₁) →L[𝕜] 𝓢(Plane, E₂)) {ι : Type*} (a : ι → 𝓢(Plane, E₁))
    (P : ι → Prop) (ha : ∀ p n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ i, P i → SchwartzMap.seminorm 𝕜 p n (a i) ≤ C) (p n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, P i → SchwartzMap.seminorm 𝕜 p n (L (a i)) ≤ C := by
  classical
  let b := (SchwartzMap.seminorm 𝕜 p n).comp L.toLinearMap
  have hb : Continuous b := ((schwartz_withSeminorms 𝕜 Plane E₂).continuous_seminorm (p, n)).comp
    L.continuous
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms 𝕜 Plane E₁) b hb
  choose B hBnonneg hB using ha
  let M := ∑ j ∈ s, B j.1 j.2
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => hBnonneg _ _)
  refine ⟨C * M, mul_nonneg C.coe_nonneg hM, fun i hi => ?_⟩
  refine (hC (a i)).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  apply Seminorm.finset_sup_apply_le hM
  intro j hj
  exact (hB j.1 j.2 i hi).trans (Finset.single_le_sum (fun _ _ => hBnonneg _ _) hj)

/-- Step (iii). At sufficiently large scales the real profiles have the source Fourier spectrum,
uniform Schwartz seminorms, and reproduce the position-space currents by exact dilation. -/
theorem packet10_annularCurrentProfiles (F : 𝓢(Plane, ℝ)) {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 < R)
    (hs : tsupport (packet10TestSpectrum F) ⊆ {q : Plane | ε ≤ ‖q‖ ∧ ‖q‖ ≤ R})
    (i : Fin 2) :
    ∃ δ > (0 : ℝ), ∃ a : ℝ → 𝓢(Plane, ℝ),
      (∀ k : ℕ+, let t := (((k : ℕ) : ℝ)⁻¹); t ≤ δ →
        (∀ q, logKernelFourierTransform (a t) q =
          (t : ℂ) * packet10CurrentSpectrum k F i (t • q)) ∧
        (∀ x, packet10InverseMomentum (packet10CurrentSpectrum k F i) x =
          ((t * a t (t • x) : ℝ) : ℂ)) ∧
        tsupport (logKernelFourierTransform (a t)) ⊆ {q : Plane | ε ≤ ‖q‖ ∧ ‖q‖ ≤ R}) ∧
      (∀ p n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |t| ≤ δ → SchwartzMap.seminorm ℝ p n (a t) ≤ C) := by
  obtain ⟨δ, hδ, s, hsval, hsupp, hbd⟩ := packet10_normalizedCurrentSpectra_uniform F hε hR hs i
  let A := packet10InverseMomentumCLM
  let L : 𝓢(Plane, ℂ) →L[ℝ] 𝓢(Plane, ℝ) :=
    SchwartzMap.postcompCLM Complex.reCLM ∘L (A.restrictScalars ℝ)
  let a (t : ℝ) := L (s t)
  refine ⟨δ, hδ, a, ?_, boundedSchwartzCLM L s (fun t => |t| ≤ δ) ?_⟩
  · intro k
    let t := (((k : ℕ) : ℝ)⁻¹)
    have hk : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
    have ht : 0 < t := inv_pos.mpr hk
    change t ≤ δ → _
    intro hsmall
    have hsv (q : Plane) : s t q = (t : ℂ) * packet10CurrentSpectrum k F i (t • q) :=
      (hsval t (by rwa [abs_of_pos ht]) q).trans (packet10_currentSpectrum_rescaled k F q i).symm
    have hj (p : Plane) : packet10CurrentSpectrum k F i p = (t : ℂ)⁻¹ * s t (t⁻¹ • p) := by
      rw [hsv, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'), one_mul]
    have hscale (x : Plane) : packet10InverseMomentum (packet10CurrentSpectrum k F i) x =
        t • packet10InverseMomentum (s t) (t • x) := by
      rw [funext hj]
      exact packet10InverseMomentum_currentScale t ht _ _
    have hsym (q : Plane) : s t (-q) = star (s t q) := by
      simp only [hsv, smul_neg, packet10CurrentSpectrum, star_mul, Complex.star_def,
        Complex.conj_ofReal]
      rw [← Complex.star_def, packet10DiscreteCurrentMultiplier_neg _ _
        (packet10CellSpectrum_neg k F)]
      exact mul_comm _ _
    have hre (x : Plane) : (a t x : ℂ) = A (s t) x := by
      change ((A (s t) x).re : ℂ) = _
      have h := packet10InverseMomentum_star (s t) hsym x
      rw [← packet10InverseMomentumCLM_apply] at h
      apply Complex.ext
      · simp
      · have hi := congrArg Complex.im h
        rw [Complex.star_def, Complex.conj_im] at hi
        simp only [Complex.ofReal_im]
        linarith
    have hf (q : Plane) : logKernelFourierTransform (a t) q = s t q := by
      rw [logKernelFourierTransform_eq_mathlib, funext hre, ← SchwartzMap.fourier_coe]
      change (𝓕 ((fourierCLE ℂ (𝓢(Plane, ℂ))).symm
          ((s t).compCLMOfContinuousLinearEquiv ℂ _)) : 𝓢(Plane, ℂ)) _ = _
      rw [fourierCLE_symm_apply, fourier_fourierInv_eq,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
      change s t ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • q)) = s t q
      rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    refine ⟨fun q => (hf q).trans (hsv q), fun x => ?_, ?_⟩
    · rw [hscale, ← packet10InverseMomentumCLM_apply, ← hre]
      exact (Complex.ofReal_mul _ _).symm
    · rw [funext hf]
      exact hsupp t
  · intro p n
    simpa only [SchwartzMap.seminorm_apply] using hbd p n

end TiltedIsing.Impl.RG.Weak51
