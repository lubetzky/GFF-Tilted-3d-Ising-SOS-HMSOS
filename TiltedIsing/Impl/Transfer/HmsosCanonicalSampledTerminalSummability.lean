-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalSource
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalSource
import TiltedIsing.Impl.RG.FirstSourcesBanachSeries
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedCumulant
import TiltedIsing.Impl.RG.TorusFirstTreesLocalCumulantContinuity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! # Absolute convergence on the bounded sampled terminal carrier -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped FirstSourceGaussianBanach

private theorem ordinaryLog_summable_of_coefficientMass {B : Type*}
    [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (f : PowerSeries B) (h₀ : PowerSeries.constantCoeff (f - 1) = 0)
    (hf : Summable (fun n => ‖PowerSeries.coeff n (f - 1)‖))
    (hsmall : (∑' n, ‖PowerSeries.coeff n (f - 1)‖) < 1) :
    Summable (fun n => ‖firstSourceOrdinaryLogCoefficient f n‖) := by
  let g (r n : ℕ) : ℝ :=
    ‖((((-1 : ℂ) ^ (r - 1)) / (r : ℂ)) • PowerSeries.coeff n ((f - 1) ^ r))‖
  have hfactor (r : ℕ) : ‖((-1 : ℂ) ^ (r - 1)) / (r : ℂ)‖ ≤ 1 := by
    simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · exact div_le_one_of_le₀ (by exact_mod_cast hr) (Nat.cast_nonneg _)
  have hrow (r : ℕ) : Summable (g r) := by
    simpa only [g, norm_smul] using
      ((firstSourceBanachSeries_pow (f - 1) hf r).1.mul_left
        ‖((-1 : ℂ) ^ (r - 1)) / (r : ℂ)‖)
  have hsum : Summable (fun p : ℕ × ℕ => g p.1 p.2) := by
    refine (summable_prod_of_nonneg (fun p => norm_nonneg _)).mpr ⟨hrow, ?_⟩
    refine (summable_geometric_of_lt_one (tsum_nonneg fun _ => norm_nonneg _) hsmall).of_nonneg_of_le
      (fun r => tsum_nonneg fun _ => norm_nonneg _) fun r => ?_
    calc
      _ ≤ ∑' n, ‖PowerSeries.coeff n ((f - 1) ^ r)‖ :=
        (hrow r).tsum_le_tsum
          (fun n => by simpa only [g, norm_smul, one_mul] using
            mul_le_mul_of_nonneg_right (hfactor r) (norm_nonneg (PowerSeries.coeff n ((f - 1) ^ r))))
          (firstSourceBanachSeries_pow (f - 1) hf r).1
      _ ≤ _ := firstSourceBanachSeries_pow_norm_le (f - 1) hf r
  refine ((summable_prod_of_nonneg (fun p : ℕ × ℕ => show 0 ≤ g p.2 p.1 from
    norm_nonneg _)).mp hsum.prod_symm).2.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro n
  refine (norm_sum_le _ _).trans ?_
  rw [tsum_eq_sum (s := (Finset.range (n + 1)).erase 0)]
  intro r hr
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp [g]
  · have hnr : n < r := by
      by_contra! hnr
      exact hr (Finset.mem_erase.mpr ⟨hrpos.ne', Finset.mem_range.mpr (by omega)⟩)
    have hz := firstSource_normalized_high_power f (by
      simpa only [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_one, sub_eq_zero]
        using h₀) n r hnr
    simp only [g, hz, smul_zero, norm_zero]

private theorem momentLog_summable_of_small {A B : Type*}
    [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]
    [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (L : A →L[ℂ] B) (hL : L 1 = 1) (U : A) {K : ℝ} (hK : 1 ≤ K)
    (hop : ∀ X, ‖L X‖ ≤ K * ‖X‖) (hU : ‖U‖ ≤ 1 / (4 * K)) :
    Summable (fun n => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries L.toLinearMap U) n‖) := by
  let f := firstSourceExternalMomentSeries L.toLinearMap U
  let q := K * ‖U‖
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hq : 0 ≤ q := mul_nonneg hK₀.le (norm_nonneg _)
  have hq' : q ≤ 1 / 4 := by
    have h := (le_div_iff₀ (show 0 < 4 * K by positivity)).mp hU
    dsimp only [q]
    linarith
  have h₀ : PowerSeries.constantCoeff (f - 1) = 0 := by
    simp [f, ← PowerSeries.coeff_zero_eq_constantCoeff, firstSourceExternalMomentSeries, hL]
  have hcoeff (n : ℕ) :
      ‖PowerSeries.coeff n (f - 1)‖ ≤ if n = 0 then 0 else (1 / 4 : ℝ) ^ n := by
    cases n with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, h₀]
    | succ n =>
      simp only [Nat.succ_ne_zero, ite_false, map_sub, PowerSeries.coeff_one, sub_zero,
        f, firstSourceExternalMomentSeries, PowerSeries.coeff_mk, norm_smul, norm_inv,
        Complex.norm_natCast, ContinuousLinearMap.coe_coe]
      have hfac : ((n + 1).factorial : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (n + 1))
      calc
        _ ≤ ‖L (U ^ (n + 1))‖ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
        _ ≤ K * ‖U‖ ^ (n + 1) :=
          (hop _).trans (mul_le_mul_of_nonneg_left (norm_pow_le _ _) hK₀.le)
        _ ≤ q ^ (n + 1) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by omega)) (by positivity)
        _ ≤ _ := pow_le_pow_left₀ hq hq' _
  have hg := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num)
  have hmajor : Summable (fun n : ℕ => if n = 0 then 0 else (1 / 4 : ℝ) ^ n) :=
    hg.of_nonneg_of_le (fun n => by
      split_ifs
      · exact le_rfl
      · positivity) (fun n => by
      split_ifs
      · positivity
      · exact le_rfl)
  have hf := hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hcoeff
  apply ordinaryLog_summable_of_coefficientMass f h₀ hf
  refine (hf.tsum_le_tsum hcoeff hmajor).trans_lt ?_
  rw [← hmajor.sum_add_tsum_nat_add 1, Finset.sum_range_one, ite_eq_left rfl, zero_add]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

set_option backward.isDefEq.respectTransparency false in
private theorem terminalGaussian_bound (n : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (g : Fin n → ℂ), (∀ i, ‖g i‖ ≤ B) →
      ∀ U : GaussianExternalAlgebra n 2,
        ‖externalCovarianceFunctional (Matrix.diagonal g) U‖ ≤ K * ‖U‖ := by
  let f (p : (Fin n → ℂ) × GaussianExternalAlgebra n 2) :=
    externalCovarianceFunctional (Matrix.diagonal p.1) p.2
  have hd : Continuous (Matrix.diagonal : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) :=
    continuous_id.matrix_diagonal
  have hp : Continuous (fun p : (Fin n → ℂ) × GaussianExternalAlgebra n 2 =>
      (Matrix.diagonal p.1, p.2)) := (hd.comp continuous_fst).prodMk continuous_snd
  have hcov : Continuous (fun p : Matrix (Fin n) (Fin n) ℂ × GaussianExternalAlgebra n 2 =>
      (externalCovarianceFunctional p.1 p.2 : Algebra 2)) :=
    torusFirstTrees_continuous_externalCovarianceFunctional (n := n) (d := 2)
  have hf : Continuous f := Continuous.comp'
    (g := fun p : Matrix (Fin n) (Fin n) ℂ × GaussianExternalAlgebra n 2 =>
      (externalCovarianceFunctional p.1 p.2 : Algebra 2))
    (f := fun p : (Fin n → ℂ) × GaussianExternalAlgebra n 2 => (Matrix.diagonal p.1, p.2))
    hcov hp
  let S := Metric.closedBall (0 : Fin n → ℂ) B ×ˢ
    Metric.closedBall (0 : GaussianExternalAlgebra n 2) 1
  let terminalProper : ProperSpace (GaussianExternalAlgebra n 2) :=
    FiniteDimensional.proper ℂ (GaussianExternalAlgebra n 2)
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨K, hK⟩ := hS.bddAbove_image hf.norm.continuousOn
  refine ⟨max 1 K, le_max_left _ _, fun g hg U => ?_⟩
  by_cases hU : U = 0
  · simp [hU]
  have hpos : 0 < ‖U‖ := norm_pos_iff.mpr hU
  let V := ((‖U‖⁻¹ : ℝ) : ℂ) • U
  have hV : ‖V‖ = 1 := by
    simp only [V, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg U),
      abs_inv, inv_mul_cancel₀ hpos.ne']
  have hgV : (g, V) ∈ S := by
    refine ⟨?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (pi_norm_le_iff_of_nonneg hB).mpr hg
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hV.le
  have h := (hK (Set.mem_image_of_mem _ hgV)).trans (le_max_right 1 K)
  change ‖externalCovarianceFunctional (Matrix.diagonal g) V‖ ≤ max 1 K at h
  simp only [V, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg U)] at h
  exact (div_le_iff₀ hpos).mp (by simpa only [div_eq_mul_inv, mul_comm] using h)

private theorem terminalGaussian_bound_uniform (b : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n ≤ b, ∀ (g : Fin n → ℂ), (∀ i, ‖g i‖ ≤ B) →
      ∀ U : GaussianExternalAlgebra n 2,
        ‖externalCovarianceFunctional (Matrix.diagonal g) U‖ ≤ K * ‖U‖ := by
  choose C hC hbound using fun n => terminalGaussian_bound n B hB
  let K := 1 + ∑ n ∈ Finset.range (b + 1), C n
  have hK : 1 ≤ K := le_add_of_nonneg_right
    (Finset.sum_nonneg fun n _ => zero_le_one.trans (hC n))
  refine ⟨K, hK, fun n hn g hg U => (hbound n g hg U).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg U)
  have hsum := Finset.single_le_sum (f := C) (fun n _ => zero_le_one.trans (hC n))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  dsimp only [K]
  linarith

/-- Read the active discarded generators in their given order and keep
both selected generators unchanged. Applied to the actual sampled input,
this is the terminal interaction in the coordinates of the bounded Gaussian
operator (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def HmsosCanonicalSampledTerminalMoments.activeInteraction
    {T : RGTorusShape} {d m n : ℕ} (M : HmsosCanonicalSampledTerminalMoments T d m)
    (e : Fin n ↪ Fin m) (A : RGTorusEdgeOrbit T → ℂ) : GaussianExternalAlgebra n 2 :=
  let r (i : Fin m) (a : Fin n) := if e a = i then (1 : ℂ) else 0
  ExteriorAlgebra.map (((firstStepGaussianLinearGeneratorMap r r).comp M.integrated).prod
    M.retained) (M.incoming A)

set_option backward.isDefEq.respectTransparency false in
/-- Absolute convergence of the actual terminal log on the shared sampled
stop. The smallness threshold is fixed by the common active count and
rescaled discarded covariance bounds. Compressing the inactive discarded
modes leaves each signed moment unchanged, with the selected modes
external even at a singular twist (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosCanonicalSampledTerminalSummability_of_activeBound (b : ℕ) (B : ℝ)
    (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {T : RGTorusShape} {d m n : ℕ} (M : HmsosCanonicalSampledTerminalMoments T d m)
        (e : Fin n ↪ Fin m) (g : Fin m → ℂ),
        n ≤ b → M.covariance = Matrix.diagonal g →
        (∀ i ∉ Set.range e, g i = 0) → (∀ a, ‖g (e a)‖ ≤ B) →
        ∀ A : RGTorusEdgeOrbit T → ℂ, ‖M.activeInteraction e A‖ ≤ η →
          Summable (fun j => ‖M.logCoefficient A j‖) := by
  classical
  obtain ⟨K, hK, hop⟩ := terminalGaussian_bound_uniform b B hB
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  refine ⟨1 / (4 * K), by positivity, ?_⟩
  intro T d m n M e g hn hg hs hbound A hA
  let r (i : Fin m) (a : Fin n) := if e a = i then (1 : ℂ) else 0
  let L := firstSourceGaussianContinuous (d := 2) (Matrix.diagonal (g ∘ e))
  let p := firstStepGaussianLinearGeneratorMap r r
  let q := ExteriorAlgebra.map ((p.comp M.integrated).prod M.retained)
  have hmatrix : (Matrix.of fun i j => ∑ a, ∑ c, r i a * Matrix.diagonal (g ∘ e) a c * r j c) =
      Matrix.diagonal g := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Function.comp_apply]
    by_cases hij : i = j
    · subst j
      by_cases hi : i ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hi
        rw [Finset.sum_eq_single a]
        · simp [r]
        · intro c _ hca
          have hc : e c ≠ e a := fun h => hca (e.injective h)
          simp [r, hc]
        · simp
      · rw [ite_eq_left rfl, hs i hi]
        apply Finset.sum_eq_zero
        intro a _
        have ha : e a ≠ i := fun h => hi ⟨a, h⟩
        simp [r, ha]
    · rw [ite_eq_right hij]
      apply Finset.sum_eq_zero
      intro a _
      by_cases h : e a = i
      · simp [r, h, hij]
      · simp [r, h]
  have hmoment (U : Algebra d) : L (q U) = M.expectation U := by
    have hmap : (p.comp M.integrated).prod M.retained =
        (p.prodMap (LinearMap.id : GeneratorSpace 2 →ₗ[ℂ] GeneratorSpace 2)).comp
          (M.integrated.prod M.retained) := by
      ext x <;> rfl
    change externalCovarianceFunctional (Matrix.diagonal (g ∘ e))
      (ExteriorAlgebra.map ((p.comp M.integrated).prod M.retained) U) =
      externalCovarianceFunctional M.covariance (ExteriorAlgebra.map (M.integrated.prod M.retained) U)
    rw [hmap, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
      externalCovarianceFunctional_colourLinear_naturality, hmatrix, hg,
      ExteriorAlgebra.map_id, AlgHom.id_apply]
  have hL : L 1 = 1 := by
    calc
      L 1 = L (q 1) := congrArg (fun V => L V) (map_one q).symm
      _ = M.expectation 1 := hmoment 1
      _ = 1 := M.expectation_one
  have hseries : firstSourceExternalMomentSeries M.expectation.toLinearMap (M.incoming A) =
      firstSourceExternalMomentSeries L.toLinearMap (q (M.incoming A)) := by
    apply PowerSeries.ext
    intro j
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, ContinuousLinearMap.coe_coe]
    rw [← map_pow, hmoment]
  let jointNormOne : NormOneClass (GaussianExternalAlgebra n 2) :=
    firstSourceFiniteAlgebra_normOne _
  unfold HmsosCanonicalSampledTerminalMoments.logCoefficient
  rw [hseries]
  exact momentLog_summable_of_small L hL _ hK
    (fun U => hop n hn (g ∘ e) hbound U) hA

set_option backward.isDefEq.respectTransparency false in
/-- The sampled retained identity uses the bounded active terminal
interaction to justify the logarithm at zero and at nonzero source. The
same cutoff, Fourier frame, and terminal covariance serve both amplitudes.
The exact prefix identities supply the moments of the actual torus
partition, and the smallness threshold is fixed before any torus, twist
or support (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosCanonicalRetainedIdentity_of_activeTerminalBound (b : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
        {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
        (T : RGTorusShape) (hT : T ∈ F.tori) (y : Fin 3 → ℂ) (hy : y 0 = 1)
        (_hyunit : ∀ i, ‖y i‖ = 1) (L : DressedDispersionSourceFastFamily)
        (z : DressedSourceParameter L.toSmall.s₀.1 L.toSmall.bStar)
        (_hw : (sourceFastSetup L z).mu = kasteleynSymbol w)
        {k d m n : ℕ} (h : Fintype.card (hmsosStoppedSlow T y (sourceFastSetup L z)) = k + 2)
        (f : GeneratorSpace (k + 2) ≃ₗ[ℂ] GeneratorSpace (k + 2))
        (M : HmsosCanonicalSampledTerminalMoments T d m)
        (e : Fin n ↪ Fin m) (g : Fin m → ℂ),
        n ≤ b → M.covariance = Matrix.diagonal g →
        (∀ i ∉ Set.range e, g i = 0) → (∀ a, ‖g (e a)‖ ≤ B) →
        ∀ (Ncan : Finset CoefficientRgEdge → ℕ) (r : Finset CoefficientRgEdge → ℝ),
        Ncan ∅ ≤ (T.scale : ℕ) →
        let P := hmsosCanonicalStoppedTorusPolynomial F β ξ T hT w y (sourceFastSetup L z) h f
        let S := M.toReadouts P
        (M.HasExactMomentAt P 0 ∧ ‖M.activeInteraction e 0‖ ≤ η) →
        (∀ E, max (Ncan ∅) (Ncan E) ≤ (T.scale : ℕ) →
          ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ r E →
            let Aₜ := torusFirstStepProjectSources T E A
            M.HasExactMomentAt P Aₜ ∧ ‖M.activeInteraction e Aₜ‖ ≤ η) →
        (rgBerezin F β hβ ξ hξ T hT w y hy (fun _ => 0) =
          S.prefactor * berezin 2 (NormedSpace.exp S.action)) ∧
        ∀ E, max (Ncan ∅) (Ncan E) ≤ (T.scale : ℕ) →
          ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ r E →
            berezin 2 (S.polynomial E A) =
              rgBerezin F β hβ ξ hξ T hT w y hy (torusFirstStepProjectSources T E A) ∧
            S.polynomial E A =
              (S.prefactor * Complex.exp (S.ultraviolet E A +
                (∑ j ∈ Finset.range S.J, S.shell E j A) + S.terminal E A)) •
                NormedSpace.exp (S.action + S.mixed E A) := by
  obtain ⟨η, hη, hsum⟩ := hmsosCanonicalSampledTerminalSummability_of_activeBound b B hB
  refine ⟨η, hη, ?_⟩
  intro F β hβ ξ hξ w T hT y hy hyunit L z hw k d m n h f M e g hn hg hs hbound
    Ncan r hN P S h0 hA
  refine hmsosCanonicalRetainedIdentity_of_sampledMoments
    F hβ hξ w T hT y hy hyunit L z hw h f M Ncan r hN
    (fun _ => ⟨h0.1, hsum M e g hn hg hs hbound 0 h0.2⟩) ?_
  intro E hNE A hdisc
  exact ⟨(hA E hNE A hdisc).1, hsum M e g hn hg hs hbound _ (hA E hNE A hdisc).2⟩

end TiltedIsing.Impl.Transfer

end
