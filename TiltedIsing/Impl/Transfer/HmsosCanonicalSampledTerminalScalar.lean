-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledRetainedPrefix
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalSummability
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedCumulant
import Mathlib.Tactic

/-! # The source-only error of the bounded sampled terminal integration -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped FirstSourceGaussianBanach

private theorem norm_pow_difference_le {A : Type*} [NormedRing A] [NormOneClass A]
    {U V : A} (hU : ‖U‖ ≤ 1 / 2) (hV : ‖V‖ ≤ 1 / 2) (n : ℕ) :
    ‖U ^ (n + 1) - V ^ (n + 1)‖ ≤ (n + 1 : ℝ) * (1 / 2) ^ n * ‖U - V‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : U ^ (n + 2) - V ^ (n + 2) =
        (U ^ (n + 1) - V ^ (n + 1)) * U + V ^ (n + 1) * (U - V) := by
      simp only [pow_succ _ (n + 1), sub_mul, mul_sub]
      abel
    rw [hsplit]
    calc
      _ ≤ ((n + 1 : ℝ) * (1 / 2) ^ n * ‖U - V‖) * (1 / 2) +
          (1 / 2) ^ (n + 1) * ‖U - V‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (norm_mul_le _ _).trans (mul_le_mul ih hU (norm_nonneg _) (by positivity))
        · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hV _)) (norm_nonneg _))
      _ = _ := by push_cast; rw [pow_succ]; ring

private theorem shiftedSeries_sub_le {A : Type*} [NormedRing A] [NormOneClass A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ * (n + 1 : ℝ) ≤ 1) {U V : A}
    (hU : ‖U‖ ≤ 1 / 2) (hV : ‖V‖ ≤ 1 / 2) :
    ‖(∑' n, a n • U ^ (n + 1)) - ∑' n, a n • V ^ (n + 1)‖ ≤ 2 * ‖U - V‖ := by
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs {X : A} (hX : ‖X‖ ≤ 1 / 2) :
      Summable (fun n => ‖a n • X ^ (n + 1)‖) := by
    apply hgeom.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    have ha' : ‖a n‖ ≤ 1 := by
      have h : 1 ≤ (n + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg n)
      exact (le_mul_of_one_le_right (norm_nonneg _) h).trans (ha n)
    rw [norm_smul]
    calc
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
        simpa only [one_mul] using
          mul_le_mul ha' ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hX _))
            (norm_nonneg (X ^ (n + 1))) zero_le_one
      _ ≤ _ := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by norm_num)
  have hdiff (n : ℕ) :
      ‖a n • U ^ (n + 1) - a n • V ^ (n + 1)‖ ≤ (1 / 2 : ℝ) ^ n * ‖U - V‖ := by
    rw [← smul_sub, norm_smul]
    calc
      _ ≤ ‖a n‖ * ((n + 1 : ℝ) * (1 / 2) ^ n * ‖U - V‖) :=
        mul_le_mul_of_nonneg_left (norm_pow_difference_le hU hV n) (norm_nonneg _)
      _ = ‖a n‖ * (n + 1 : ℝ) * ((1 / 2) ^ n * ‖U - V‖) := by ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right (ha n) (by positivity)
  have hm := hgeom.mul_right ‖U - V‖
  have hd := hm.of_nonneg_of_le (fun _ => norm_nonneg _) hdiff
  rw [← (hs hU).of_norm.tsum_sub (hs hV).of_norm]
  refine (norm_tsum_le_tsum_norm hd).trans ((hd.tsum_le_tsum hdiff hm).trans_eq ?_)
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private theorem smallExp_sub_le {A : Type*} [NormedRing A] [NormOneClass A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {U V : A}
    (hU : ‖U‖ ≤ 1 / 2) (hV : ‖V‖ ≤ 1 / 2) :
    ‖NormedSpace.exp U - NormedSpace.exp V‖ ≤ 2 * ‖U - V‖ := by
  have he (X : A) : NormedSpace.exp X = 1 + ∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹) • X ^ (n + 1) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    dsimp only []
    rw [← (NormedSpace.expSeries_summable' (𝕂 := ℂ) X).sum_add_tsum_nat_add 1]
    simp
  rw [he U, he V, add_sub_add_left_eq_sub]
  apply shiftedSeries_sub_le (fun n => (((n + 1).factorial : ℂ)⁻¹)) _ hU hV
  intro n
  rw [norm_inv, Complex.norm_natCast]
  have h : (n + 1 : ℝ) ≤ (n + 1).factorial := by exact_mod_cast Nat.self_le_factorial (n + 1)
  simpa only [div_eq_mul_inv, mul_comm] using
    (div_le_one_of_le₀ h (by positivity : (0 : ℝ) ≤ (n + 1).factorial))

private noncomputable def normalizedLogWeight (r : ℕ) : ℂ := (-1 : ℂ) ^ (r - 1) / (r : ℂ)

private theorem normalizedLogWeight_succ_norm (r : ℕ) :
    ‖normalizedLogWeight (r + 1)‖ * (r + 1 : ℝ) = 1 := by
  rw [normalizedLogWeight, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Complex.norm_natCast, Nat.cast_add, Nat.cast_one, one_div]
  exact inv_mul_cancel₀ (by positivity)

private theorem normalizedLogWeight_norm_le (r : ℕ) : ‖normalizedLogWeight r‖ ≤ 1 := by
  cases r with
  | zero => simp [normalizedLogWeight]
  | succ r =>
    have h : 1 ≤ (r + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg r)
    exact (le_mul_of_one_le_right (norm_nonneg _) h).trans (normalizedLogWeight_succ_norm r).le

set_option backward.isDefEq.respectTransparency false in
private theorem logPowers_absolute {B : Type*} [NormedRing B] [NormOneClass B]
    [NormedAlgebra ℂ B] [CompleteSpace B] (f : PowerSeries B)
    (hf : Summable (fun n => ‖PowerSeries.coeff n (f - 1)‖))
    (hsmall : (∑' n, ‖PowerSeries.coeff n (f - 1)‖) < 1) :
    Summable (fun p : ℕ × ℕ =>
      ‖normalizedLogWeight p.1 • PowerSeries.coeff p.2 ((f - 1) ^ p.1)‖) := by
  let g (r n : ℕ) := normalizedLogWeight r • PowerSeries.coeff n ((f - 1) ^ r)
  have hrow (r : ℕ) : Summable (fun n => ‖g r n‖) := by
    simpa only [g, norm_smul] using
      ((firstSourceBanachSeries_pow (f - 1) hf r).1.mul_left ‖normalizedLogWeight r‖)
  change Summable (fun p : ℕ × ℕ => ‖g p.1 p.2‖)
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hrow, ?_⟩
  refine (summable_geometric_of_lt_one (tsum_nonneg fun _ => norm_nonneg _) hsmall).of_nonneg_of_le
    (fun r => tsum_nonneg fun _ => norm_nonneg _) fun r => ?_
  calc
    _ ≤ ∑' n, ‖PowerSeries.coeff n ((f - 1) ^ r)‖ :=
      (hrow r).tsum_le_tsum
        (fun n => by simpa only [g, norm_smul, one_mul] using
          mul_le_mul_of_nonneg_right (normalizedLogWeight_norm_le r) (norm_nonneg _))
        (firstSourceBanachSeries_pow (f - 1) hf r).1
    _ ≤ _ := firstSourceBanachSeries_pow_norm_le (f - 1) hf r

set_option backward.isDefEq.respectTransparency false in
private theorem connectedSum_eq_logPowers {B : Type*} [NormedRing B] [NormOneClass B]
    [NormedAlgebra ℂ B] [CompleteSpace B] (f : PowerSeries B)
    (h₀ : PowerSeries.coeff 0 f = 1)
    (hf : Summable (fun n => ‖PowerSeries.coeff n (f - 1)‖))
    (hsmall : (∑' n, ‖PowerSeries.coeff n (f - 1)‖) < 1) :
    (∑' n, firstSourceOrdinaryLogCoefficient f n) =
      ∑' r, normalizedLogWeight (r + 1) • (∑' n, PowerSeries.coeff n (f - 1)) ^ (r + 1) := by
  let g (r n : ℕ) := normalizedLogWeight r • PowerSeries.coeff n ((f - 1) ^ r)
  have hs : Summable (Function.uncurry g) := (logPowers_absolute f hf hsmall).of_norm
  have hlog (n : ℕ) : (∑' r, g r n) = firstSourceOrdinaryLogCoefficient f n := by
    unfold firstSourceOrdinaryLogCoefficient
    rw [tsum_eq_sum (s := (Finset.range (n + 1)).erase 0) (fun r hr => ?_)]
    · rfl
    · rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simp [g, normalizedLogWeight]
      · have hnr : n < r := by
          simpa [Finset.mem_erase, hrpos.ne', Finset.mem_range] using hr
        simp only [g, firstSource_normalized_high_power f h₀ n r hnr, smul_zero]
  have houter : Summable (fun r => ∑' n, g r n) := hs.prod
  calc
    _ = ∑' n, ∑' r, g r n := tsum_congr (fun n => (hlog n).symm)
    _ = ∑' r, ∑' n, g r n := hs.tsum_comm
    _ = _ := by
      rw [← houter.sum_add_tsum_nat_add 1, Finset.sum_range_one]
      have hz : ∑' n, g 0 n = 0 := by simp [g, normalizedLogWeight]
      rw [hz, zero_add]
      apply tsum_congr
      intro r
      simp only [g, tsum_const_smul'', (firstSourceBanachSeries_pow (f - 1) hf (r + 1)).2]

set_option backward.isDefEq.respectTransparency false in
private theorem connectedSum_of_smallMoment {A B : Type*}
    [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (L : A →L[ℂ] B) (hL : L 1 = 1) {K : ℝ} (hK : 1 ≤ K)
    (hop : ∀ X, ‖L X‖ ≤ K * ‖X‖) (U : A) (hU : ‖U‖ ≤ 1 / (4 * K)) :
    let X := L (NormedSpace.exp U) - 1
    ‖X‖ ≤ 1 / 2 ∧
      (∑' n, firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries L.toLinearMap U) n) =
        ∑' r, normalizedLogWeight (r + 1) • X ^ (r + 1) := by
  let f := firstSourceExternalMomentSeries L.toLinearMap U
  have h₀ : PowerSeries.coeff 0 f = 1 := by simp [f, firstSourceExternalMomentSeries, hL]
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hquarter : K * ‖U‖ ≤ 1 / 4 := by
    have h := (le_div_iff₀ (show 0 < 4 * K by positivity)).mp hU
    linarith
  have hUnorm : ‖U‖ ≤ 1 / 2 := by
    have h := le_mul_of_one_le_left (norm_nonneg U) hK
    linarith
  have hX : ‖L (NormedSpace.exp U) - 1‖ ≤ 1 / 2 := by
    rw [← hL, ← map_sub]
    refine (hop _).trans ?_
    have h := smallExp_sub_le hUnorm (by simp : ‖(0 : A)‖ ≤ 1 / 2)
    simp only [NormedSpace.exp_zero, sub_zero] at h
    exact (mul_le_mul_of_nonneg_left h hK₀.le).trans (by linarith)
  have hc (n : ℕ) : PowerSeries.coeff n f = ((n.factorial : ℂ)⁻¹) • L (U ^ n) := by
    simp [f, firstSourceExternalMomentSeries]
  have hmoment := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) U).map L L.continuous)
  have hmass : HasSum (fun n => PowerSeries.coeff n f) (L (NormedSpace.exp U)) := by
    change HasSum (fun n : ℕ => L (((n.factorial : ℂ)⁻¹) • U ^ n))
      (L (NormedSpace.exp U)) at hmoment
    simpa only [hc, map_smul] using hmoment
  have habs : Summable (fun n => ‖PowerSeries.coeff n f‖) := by
    refine ((NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) U).mul_left K).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => ?_
    rw [hc, ← map_smul]
    exact hop _
  have hone : Summable (fun n => ‖PowerSeries.coeff n (1 : PowerSeries B)‖) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp_all [PowerSeries.coeff_one]
  have hcoeff (n : ℕ) :
      ‖PowerSeries.coeff n (f - 1)‖ ≤ ‖PowerSeries.coeff n f‖ +
        ‖PowerSeries.coeff n (1 : PowerSeries B)‖ := by
    rw [map_sub]
    exact norm_sub_le _ _
  have hf := (habs.add hone).of_nonneg_of_le (fun _ => norm_nonneg _) hcoeff
  have hbeta (n : ℕ) : ‖PowerSeries.coeff (n + 1) (f - 1)‖ ≤ (1 / 4 : ℝ) ^ (n + 1) := by
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), sub_zero, hc, norm_smul,
      norm_inv, Complex.norm_natCast]
    have hfacle : (((n + 1).factorial : ℝ)⁻¹) ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (n + 1))
    calc
      _ ≤ ‖L (U ^ (n + 1))‖ := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hfacle (norm_nonneg _)
      _ ≤ K * ‖U‖ ^ (n + 1) :=
        (hop _).trans (mul_le_mul_of_nonneg_left (norm_pow_le _ _) hK₀.le)
      _ ≤ (K * ‖U‖) ^ (n + 1) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by omega)) (by positivity)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hquarter _
  have hsmall : (∑' n, ‖PowerSeries.coeff n (f - 1)‖) < 1 := by
    rw [← hf.sum_add_tsum_nat_add 1, Finset.sum_range_one, map_sub, h₀, PowerSeries.coeff_one,
      ite_eq_left rfl, sub_self, norm_zero, zero_add]
    have hgeom := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num)
    refine (((summable_nat_add_iff 1).mpr hf).tsum_le_tsum hbeta
      ((summable_nat_add_iff 1).mpr hgeom)).trans_lt ?_
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hsum : (∑' n, PowerSeries.coeff n (f - 1)) = L (NormedSpace.exp U) - 1 := by
    simp only [map_sub]
    rw [hmass.summable.tsum_sub hone.of_norm, hmass.tsum_eq]
    simp [PowerSeries.coeff_one, tsum_ite_eq]
  exact ⟨hX, by rw [connectedSum_eq_logPowers f h₀ hf hsmall, hsum]⟩

set_option backward.isDefEq.respectTransparency false in
private theorem sampledTerminal_connectedSum_eq
    {T : RGTorusShape} {d m n : ℕ} (M : HmsosCanonicalSampledTerminalMoments T d m)
    (e : Fin n ↪ Fin m) (g : Fin m → ℂ) (hdiag : M.covariance = Matrix.diagonal g)
    (hinactive : ∀ i ∉ Set.range e, g i = 0) (A : RGTorusEdgeOrbit T → ℂ) :
    (∑' j, M.logCoefficient A j) =
      ∑' j, firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (firstSourceGaussianContinuous (d := 2)
          (Matrix.diagonal (g ∘ e))).toLinearMap (M.activeInteraction e A)) j := by
  let r (i : Fin m) (a : Fin n) := if e a = i then (1 : ℂ) else 0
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
      · rw [ite_eq_left rfl, hinactive i hi]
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
  have hmoment (U : Algebra d) :
      firstSourceGaussianContinuous (d := 2) (Matrix.diagonal (g ∘ e)) (q U) = M.expectation U := by
    have hmap : (p.comp M.integrated).prod M.retained =
        (p.prodMap (LinearMap.id : GeneratorSpace 2 →ₗ[ℂ] GeneratorSpace 2)).comp
          (M.integrated.prod M.retained) := by
      ext x <;> rfl
    change externalCovarianceFunctional (Matrix.diagonal (g ∘ e))
      (ExteriorAlgebra.map ((p.comp M.integrated).prod M.retained) U) =
      externalCovarianceFunctional M.covariance (ExteriorAlgebra.map (M.integrated.prod M.retained) U)
    rw [hmap, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
      externalCovarianceFunctional_colourLinear_naturality, hmatrix, hdiag,
      ExteriorAlgebra.map_id, AlgHom.id_apply]
  have hseries : firstSourceExternalMomentSeries M.expectation.toLinearMap (M.incoming A) =
      firstSourceExternalMomentSeries
        (firstSourceGaussianContinuous (d := 2) (Matrix.diagonal (g ∘ e))).toLinearMap
        (q (M.incoming A)) := by
    apply PowerSeries.ext
    intro j
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, ContinuousLinearMap.coe_coe]
    rw [← map_pow, hmoment]
  simp only [HmsosCanonicalSampledTerminalMoments.logCoefficient, hseries]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The scalar from the actual bounded terminal Gaussian is Lipschitz in
the active sampled interaction. The active-mode count and covariance
bound fix the constants before the torus, source support and twist. In
the shared field units this gives the terminal clause of the stopped
scalar estimate from an incoming marked increment of order `N ^ (-1/2)`
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosCanonicalSampledTerminalScalar_of_activeIncrement
    (b : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ {T : RGTorusShape} {d m n : ℕ}
        (M : HmsosCanonicalSampledTerminalMoments T d m)
        (e : Fin n ↪ Fin m) (g : Fin m → ℂ),
        n ≤ b → M.covariance = Matrix.diagonal g →
        (∀ i ∉ Set.range e, g i = 0) → (∀ a, ‖g (e a)‖ ≤ B) →
        ∀ (P : (RGTorusEdgeOrbit T → ℂ) → Algebra 2) (Z t : ℂ)
          (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (L : ℝ),
          let Aₜ := torusFirstStepProjectSources T E A
          ‖M.activeInteraction e 0‖ ≤ η → ‖M.activeInteraction e Aₜ‖ ≤ η →
          ‖M.activeInteraction e Aₜ - M.activeInteraction e 0‖ ≤
            L * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) →
          ‖((M.toReadouts P).rescale Z (T.scale : ℂ) t).terminal E A‖ ≤
            (C * L) * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨K, hK, hop⟩ := terminalGaussian_bound_uniform b B hB
  let v := (grassmannScalarPart 2).toContinuousLinearMap
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  refine ⟨1 / (4 * K), 1 + ‖v‖ * (4 * K), by positivity, by positivity, ?_⟩
  intro T d m n M e g hn hdiag hinactive hbound P Z t E A L Aₜ h₀ hA hdiff
  let F := firstSourceGaussianContinuous (d := 2) (Matrix.diagonal (g ∘ e))
  let U := M.activeInteraction e Aₜ
  let V := M.activeInteraction e 0
  let jointNormOne : NormOneClass (GaussianExternalAlgebra n 2) := firstSourceFiniteAlgebra_normOne _
  have hF : F 1 = 1 := by
    rw [firstSourceGaussianContinuous_apply, ← externalCovarianceFunctional_doubled]
    simp
  have hFbound (X : GaussianExternalAlgebra n 2) : ‖F X‖ ≤ K * ‖X‖ :=
    hop n hn (g ∘ e) hbound X
  obtain ⟨hU, hlogU⟩ := connectedSum_of_smallMoment F hF hK hFbound U hA
  obtain ⟨hV, hlogV⟩ := connectedSum_of_smallMoment F hF hK hFbound V h₀
  have hU' : ‖U‖ ≤ 1 / 2 :=
    hA.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hV' : ‖V‖ ≤ 1 / 2 :=
    h₀.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hs : ‖(F (NormedSpace.exp U) - 1) - (F (NormedSpace.exp V) - 1)‖ ≤
      K * (2 * ‖U - V‖) := by
    rw [sub_sub_sub_cancel_right, ← map_sub]
    exact (hFbound _).trans (mul_le_mul_of_nonneg_left (smallExp_sub_le hU' hV') hK₀.le)
  change ‖v (∑' j, M.logCoefficient Aₜ j) - v (∑' j, M.logCoefficient 0 j)‖ ≤ _
  rw [← map_sub, sampledTerminal_connectedSum_eq M e g hdiag hinactive Aₜ,
    sampledTerminal_connectedSum_eq M e g hdiag hinactive 0]
  change ‖v ((∑' j, firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries F.toLinearMap U) j) -
      (∑' j, firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F.toLinearMap V) j))‖ ≤ _
  rw [hlogU, hlogV]
  have hseries := shiftedSeries_sub_le (fun j => normalizedLogWeight (j + 1))
    (fun j => (normalizedLogWeight_succ_norm j).le) hU hV
  calc
    _ ≤ ‖v‖ * (2 * (K * (2 * ‖U - V‖))) :=
      (v.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (hseries.trans (mul_le_mul_of_nonneg_left hs (by norm_num))) (norm_nonneg _))
    _ = (‖v‖ * (4 * K)) * ‖U - V‖ := by ring
    _ ≤ (1 + ‖v‖ * (4 * K)) * (L * (T.scale : ℝ) ^ (-(1 / 2) : ℝ)) :=
      mul_le_mul (le_add_of_nonneg_left zero_le_one) hdiff (norm_nonneg _) (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.Transfer
