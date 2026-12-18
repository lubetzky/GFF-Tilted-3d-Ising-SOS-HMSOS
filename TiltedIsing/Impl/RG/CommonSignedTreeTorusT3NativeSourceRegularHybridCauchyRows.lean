-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Taylor rows from Cauchy estimates on a polydisc

Generic analysis for piece (iii) of the sourced one-shell defect. Let `f` be a
complex function on `ι → ℂ` (sup norm, `ι` finite) that vanishes at `0`, is
analytic on the open ball of radius `R` and is bounded there by `M · factor`.
Then `f` is the sum of its symmetrized ordered-tuple Taylor coefficients on
every closed ball of radius `r < R`, and each coefficient of total order `n ≥ 1`
is bounded by `(2e·max(M,1)/R)^n · factor`.

The proof restricts `f` to complex lines `z ↦ f (z • w)`, identifies the
one-variable Cauchy power series with the diagonal of the power series of `f`
at `0` (uniqueness of one-variable power series), bounds the diagonal by the
one-variable Cauchy estimate on the circle of radius `R/(2n)` around `0` when
`‖w‖ ≤ n`, and recovers the symmetrized coefficients by the sign polarization
identity `∑_ε (∏ ε_i) P(∑ ε_i v_i) = 2^n ∑_σ L(v ∘ σ)`. Finally `n^n/n! ≤ e^n`.
All ingredients are classical (Cauchy estimates and polarization of
homogeneous polynomials).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped NNReal ENNReal
open Metric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The complex line through `w`. -/
@[expose] noncomputable def sourceCauchyLine (w : V) : ℂ →L[ℂ] V :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight w

/-- Evaluation of the complex line through `w`. -/
theorem sourceCauchyLine_apply (w : V) (z : ℂ) : sourceCauchyLine w z = z • w := rfl

/-- On a complex line inside the analyticity ball, the one-variable Cauchy power series of
`z ↦ f (z • w)` is the restriction of the power series of `f` at `0`. -/
theorem sourceCauchyLine_hasFPowerSeriesOnBall {f : V → ℂ} {p : FormalMultilinearSeries ℂ V ℂ}
    (hp : HasFPowerSeriesAt f p 0) {R : ℝ}
    (hAn : ∀ X : V, ‖X‖ < R → AnalyticAt ℂ f X) (w : V) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (hρw : (ρ : ℝ) * ‖w‖ < R) :
    cauchyPowerSeries (f ∘ sourceCauchyLine w) 0 ρ =
        p.compContinuousLinearMap (sourceCauchyLine w) ∧
      HasFPowerSeriesOnBall (f ∘ sourceCauchyLine w)
        (p.compContinuousLinearMap (sourceCauchyLine w)) 0 ρ := by
  have hd : DifferentiableOn ℂ (f ∘ sourceCauchyLine w) (closedBall 0 ρ) := by
    intro z hz
    have hz' : ‖z‖ ≤ ρ := by simpa using hz
    have hnorm : ‖sourceCauchyLine w z‖ < R := by
      rw [sourceCauchyLine_apply, norm_smul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hz' (norm_nonneg w)) hρw
    exact ((hAn _ hnorm).differentiableAt.comp z
      (sourceCauchyLine w).differentiableAt).differentiableWithinAt
  have h1 := hd.hasFPowerSeriesOnBall hρ
  have h2 : HasFPowerSeriesAt (f ∘ sourceCauchyLine w)
      (p.compContinuousLinearMap (sourceCauchyLine w)) 0 :=
    HasFPowerSeriesAt.compContinuousLinearMap (by simpa using hp)
  have heq := h1.hasFPowerSeriesAt.eq_formalMultilinearSeries h2
  exact ⟨heq, heq ▸ h1⟩

/-- Cauchy estimate for the diagonal of the power series of `f` at `0`. -/
theorem sourceCauchy_norm_diag_le {f : V → ℂ} {p : FormalMultilinearSeries ℂ V ℂ}
    (hp : HasFPowerSeriesAt f p 0) {R K : ℝ}
    (hAn : ∀ X : V, ‖X‖ < R → AnalyticAt ℂ f X) (hK : ∀ X : V, ‖X‖ < R → ‖f X‖ ≤ K)
    (w : V) (ρ : ℝ≥0) (hρ : 0 < ρ) (hρw : (ρ : ℝ) * ‖w‖ < R) (n : ℕ) :
    ‖p n (fun _ => w)‖ ≤ K * ((ρ : ℝ)⁻¹) ^ n := by
  obtain ⟨heq, -⟩ := sourceCauchyLine_hasFPowerSeriesOnBall hp hAn w ρ hρ hρw
  have hval : p n (fun _ => w) =
      cauchyPowerSeries (f ∘ sourceCauchyLine w) 0 ρ n (fun _ => 1) := by
    rw [heq, FormalMultilinearSeries.compContinuousLinearMap_apply]
    congr 1
    funext i
    simp [sourceCauchyLine_apply]
  have hcirc : ∀ θ : ℝ, ‖(f ∘ sourceCauchyLine w) (circleMap 0 ρ θ)‖ ≤ K := by
    intro θ
    apply hK
    rw [sourceCauchyLine_apply, norm_smul, norm_circleMap_zero, NNReal.abs_eq]
    exact hρw
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hcirc 0)
  have hint : (∫ θ : ℝ in 0..2 * Real.pi, ‖(f ∘ sourceCauchyLine w) (circleMap 0 ρ θ)‖) ≤
      K * (2 * Real.pi) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
      (f := fun θ => ‖(f ∘ sourceCauchyLine w) (circleMap 0 ρ θ)‖) (C := K)
      (fun θ _ => by rw [norm_norm]; exact hcirc θ)
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at this
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)
  rw [hval]
  calc
    _ ≤ ‖cauchyPowerSeries (f ∘ sourceCauchyLine w) 0 ρ n‖ * ∏ _i : Fin n, ‖(1 : ℂ)‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖cauchyPowerSeries (f ∘ sourceCauchyLine w) 0 ρ n‖ := by simp
    _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi,
          ‖(f ∘ sourceCauchyLine w) (circleMap 0 ρ θ)‖) * |(ρ : ℝ)|⁻¹ ^ n :=
      norm_cauchyPowerSeries_le _ _ _ _
    _ ≤ ((2 * Real.pi)⁻¹ * (K * (2 * Real.pi))) * |(ρ : ℝ)|⁻¹ ^ n := by
      gcongr
    _ = K * ((ρ : ℝ)⁻¹) ^ n := by
      rw [NNReal.abs_eq]
      field_simp

/-- The diagonal power series of `f` at `0` sums to `f` on every closed ball of radius
`r < R`. -/
theorem sourceCauchy_hasSum_diag {f : V → ℂ} {p : FormalMultilinearSeries ℂ V ℂ}
    (hp : HasFPowerSeriesAt f p 0) {R r : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hAn : ∀ X : V, ‖X‖ < R → AnalyticAt ℂ f X) (A : V) (hA : ‖A‖ ≤ r) :
    HasSum (fun n => p n (fun _ => A)) (f A) := by
  have hR : 0 < R := hr.trans_lt hrR
  set ρ : ℝ≥0 := ⟨2 * R / (r + R), by positivity⟩ with hρdef
  have hρ1 : (1 : ℝ) < ρ := by
    show (1 : ℝ) < 2 * R / (r + R)
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hρw : (ρ : ℝ) * ‖A‖ < R := by
    calc
      (ρ : ℝ) * ‖A‖ ≤ ρ * r := mul_le_mul_of_nonneg_left hA ρ.2
      _ < R := by
        show 2 * R / (r + R) * r < R
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
  obtain ⟨-, hball⟩ := sourceCauchyLine_hasFPowerSeriesOnBall hp hAn A ρ (by
    exact_mod_cast (zero_lt_one.trans hρ1)) hρw
  have hmem : (1 : ℂ) ∈ Metric.eball (0 : ℂ) ρ := by
    rw [Metric.mem_eball, edist_zero_right, enorm_one]
    exact_mod_cast hρ1
  have := hball.hasSum hmem
  convert this using 1
  · funext n
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
    congr 1
    funext i
    simp [sourceCauchyLine_apply]
  · simp [sourceCauchyLine_apply]

/-- The sign attached to a boolean. -/
@[expose] def sourceCauchySign (b : Bool) : ℂ := if b then 1 else -1

/-- Sign orthogonality: the signed sum detects bijections. -/
theorem sourceCauchy_sum_sign_prod (n : ℕ) (f : Fin n → Fin n) :
    ∑ ε : Fin n → Bool, (∏ i, sourceCauchySign (ε i)) * ∏ j, sourceCauchySign (ε (f j)) =
      if Function.Bijective f then 2 ^ n else 0 := by
  classical
  have hfib : ∀ ε : Fin n → Bool, ∏ j, sourceCauchySign (ε (f j)) =
      ∏ i, sourceCauchySign (ε i) ^ (Finset.univ.filter (fun j => f j = i)).card := by
    intro ε
    rw [← Finset.prod_fiberwise Finset.univ f (fun j => sourceCauchySign (ε (f j)))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.1 hj).2]),
      Finset.prod_const]
  simp_rw [hfib, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b =>
    sourceCauchySign b * sourceCauchySign b ^ (Finset.univ.filter (fun j => f j = i)).card)]
  have hb : ∀ k : ℕ, ∑ b : Bool, sourceCauchySign b * sourceCauchySign b ^ k = 1 - (-1) ^ k := by
    intro k
    rw [Fintype.sum_bool]
    simp [sourceCauchySign]
    ring
  simp_rw [hb]
  split_ifs with hf
  · have hcard : ∀ i, (Finset.univ.filter (fun j => f j = i)).card = 1 := by
      intro i
      obtain ⟨j, hj⟩ := hf.2 i
      rw [Finset.card_eq_one]
      refine ⟨j, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hx => hf.1 (hx.trans hj.symm), fun hx => hx ▸ hj⟩
    simp_rw [hcard]
    norm_num
  · have hs : ¬ Function.Surjective f := fun h => hf (Finite.surjective_iff_bijective.1 h)
    simp only [Function.Surjective, not_forall, not_exists] at hs
    obtain ⟨i, hi⟩ := hs
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have : (Finset.univ.filter (fun j => f j = i)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun j _ => hi j
    rw [this]
    norm_num

/-- The sign polarization identity for a (not necessarily symmetric) multilinear map. -/
theorem sourceCauchy_polarization (n : ℕ) (L : ContinuousMultilinearMap ℂ (fun _ : Fin n => V) ℂ)
    (v : Fin n → V) :
    ∑ ε : Fin n → Bool,
        (∏ i, sourceCauchySign (ε i)) * L (fun _ => ∑ i, sourceCauchySign (ε i) • v i) =
      2 ^ n * ∑ σ : Equiv.Perm (Fin n), L (v ∘ σ) := by
  classical
  have hexp : ∀ ε : Fin n → Bool, L (fun _ => ∑ i, sourceCauchySign (ε i) • v i) =
      ∑ f : Fin n → Fin n, (∏ j, sourceCauchySign (ε (f j))) * L (v ∘ f) := by
    intro ε
    rw [L.map_sum (g := fun _ i => sourceCauchySign (ε i) • v i)]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [L.map_smul_univ (fun j => sourceCauchySign (ε (f j))) (fun j => v (f j)), smul_eq_mul]
    rfl
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, sourceCauchy_sum_sign_prod]
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun σ _ => ⇑σ)
    (fun σ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.bijective⟩)
    (fun a _ b _ h => Equiv.ext (congrFun h)) ?_ (fun _ _ => rfl)
  intro f hf
  exact ⟨Equiv.ofBijective f (Finset.mem_filter.1 hf).2, Finset.mem_univ _, rfl⟩

/-- The symmetrized ordered-tuple coefficients reproduce the diagonal of a multilinear map. -/
theorem sourceCauchy_symm_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin n => ι → ℂ) ℂ) (A : ι → ℂ) :
    ∑ e : Fin n → ι, ((n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
        L (fun i => Pi.single (e (σ i)) 1)) * ∏ i, A (e i) = L (fun _ => A) := by
  have hA : A = ∑ k, A k • (Pi.single k (1 : ℂ) : ι → ℂ) := by
    ext x
    simp [Pi.single_apply]
  have hL : L (fun _ => A) =
      ∑ e : Fin n → ι, (∏ i, A (e i)) * L (fun i => Pi.single (e i) 1) := by
    conv_lhs => rw [hA]
    rw [L.map_sum (g := fun _ k => A k • (Pi.single k (1 : ℂ) : ι → ℂ))]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [L.map_smul_univ (fun i => A (e i)) (fun i => Pi.single (e i) 1), smul_eq_mul]
  have hσ : ∀ σ : Equiv.Perm (Fin n), ∑ e : Fin n → ι,
      L (fun i => Pi.single (e (σ i)) 1) * ∏ i, A (e i) = L (fun _ => A) := by
    intro σ
    rw [hL]
    refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl ι)) _ _ (fun e => ?_)
    simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl, Function.comp_apply,
      id_eq]
    rw [mul_comm]
    congr 1
    exact (Equiv.prod_comp σ (fun i => A (e i))).symm
  calc
    _ = (n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ∑ e : Fin n → ι,
        L (fun i => Pi.single (e (σ i)) 1) * ∏ i, A (e i) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = L (fun _ => A) := by
      rw [Finset.sum_congr rfl (fun σ _ => hσ σ), Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      field_simp

/-- Bound on the symmetrized coefficient of order `n ≥ 1`: polarization, the Cauchy
estimate on the circle of radius `R/(2n)`, and `n^n/n! ≤ e^n`. -/
theorem sourceCauchy_coefficient_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℂ) → ℂ}
    {p : FormalMultilinearSeries ℂ (ι → ℂ) ℂ} (hp : HasFPowerSeriesAt f p 0)
    {R M factor : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hfac : 0 ≤ factor)
    (hAn : ∀ X : ι → ℂ, ‖X‖ < R → AnalyticAt ℂ f X)
    (hbd : ∀ X : ι → ℂ, ‖X‖ < R → ‖f X‖ ≤ M * factor) (n : ℕ) (hn : 1 ≤ n)
    (e : Fin n → ι) :
    ‖(n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), p n (fun i => Pi.single (e (σ i)) 1)‖ ≤
      (2 * Real.exp 1 * max M 1 / R) ^ n * factor := by
  have hn0 : (0 : ℝ) < n := by positivity
  set w : (Fin n → Bool) → ι → ℂ :=
    fun ε => ∑ i, sourceCauchySign (ε i) • (Pi.single (e i) (1 : ℂ) : ι → ℂ) with hw
  have hwn : ∀ ε, ‖w ε‖ ≤ n := by
    intro ε
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i, ‖sourceCauchySign (ε i) • (Pi.single (e i) (1 : ℂ) : ι → ℂ)‖ ≤ 1 := by
      intro i
      rw [norm_smul]
      have h1 : ‖sourceCauchySign (ε i)‖ = 1 := by unfold sourceCauchySign; split_ifs <;> simp
      have h2 : ‖(Pi.single (e i) (1 : ℂ) : ι → ℂ)‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_
        rw [Pi.single_apply]
        split_ifs <;> simp
      rw [h1, one_mul]
      exact h2
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => this i
      _ = n := by simp
  set ρ : ℝ≥0 := ⟨R / (2 * n), by positivity⟩ with hρdef
  have hρ : 0 < ρ := by
    change (0 : ℝ) < R / (2 * n)
    positivity
  have hterm : ∀ ε, ‖p n (fun _ => w ε)‖ ≤ (M * factor) * (2 * n / R) ^ n := by
    intro ε
    have hρw : (ρ : ℝ) * ‖w ε‖ < R := by
      change R / (2 * n) * ‖w ε‖ < R
      calc
        R / (2 * n) * ‖w ε‖ ≤ R / (2 * n) * n :=
          mul_le_mul_of_nonneg_left (hwn ε) (by positivity)
        _ = R / 2 := by field_simp
        _ < R := by linarith
    have := sourceCauchy_norm_diag_le hp hAn hbd (w ε) ρ hρ hρw n
    have hinv : ((ρ : ℝ))⁻¹ = 2 * n / R := by
      change (R / (2 * n))⁻¹ = 2 * n / R
      rw [inv_div]
    rwa [hinv] at this
  have hpol := sourceCauchy_polarization n (p n) (fun i => (Pi.single (e i) (1 : ℂ) : ι → ℂ))
  have hsum : ‖∑ σ : Equiv.Perm (Fin n), p n (fun i => Pi.single (e (σ i)) (1 : ℂ))‖ ≤
      (M * factor) * (2 * n / R) ^ n := by
    have hdef : ∑ σ : Equiv.Perm (Fin n), p n (fun i => Pi.single (e (σ i)) (1 : ℂ)) =
        (2 ^ n : ℂ)⁻¹ * ∑ ε : Fin n → Bool, (∏ i, sourceCauchySign (ε i)) * p n (fun _ => w ε) := by
      rw [hpol]
      field_simp
      rfl
    rw [hdef, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
    have hb : ∀ ε : Fin n → Bool, ‖(∏ i, sourceCauchySign (ε i)) * p n (fun _ => w ε)‖ ≤
        (M * factor) * (2 * n / R) ^ n := by
      intro ε
      rw [norm_mul, norm_prod]
      have : ∏ i, ‖sourceCauchySign (ε i)‖ = 1 :=
        Finset.prod_eq_one fun i _ => by unfold sourceCauchySign; split_ifs <;> simp
      rw [this, one_mul]
      exact hterm ε
    calc
      _ ≤ (2 ^ n : ℝ)⁻¹ * ∑ _ε : Fin n → Bool, (M * factor) * (2 * n / R) ^ n := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ε _ => hb ε)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
  have hfact : (n : ℝ) ^ n / n.factorial ≤ Real.exp 1 ^ n := by
    rw [Real.exp_one_pow]
    exact Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hMn : M ≤ max M 1 ^ n :=
    (le_max_left M 1).trans (le_self_pow₀ (le_max_right M 1) (by omega))
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * ((M * factor) * (2 * n / R) ^ n) := by gcongr
    _ = M * factor * (2 / R) ^ n * ((n : ℝ) ^ n / n.factorial) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      ring
    _ ≤ M * factor * (2 / R) ^ n * Real.exp 1 ^ n := by gcongr
    _ ≤ max M 1 ^ n * factor * (2 / R) ^ n * Real.exp 1 ^ n := by gcongr
    _ = _ := by
      rw [div_pow, div_pow, mul_pow, mul_pow]
      ring

/-- Taylor rows from analyticity and a uniform bound on a polydisc. -/
theorem sourceCauchy_taylorRows {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℂ) → ℂ)
    (R M factor r : ℝ) (hM : 0 ≤ M) (hfac : 0 ≤ factor) (hr : 0 ≤ r) (hrR : r < R)
    (hf0 : f 0 = 0) (hAn : ∀ X : ι → ℂ, ‖X‖ < R → AnalyticAt ℂ f X)
    (hbd : ∀ X : ι → ℂ, ‖X‖ < R → ‖f X‖ ≤ M * factor) :
    ∃ c : (m : ℕ) → (Fin (m + 1) → ι) → ℂ,
      (∀ m e, ‖c m e‖ ≤ (2 * Real.exp 1 * max M 1 / R) ^ (m + 1) * factor) ∧
      ∀ A : ι → ℂ, ‖A‖ ≤ r → f A = ∑' m, ∑ e : Fin (m + 1) → ι, c m e * ∏ i, A (e i) := by
  have hR : 0 < R := hr.trans_lt hrR
  obtain ⟨p, hp⟩ := hAn 0 (by simpa using hR)
  refine ⟨fun m e => (((m + 1).factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin (m + 1)),
    p (m + 1) (fun i => Pi.single (e (σ i)) 1)), ?_, ?_⟩
  · intro m e
    exact sourceCauchy_coefficient_bound hp hR hM hfac hAn hbd (m + 1) (by omega) e
  · intro A hA
    have hs := sourceCauchy_hasSum_diag hp hr hrR hAn A hA
    have h0 : p 0 (fun _ => A) = 0 := by rw [hp.coeff_zero]; exact hf0
    have hs' : HasSum (fun m => p (m + 1) (fun _ => A)) (f A) := by
      have := (hasSum_nat_add_iff' 1).2 hs
      simpa [h0] using this
    rw [← hs'.tsum_eq]
    congr 1
    funext m
    exact (sourceCauchy_symm_expansion (m + 1) (p (m + 1)) A).symm

end TiltedIsing.Impl.RG.Packet3

