-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusDilationPotential
public import TiltedIsing.Impl.RG.ReferenceUVTorusTheoremOne
public import TiltedIsing.Impl.RG.ReferenceUVTorusEmptyShellBand
import TiltedIsing.Impl.RG.ReferenceUVTorusBareEndpoint
import TiltedIsing.Impl.RG.ReferenceUVTorusContractionPairing
import Mathlib.Tactic

/-! # The reference torus coefficients at the infrared split, at fixed `L` (route (b))

The fixed-volume input (`hbase`/`hdiff` of the cutoff-limit helper) needs, at the infrared
index `h = j_L - 1` and the cutoffs `K n = h + n`, a uniform variation bound and a geometric
Cauchy bound for the source-order-`m ≥ 3` coefficient measures without surviving fermions. We
prove it by dilation: with `s = h + 3` and `L' = 2^s L ∈ (1, 2]`, the three lowest shells of the
band are empty (`referenceUV_torusCoefficient_irScale_eq`), the coefficient at `(L, h + 3)` is
the explicit multiple `referenceUV_dilationFactor r m 0 s = 2^{s(2-m)}` of the pushforward of the
coefficient at `(L', 0)` with the dilated potential (`referenceUV_torusCoefficient_dilate`), the
dilated potential satisfies the potential bounds with `L`-dependent constants
(`referenceUV_torusPotentialBounds_dilate`), and item 4 of the reference bounds at `L' ≥ 1`, scale `0`, gives
the bounds. All constants (`R`, `A`) depend on `L` and the constants of `v`; this is allowed by
the target, which is stated at fixed `L`.

## Statement
* Quantifiers: `m ≥ 3`; `L ≥ 1` with `Fact (0 < L)`; `v` with
  `ReferenceUVTorusPotentialBounds L κ vInf v₁ v₂ v` (any `κ, vInf, v₁, v₂`); `a : Fin m`; then
  `∃ R > 0, ∃ A θ, 0 ≤ θ < 1` with (i) `‖μ χ n r‖ R^r ≤ A` for all `χ n r` and (ii)
  `‖μ χ n' r - μ χ n r‖ R^r ≤ A θ^n` for all `χ`, `n ≤ n'`, `r`. Here
  `μ χ n r = referenceUV_torusCoefficient (r := r) L hL v χ Fin.elim0 (K n) h n (.inr a)`,
  `h = j_L - 1`, `K n = (h + n).toNat`; `‖·‖` is the total variation of the whole space.
  The premise `1 ≤ L` of the recorded form is kept but unused: the dilated side `L' ∈ (1, 2]`
  satisfies `L' ≥ 1` for every `L > 0`.
  Constant dependence: `R, A` depend on `L, m` and the potential constants (through the dilated
  constants), `θ = 3/4`. Premises: only the displayed ones; the potential bounds are used for
  continuity, the sup bound and the Hessian (all discharged inside).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.RG

private theorem scalarSeries_single_le {q : ℕ} (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (γ : ℝ≥0∞) (W : ℕ → (Fin q → Bool) → (Fin 0 → Bool × Bool) →
      VectorMeasure ((Fin 0 ⊕ Fin q) → ℝ × ℝ) ℂ)
    (r : ℕ) (χ : Fin q → Bool) (α : Fin 0 → Bool × Bool) (j : Fin q) :
    γ^r * (W r χ α).variation Set.univ ≤ referenceUV_uvScalarSeries L κ γ W := by
  have : Nonempty (Fin 0 ⊕ Fin q) := ⟨.inr j⟩
  let F (c : Fin q → Bool) (a : Fin 0 → Bool × Bool) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(W r c a).variation
  have h₀ : (W r χ α).variation Set.univ ≤ F χ α := by
    change (W r χ α).variation Set.univ ≤
      ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(W r χ α).variation
    rw [← lintegral_one]
    exact lintegral_mono (referenceUV_torusSteinerWeight_one_le L κ hκ)
  have h₁ : F χ α ≤ ∑ c, ∑ a, F c a :=
    (Finset.single_le_sum (f := F χ) (fun _ _ => zero_le) (Finset.mem_univ α)).trans
      (Finset.single_le_sum (f := fun c => ∑ a, F c a) (fun _ _ => zero_le) (Finset.mem_univ χ))
  exact (mul_le_mul' le_rfl (h₀.trans h₁)).trans (ENNReal.le_tsum
    (f := fun k => γ^k * ∑ c, ∑ a, ∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(W k c a).variation) r)

private theorem variation_smul_map_le {I : Type*} [Finite I] (s : ℤ) (F : ℝ)
    (X : VectorMeasure (I → ℝ × ℝ) ℂ) :
    ((F : ℂ) • X.map (referenceUV_outputContraction s)).variation univ ≤
      ENNReal.ofReal |F| * X.variation univ := by
  rw [VectorMeasure.variation_smul]
  have hψ := referenceUV_outputContraction_measurable (I := I) s
  have hm : (X.map (referenceUV_outputContraction s)).variation univ ≤ X.variation univ := by
    refine (VectorMeasure.variation_map_le (μ := X) (φ := referenceUV_outputContraction s)
      univ).trans ?_
    rw [Measure.map_apply hψ MeasurableSet.univ, preimage_univ]
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  refine mul_le_mul' (le_of_eq ?_) hm
  have hn : ‖(F : ℂ)‖₊ = (|F|).toNNReal := by
    ext
    rw [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, Real.coe_toNNReal _ (abs_nonneg F)]
  rw [hn]
  rfl

private theorem vmap_sub {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : VectorMeasure X ℂ) (f : X → Y) : (μ - ν).map f = μ.map f - ν.map f :=
  map_sub (VectorMeasure.mapGm (M := ℂ) f) μ ν

private theorem variation_zero_real {X : Type*} [MeasurableSpace X] :
    ((0 : VectorMeasure X ℂ).variation).real univ = 0 := by
  simp [Measure.real]

private theorem variation_real_le {X : Type*} [MeasurableSpace X] (μ : VectorMeasure X ℂ)
    {γ : ℝ} (hγ : 0 < γ) (r : ℕ) {T : ℝ≥0∞} (hT : T ≠ ⊤)
    (h : ENNReal.ofReal γ ^ r * μ.variation univ ≤ T) :
    μ.variation.real univ * γ ^ r ≤ T.toReal := by
  have hg : ENNReal.ofReal γ ^ r ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hγ).ne'
  have hfin : μ.variation univ ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top hg] at h
    exact hT (top_le_iff.mp h)
  have := ENNReal.toReal_mono hT h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hγ.le, mul_comm] at this

/-- The dilation factor at `f = 0` does not depend on the coupling order. -/
private theorem dilationFactor_succ (r q : ℕ) (hq : 1 ≤ q) (s : ℤ) :
    referenceUV_dilationFactor (r+1) q 0 s = referenceUV_dilationFactor r q 0 s := by
  unfold referenceUV_dilationFactor
  rw [show (4*(r+1)+2*q-0)/2 = (4*r+2*q-0)/2 + 2 by omega,
    show 2*(r+1)+q-1 = (2*r+q-1) + 2 by omega, pow_add, pow_add, pow_succ _ r]
  have h2 : (2 : ℝ)^s ≠ 0 := (referenceUV_two_zpow_pos s).ne'
  field_simp

private theorem dilationFactor_eq (r q : ℕ) (hq : 1 ≤ q) (s : ℤ) :
    referenceUV_dilationFactor r q 0 s = referenceUV_dilationFactor 0 q 0 s := by
  induction r with
  | zero => rfl
  | succ r ih => rw [dilationFactor_succ r q hq s, ih]

/-- **O2.** Uniform variation and geometric Cauchy bounds for the source-order-`m ≥ 3` reference
torus coefficients at the infrared split `h = j_L - 1`, at fixed `L`. -/
theorem referenceUV_torusCoefficient_infrared_variation_bounds {κ vInf v₁ v₂ : ℝ} {m : ℕ}
    (hm : 3 ≤ m) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (_hL₁ : 1 ≤ L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : ReferenceUVTorusPotentialBounds L κ vInf v₁ v₂ v)
    (a : Fin m) :
    let h := referenceDensityTorusIRScaleIndex L - 1
    let K := fun n : ℕ => (h + (n : ℤ)).toNat
    let μ := fun (χ : Fin m → Bool) n r => referenceUV_torusCoefficient (r := r) L hL v χ
      (Fin.elim0 : Fin 0 → Bool × Bool) (K n) h n (Sum.inr a)
    ∃ R : ℝ≥0, 0 < R ∧ ∃ A θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      (∀ χ n r, (μ χ n r).variation.real univ * (R : ℝ) ^ r ≤ A) ∧
      (∀ χ n n' r, n ≤ n' →
        (μ χ n' r - μ χ n r).variation.real univ * (R : ℝ) ^ r ≤ A * θ ^ n) := by
  intro h K μ
  set α0 : Fin 0 → Bool × Bool := Fin.elim0
  set s : ℤ := h + 3 with hs
  set L' := (2 : ℝ)^s * L
  have hl := referenceUV_two_zpow_pos s
  have hL' : 0 < L' := mul_pos hl hL
  have : Fact (0 < L') := ⟨hL'⟩
  -- the dilated side `L' ∈ (1, 2]`
  set t := Real.logb 2 L⁻¹
  have hsf : s = Int.floor t + 1 := by
    simp only [hs, h, referenceDensityTorusIRScaleIndex, t]; ring
  have h2t : (2 : ℝ)^t = L⁻¹ := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have hL'₁ : 1 ≤ L' := by
    have hlt : (2 : ℝ)^t < (2 : ℝ)^s := by
      rw [← Real.rpow_intCast, hsf]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        (by push_cast; exact Int.lt_floor_add_one t)
    rw [h2t] at hlt
    have := mul_lt_mul_of_pos_right hlt hL
    rw [inv_mul_cancel₀ hL.ne'] at this
    exact this.le
  have hL'₂ : L' ≤ 2 := by
    have hle : (2 : ℝ)^(Int.floor t) ≤ L⁻¹ := by
      rw [← h2t, ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le t)
    have : L' = 2 * ((2 : ℝ)^(Int.floor t) * L) := by
      simp only [L', hsf, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hle hL.le
    rw [inv_mul_cancel₀ hL.ne'] at this
    linarith
  -- Item 4 of the reference bounds on the dilated torus
  have hsmall : Real.sqrt 1000 * (1/10000 : ℝ) ≤ 1/64 := by
    have : Real.sqrt 1000 ≤ 32 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  obtain ⟨κT, hκT, ρ, hρ, H⟩ := referenceUV_theoremOne_item4 (1/10000) (by norm_num) hsmall
  set v' := referenceUV_dilatedPotential L hL s v
  obtain ⟨vI, w₁, w₂, hvI, hw₁, hw₂, hv'⟩ :=
    referenceUV_torusPotentialBounds_dilate L hL s κ vInf v₁ v₂ v hv κT hκT.le
  obtain ⟨γ₀, hγ₀, A, hA, H4⟩ := H vI w₁ w₂ hvI hw₁ hw₂
  set g := ENNReal.ofReal γ₀
  have H4' := fun M => (H4 L' hL' hL'₁ v' hv' M γ₀ hγ₀.le le_rfl).2
  have hv'c : Continuous v' := hv'.continuous
  -- base and difference bounds on the dilated torus
  have hdiffL' : ∀ (M n₀ p r : ℕ) (χ : Fin m → Bool), n₀ + p ≤ M →
      g^r * (referenceUV_torusCoefficient (r := r) L' hL' v' χ α0 M 0 (n₀+p) (.inr a) -
        referenceUV_torusCoefficient (r := r) L' hL' v' χ α0 M 0 n₀ (.inr a)).variation univ ≤
        ENNReal.ofReal (ρ⁻¹^m) * A * (3/4 : ℝ≥0∞)^n₀ := by
    intro M n₀ p r χ hnp
    exact (scalarSeries_single_le L' κT hκT.le g (fun r χ α =>
      referenceUV_torusCoefficient (r := r) L' hL' v' χ α M 0 (n₀+p) (.inr a) -
        referenceUV_torusCoefficient (r := r) L' hL' v' χ α M 0 n₀ (.inr a)) r χ α0 a).trans
      (H4' M n₀ p m hnp hm a)
  have hbaseL' : ∀ (M p r : ℕ) (χ : Fin m → Bool), p ≤ M →
      g^r * (referenceUV_torusCoefficient (r := r) L' hL' v' χ α0 M 0 p (.inr a)).variation univ ≤
        ENNReal.ofReal (ρ⁻¹^m) * A := by
    intro M p r χ hp
    have H0 := hdiffL' M 0 p r χ (by omega)
    rw [referenceUV_torusCoefficient_emptyBand_zero_of_two_vertices (by omega) L' hL' v' hv'c
      χ α0 M 0 (.inr a), sub_zero, zero_add, pow_zero, mul_one] at H0
    exact H0
  -- the dilation identity at the infrared split
  have hident : ∀ (r : ℕ) (χ : Fin m → Bool) (M n : ℕ), 3 ≤ n → h + (n : ℤ) ≤ M →
      referenceUV_torusCoefficient (r := r) L hL v χ α0 M h n (.inr a) =
        (referenceUV_dilationFactor r m 0 s : ℂ) •
          (referenceUV_torusCoefficient (r := r) L' hL' v' χ α0 ((M : ℤ) - s).toNat 0 (n - 3)
            (.inr a)).map (referenceUV_outputContraction s) := by
    intro r χ M n hn hM
    have hir := referenceUV_torusCoefficient_irScale_eq (r := r) L hL v χ α0 M n hn (.inr a)
    simp only at hir
    rw [hir]
    have hMs : (((M : ℤ) - s).toNat : ℤ) + s = M := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have hd := referenceUV_torusCoefficient_dilate (r := r) L hL s hL' v hv.continuous vInf
      hv.supNorm M (((M : ℤ) - s).toNat) hMs s (n - 3) χ α0 (.inr a)
    rw [sub_self] at hd
    exact hd
  -- the vanishing below the first non-empty shell
  have hzero : ∀ (r : ℕ) (χ : Fin m → Bool) (M n : ℕ), n ≤ 3 →
      referenceUV_torusCoefficient (r := r) L hL v χ α0 M h n (.inr a) = 0 := by
    intro r χ M n hn
    have hd : L * (2 : ℝ)^(h + (n : ℕ)) ≤ 2 := by
      calc L * (2 : ℝ)^(h + (n : ℕ)) ≤ L * (2 : ℝ)^s :=
            mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) hL.le
        _ = L' := by ring
        _ ≤ 2 := hL'₂
    have He := referenceUV_torusCoefficient_eq_of_emptyShells (r := r) L hL v χ α0 M h n 0 hd
      (.inr a)
    rw [add_zero] at He
    rw [He, referenceUV_torusCoefficient_emptyBand_zero_of_two_vertices (by omega) L hL v
      hv.continuous χ α0 M _ (.inr a)]
  -- constants
  set F₀ := referenceUV_dilationFactor 0 m 0 s
  have hF : ∀ r, referenceUV_dilationFactor r m 0 s = F₀ := fun r =>
    dilationFactor_eq r m (by omega) s
  set T : ℝ≥0∞ := ENNReal.ofReal |F₀| * (ENNReal.ofReal (ρ⁻¹^m) * A)
  have hT : T ≠ ⊤ := by unfold T; finiteness
  have hγpos : 0 < γ₀ := hγ₀
  refine ⟨⟨γ₀, hγ₀.le⟩, hγ₀, T.toReal * (64/27), 3/4, by norm_num, by norm_num, ?_, ?_⟩
  · intro χ n r
    have hT0 : 0 ≤ T.toReal := ENNReal.toReal_nonneg
    by_cases hn : 3 ≤ n
    · have hKn : h + (n : ℤ) ≤ (K n : ℤ) := Int.self_le_toNat _
      change (referenceUV_torusCoefficient (r := r) L hL v χ α0 (K n) h n (.inr a)).variation.real
        univ * γ₀ ^ r ≤ _
      rw [hident r χ (K n) n hn hKn, hF r]
      refine (variation_real_le _ hγpos r hT ?_).trans (by nlinarith)
      refine (mul_le_mul' le_rfl (variation_smul_map_le s F₀ _)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul' le_rfl (hbaseL' _ _ r χ (by omega))
    · change (referenceUV_torusCoefficient (r := r) L hL v χ α0 (K n) h n (.inr a)).variation.real
        univ * γ₀ ^ r ≤ _
      rw [hzero r χ (K n) n (by omega)]
      rw [variation_zero_real, zero_mul]
      positivity
  · intro χ n n' r hnn'
    have hT0 : 0 ≤ T.toReal := ENNReal.toReal_nonneg
    have hθ : (0 : ℝ) ≤ (3/4 : ℝ)^n := by positivity
    by_cases hn' : 3 ≤ n'
    · have hKn' : h + (n' : ℤ) ≤ (K n' : ℤ) := Int.self_le_toNat _
      by_cases hn : 3 ≤ n
      · have hKn : h + (n : ℤ) ≤ (K n : ℤ) := Int.self_le_toNat _
        have hamb := referenceUV_torusCoefficient_eq_of_ambient (r := r) L hL v χ α0 (K n) (K n')
          h n hKn (by omega) (.inr a)
        change (referenceUV_torusCoefficient (r := r) L hL v χ α0 (K n') h n' (.inr a) -
          referenceUV_torusCoefficient (r := r) L hL v χ α0 (K n) h n (.inr a)).variation.real
            univ * γ₀ ^ r ≤ _
        rw [hamb, hident r χ (K n') n' hn' hKn', hident r χ (K n') n hn (by omega), hF r,
          ← smul_sub, ← vmap_sub]
        change ((F₀ : ℂ) • (VectorMeasure.map (referenceUV_torusCoefficient (r := r) L' hL' v' χ
          α0 ((K n' : ℤ) - s).toNat 0 (n' - 3) (.inr a) - referenceUV_torusCoefficient (r := r)
            L' hL' v' χ α0 ((K n' : ℤ) - s).toNat 0 (n - 3) (.inr a))
              (referenceUV_outputContraction s))).variation.real univ * γ₀ ^ r ≤ _
        have hD := hdiffL' (((K n' : ℤ) - s).toNat) (n - 3) (n' - n) r χ (by omega)
        rw [show n - 3 + (n' - n) = n' - 3 by omega] at hD
        have hfin : ENNReal.ofReal |F₀| * (ENNReal.ofReal (ρ⁻¹^m) * A * (3/4 : ℝ≥0∞)^(n-3)) ≠ ⊤ :=
          by finiteness
        refine (variation_real_le _ hγpos r hfin ?_).trans (le_of_eq ?_)
        · refine (mul_le_mul' le_rfl (variation_smul_map_le s F₀ _)).trans ?_
          rw [mul_left_comm]
          exact mul_le_mul' le_rfl hD
        · have h34 : (3/4 : ℝ)^n = (3/4 : ℝ)^(n-3) * (27/64) := by
            rw [show n = (n - 3) + 3 by omega, pow_add]; norm_num
          have h34' : (3/4 : ℝ≥0∞).toReal = 3/4 := by norm_num [ENNReal.toReal_div]
          simp only [T, ENNReal.toReal_mul, ENNReal.toReal_pow, h34',
            ENNReal.toReal_ofReal (abs_nonneg _),
            ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ ρ⁻¹^m), h34]
          ring
      · have hz := hzero r χ (K n) n (by omega)
        change (referenceUV_torusCoefficient (r := r) L hL v χ α0 (K n') h n' (.inr a) -
          referenceUV_torusCoefficient (r := r) L hL v χ α0 (K n) h n (.inr a)).variation.real
            univ * γ₀ ^ r ≤ _
        rw [hz, sub_zero, hident r χ (K n') n' hn' hKn', hF r]
        refine (variation_real_le _ hγpos r hT ?_).trans ?_
        · refine (mul_le_mul' le_rfl (variation_smul_map_le s F₀ _)).trans ?_
          rw [mul_left_comm]
          exact mul_le_mul' le_rfl (hbaseL' _ _ r χ (by omega))
        · have h1 : (27/64 : ℝ) ≤ (3/4 : ℝ)^n := by
            calc (27/64 : ℝ) = (3/4)^3 := by norm_num
              _ ≤ (3/4)^n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          nlinarith
    · change (referenceUV_torusCoefficient (r := r) L hL v χ α0 (K n') h n' (.inr a) -
        referenceUV_torusCoefficient (r := r) L hL v χ α0 (K n) h n (.inr a)).variation.real
          univ * γ₀ ^ r ≤ _
      rw [hzero r χ (K n') n' (by omega), hzero r χ (K n) n (by omega), sub_zero]
      rw [variation_zero_real, zero_mul]
      positivity

end TiltedIsing.Impl.RG
