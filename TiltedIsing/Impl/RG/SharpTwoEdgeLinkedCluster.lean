-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesExponentialPolarization
public import TiltedIsing.Impl.RG.FirstSourcesExternalLog
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! # The linked-cluster identity for two sources and a repeated coupling

§5.7.3 [`sec:height-gaussianity`]; §5.7.2 [`sec:height-covariance`]. For two source insertions and `r`
labelled copies of the interaction, the squarefree logarithmic moment
coefficient equals `r!` times the `r`-th Taylor coefficient, in the coupling,
of the connected two-source series
`w_{ab} w_∅⁻¹ - w_a w_b w_∅⁻²`, where `w_x(g) = Σ_n gⁿ/n! · m(x, n)`.
The two source labels are moved into the coefficient ring
`ℂ[s,t]/(s², t²)` (nested dual numbers); the interaction labels are
handled by the existing factorial polarization.
-/

@[expose] public section

open PowerSeries

namespace TiltedIsing.Impl.RG

namespace LinkedCluster

/-- The coefficient ring `ℂ[s,t]/(s², t²)`. -/
abbrev DD := DualNumber (DualNumber ℂ)

/-- The first source variable `s`. -/
noncomputable def sD : DD := TrivSqZeroExt.inr 1
/-- The second source variable `t`. -/
noncomputable def tD : DD := TrivSqZeroExt.inl (TrivSqZeroExt.inr 1)

/-- The coefficient of `s t`. -/
noncomputable def stc : DD →ₗ[ℂ] ℂ where
  toFun z := z.snd.snd
  map_add' x y := by simp [TrivSqZeroExt.snd_add]
  map_smul' c x := by simp [TrivSqZeroExt.snd_smul]

theorem stc_apply (z : DD) : stc z = z.snd.snd := rfl

theorem sD_mul_self : sD * sD = 0 := by
  ext <;> simp [sD, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]
theorem tD_mul_self : tD * tD = 0 := by
  ext <;> simp [tD, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]
theorem stc_algebraMap (c : ℂ) : stc (algebraMap ℂ DD c) = 0 := by
  rw [stc_apply, TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_zero]
theorem stc_one : stc 1 = 0 := by simpa using stc_algebraMap 1
theorem stc_sD : stc sD = 0 := by simp [stc_apply, sD]
theorem stc_tD : stc tD = 0 := by simp [stc_apply, tD]
theorem stc_sD_mul_tD : stc (sD * tD) = 1 := by
  simp [stc_apply, sD, tD, TrivSqZeroExt.snd_mul]
theorem stc_mul_algebraMap (e : DD) (c : ℂ) : stc (e * algebraMap ℂ DD c) = c * stc e := by
  rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-! ### Truncated geometric series in one formal variable -/

theorem coeff_mul_eq_zero_of_dvd_pow {h u : ℂ⟦X⟧} (hu : constantCoeff u = 0) {r M : ℕ}
    (hr : r < M) : coeff r (h * u ^ M) = 0 := by
  obtain ⟨v, rfl⟩ := X_dvd_iff.mpr hu
  rw [mul_pow, mul_left_comm, coeff_X_pow_mul', if_neg (by omega)]

theorem coeff_mul_geom_eq_inv {h x : ℂ⟦X⟧} (hx : constantCoeff x = 0) {r M : ℕ} (hr : r < M) :
    coeff r (h * ∑ j ∈ Finset.range M, (-x) ^ j) = coeff r (h * (1 + x)⁻¹) := by
  have hw : constantCoeff (1 + x) ≠ 0 := by simp [hx]
  have hg := geom_sum_mul_neg (-x) M
  have hsum : (∑ j ∈ Finset.range M, (-x) ^ j) = (1 - (-x) ^ M) * (1 + x)⁻¹ := by
    have h1 : (1 : ℂ⟦X⟧) - -x = 1 + x := by ring
    rw [h1] at hg
    calc _ = (∑ j ∈ Finset.range M, (-x) ^ j) * ((1 + x) * (1 + x)⁻¹) := by
            rw [PowerSeries.mul_inv_cancel _ hw, mul_one]
      _ = _ := by rw [← mul_assoc, hg]
  have hu : constantCoeff (-x) = 0 := by simp [hx]
  rw [hsum, show h * ((1 - (-x) ^ M) * (1 + x)⁻¹) = h * (1 + x)⁻¹ - (h * (1 + x)⁻¹) * (-x) ^ M by
    ring, map_sub, coeff_mul_eq_zero_of_dvd_pow hu hr, sub_zero]

/-- The weighted truncated geometric identity. -/
theorem weighted_geom_mul_sq (u : ℂ⟦X⟧) (M : ℕ) :
    (∑ j ∈ Finset.range M, ((j : ℂ⟦X⟧) + 1) * u ^ j) * (1 - u) ^ 2 =
      1 - ((M : ℂ⟦X⟧) + 1) * u ^ M + (M : ℂ⟦X⟧) * u ^ (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    ring

theorem coeff_mul_weightedGeom_eq_inv_sq {h x : ℂ⟦X⟧} (hx : constantCoeff x = 0) {r M : ℕ}
    (hr : r < M) :
    coeff r (h * ∑ j ∈ Finset.range M, ((j : ℂ⟦X⟧) + 1) * (-x) ^ j) =
      coeff r (h * ((1 + x)⁻¹) ^ 2) := by
  have hw : constantCoeff (1 + x) ≠ 0 := by simp [hx]
  have hu : constantCoeff (-x) = 0 := by simp [hx]
  have hg := weighted_geom_mul_sq (-x) M
  have h1 : (1 : ℂ⟦X⟧) - -x = 1 + x := by ring
  rw [h1] at hg
  have hinv : (1 + x) ^ 2 * ((1 + x)⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, PowerSeries.mul_inv_cancel _ hw, one_pow]
  have hsum : (∑ j ∈ Finset.range M, ((j : ℂ⟦X⟧) + 1) * (-x) ^ j) =
      (1 - ((M : ℂ⟦X⟧) + 1) * (-x) ^ M + (M : ℂ⟦X⟧) * (-x) ^ (M + 1)) * ((1 + x)⁻¹) ^ 2 := by
    rw [← hg, mul_assoc, hinv, mul_one]
  rw [hsum, show h * ((1 - ((M : ℂ⟦X⟧) + 1) * (-x) ^ M + (M : ℂ⟦X⟧) * (-x) ^ (M + 1)) *
      ((1 + x)⁻¹) ^ 2) = h * ((1 + x)⁻¹) ^ 2 -
        (h * ((1 + x)⁻¹) ^ 2 * ((M : ℂ⟦X⟧) + 1)) * (-x) ^ M +
        (h * ((1 + x)⁻¹) ^ 2 * (M : ℂ⟦X⟧)) * (-x) ^ (M + 1) by ring,
    map_add, map_sub, coeff_mul_eq_zero_of_dvd_pow hu hr,
    coeff_mul_eq_zero_of_dvd_pow hu (by omega : r < M + 1), sub_zero, add_zero]

/-! ### The source components in the nilpotent coefficient algebra -/

/-- Scalar power series as `DD`-valued power series. -/
noncomputable abbrev toD : ℂ⟦X⟧ →+* DD⟦X⟧ := PowerSeries.map (algebraMap ℂ DD)

theorem stc_coeff_toD (h : ℂ⟦X⟧) (r : ℕ) : stc (coeff r (toD h)) = 0 := by
  rw [coeff_map, stc_algebraMap]

theorem stc_coeff_C_mul_toD (e : DD) (h : ℂ⟦X⟧) (r : ℕ) :
    stc (coeff r (C e * toD h)) = coeff r h * stc e := by
  rw [coeff_C_mul, coeff_map, stc_mul_algebraMap]

/-- The binomial expansion with a nilpotent increment of cube zero. -/
theorem add_pow_of_cube_zero {T : Type*} [CommRing T] (Y N : T) (hN : N ^ 3 = 0) (k : ℕ) :
    (Y + N) ^ k = Y ^ k + (k : T) * (Y ^ (k - 1) * N) +
      ((k.choose 2 : ℕ) : T) * (Y ^ (k - 2) * N ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    rcases k with _ | _ | m
    · simp
    · simp
      ring
    · have hc : ((m + 1 + 1 + 1).choose 2 : ℕ) = (m + 1 + 1).choose 2 + (m + 1 + 1) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
        ring
      rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega,
        show m + 1 + 1 + 1 - 1 = m + 1 + 1 by omega, show m + 1 + 1 + 1 - 2 = m + 1 by omega, hc]
      push_cast
      linear_combination (((m + 1 + 1).choose 2 : ℕ) : T) * Y ^ m * hN

theorem choose_two_mul_two (n : ℕ) : n.choose 2 * 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_mul, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      ring

theorem coeff_neg_pow_mul (h y : ℂ⟦X⟧) (j r : ℕ) :
    coeff r (h * (-y) ^ j) = (-1 : ℂ) ^ j * coeff r (y ^ j * h) := by
  rw [neg_pow, show ((-1 : ℂ⟦X⟧)) ^ j = C ((-1 : ℂ) ^ j) by simp, mul_left_comm, coeff_C_mul,
    mul_comm h]

/-- The `s t` component of the truncated logarithm of the nilpotent-source
series is the connected two-source series. -/
theorem stc_coeff_truncatedLog (w1 wa wb wab : ℂ⟦X⟧) (hw : constantCoeff w1 = 1)
    (r K : ℕ) (hK : r + 2 ≤ K) :
    stc (coeff r (∑ k ∈ (Finset.range (K + 1)).erase 0, (((-1 : ℂ) ^ (k - 1)) / (k : ℂ)) •
      ((toD w1 + C sD * toD wa + C tD * toD wb + C (sD * tD) * toD wab) - 1) ^ k)) =
      coeff r (wab * w1⁻¹ - wa * wb * (w1⁻¹) ^ 2) := by
  set y := w1 - 1 with hydef
  have hy : constantCoeff y = 0 := by simp [hydef, hw]
  set Y : DD⟦X⟧ := toD y
  set N : DD⟦X⟧ := C sD * toD wa + C tD * toD wb + C (sD * tD) * toD wab
  have hWY : (toD w1 + C sD * toD wa + C tD * toD wb + C (sD * tD) * toD wab) - 1 = Y + N := by
    simp only [Y, N, hydef, map_sub, map_one]
    ring
  have hS : (C sD : DD⟦X⟧) * C sD = 0 := by rw [← map_mul, sD_mul_self, map_zero]
  have hT : (C tD : DD⟦X⟧) * C tD = 0 := by rw [← map_mul, tD_mul_self, map_zero]
  have hST : (C (sD * tD) : DD⟦X⟧) = C sD * C tD := map_mul _ _ _
  have hN2 : N ^ 2 = C (sD * tD) * toD (2 * (wa * wb)) := by
    simp only [N, hST, map_mul, map_ofNat]
    linear_combination (toD wa ^ 2 + 2 * toD wa * toD wab * C tD + toD wab ^ 2 * C tD ^ 2) * hS +
      (toD wb ^ 2 + 2 * toD wb * toD wab * C sD) * hT
  have hN3 : N ^ 3 = 0 := by
    rw [pow_succ, hN2]
    simp only [N, hST]
    linear_combination (C tD * toD wa * toD (2 * (wa * wb)) +
      C tD ^ 2 * toD wab * toD (2 * (wa * wb))) * hS +
      (C sD * toD wb * toD (2 * (wa * wb))) * hT
  let Φ : DD⟦X⟧ → ℂ := fun F => stc (coeff r F)
  have hΦ (F : DD⟦X⟧) : Φ F = stc (coeff r F) := rfl
  have hΦadd (F G : DD⟦X⟧) : Φ (F + G) = Φ F + Φ G := by simp only [hΦ, map_add]
  have hΦsmul (c : ℂ) (F : DD⟦X⟧) : Φ (c • F) = c * Φ F := by
    rw [hΦ, hΦ, coeff_smul, map_smul, smul_eq_mul]
  have hΦnat (k : ℕ) (F : DD⟦X⟧) : Φ ((k : DD⟦X⟧) * F) = (k : ℂ) * Φ F := by
    rw [← hΦsmul, ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul]
  have hY (j : ℕ) : Φ (Y ^ j) = 0 := by
    rw [hΦ, ← map_pow, stc_coeff_toD]
  have hYN (j : ℕ) : Φ (Y ^ j * N) = coeff r (y ^ j * wab) := by
    have e : Y ^ j * N = C sD * toD (y ^ j * wa) + C tD * toD (y ^ j * wb) +
        C (sD * tD) * toD (y ^ j * wab) := by
      simp only [Y, N, map_mul, map_pow]
      ring
    rw [e, hΦadd, hΦadd, hΦ, hΦ, hΦ, stc_coeff_C_mul_toD, stc_coeff_C_mul_toD,
      stc_coeff_C_mul_toD, stc_sD, stc_tD, stc_sD_mul_tD]
    ring
  have hYN2 (j : ℕ) : Φ (Y ^ j * N ^ 2) = 2 * coeff r (y ^ j * (wa * wb)) := by
    have e : Y ^ j * N ^ 2 = C (sD * tD) * toD (2 * (y ^ j * (wa * wb))) := by
      rw [hN2]
      simp only [Y, map_mul, map_pow, map_ofNat]
      ring
    rw [e, hΦ, stc_coeff_C_mul_toD, stc_sD_mul_tD, mul_one]
    rw [show (2 : ℂ⟦X⟧) = C 2 from (map_ofNat C 2).symm, coeff_C_mul]
  have hk (k : ℕ) : Φ ((Y + N) ^ k) = (k : ℂ) * coeff r (y ^ (k - 1) * wab) +
      ((k.choose 2 : ℕ) : ℂ) * (2 * coeff r (y ^ (k - 2) * (wa * wb))) := by
    rw [add_pow_of_cube_zero Y N hN3 k, hΦadd, hΦadd, hY, hΦnat, hΦnat, hYN, hYN2, zero_add]
  rw [hWY]
  change Φ _ = _
  have hsum (s : Finset ℕ) (c : ℕ → ℂ) (F : ℕ → DD⟦X⟧) :
      Φ (∑ k ∈ s, c k • F k) = ∑ k ∈ s, c k * Φ (F k) := by
    simp only [hΦ, map_sum, coeff_smul, map_smul, smul_eq_mul]
  rw [hsum]
  simp_rw [hk]
  have hindex : (Finset.range (K + 1)).erase 0 =
      (Finset.range K).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hk, hm⟩
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [hindex, Finset.sum_map]
  have hterm (j : ℕ) :
      ((-1 : ℂ) ^ (Nat.succ j - 1) / (Nat.succ j : ℂ)) *
        ((Nat.succ j : ℂ) * coeff r (y ^ (Nat.succ j - 1) * wab) +
          (((Nat.succ j).choose 2 : ℕ) : ℂ) * (2 * coeff r (y ^ (Nat.succ j - 2) * (wa * wb)))) =
        (-1 : ℂ) ^ j * coeff r (y ^ j * wab) +
          (-1 : ℂ) ^ j * ((j : ℂ) * coeff r (y ^ (j - 1) * (wa * wb))) := by
    have hj : ((Nat.succ j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hc : (((Nat.succ j).choose 2 : ℕ) : ℂ) * 2 = (Nat.succ j : ℂ) * (j : ℂ) := by
      have := choose_two_mul_two (Nat.succ j)
      rw [Nat.succ_sub_one] at this
      exact_mod_cast this
    simp only [Nat.succ_sub_one, show Nat.succ j - 2 = j - 1 by omega]
    set a := coeff r (y ^ j * wab)
    set b := coeff r (y ^ (j - 1) * (wa * wb))
    rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hj,
      show (((Nat.succ j).choose 2 : ℕ) : ℂ) * (2 * b) = ((Nat.succ j : ℂ) * (j * b)) by
        rw [← mul_assoc, hc, mul_assoc],
      ← mul_assoc ((-1 : ℂ) ^ j / _), div_mul_cancel₀ _ hj]
  simp_rw [Function.Embedding.coeFn_mk, hterm]
  rw [Finset.sum_add_distrib]
  have hfirst : (∑ j ∈ Finset.range K, (-1 : ℂ) ^ j * coeff r (y ^ j * wab)) =
      coeff r (wab * w1⁻¹) := by
    have h1 : (1 : ℂ⟦X⟧) + y = w1 := by rw [hydef]; ring
    rw [← h1, ← coeff_mul_geom_eq_inv hy (by omega : r < K), Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => (coeff_neg_pow_mul wab y j r).symm
  obtain ⟨M, rfl⟩ : ∃ M, K = M + 1 := ⟨K - 1, by omega⟩
  have hsecond : (∑ j ∈ Finset.range (M + 1),
      (-1 : ℂ) ^ j * ((j : ℂ) * coeff r (y ^ (j - 1) * (wa * wb)))) =
      -coeff r (wa * wb * (w1⁻¹) ^ 2) := by
    have h1 : (1 : ℂ⟦X⟧) + y = w1 := by rw [hydef]; ring
    rw [Finset.sum_range_succ', ← h1,
      ← coeff_mul_weightedGeom_eq_inv_sq hy (by omega : r < M), Finset.mul_sum, map_sum,
      ← Finset.sum_neg_distrib]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro i _
    have hC : ((i : ℂ⟦X⟧) + 1) = C ((i : ℂ) + 1) := by simp
    rw [hC, show wa * wb * (C ((i : ℂ) + 1) * (-y) ^ i) =
      C ((i : ℂ) + 1) * (wa * wb * (-y) ^ i) by ring, coeff_C_mul, coeff_neg_pow_mul]
    push_cast
    ring
  rw [hfirst, hsecond, map_sub]
  ring

/-! ### Moving the two source labels into the coefficient algebra -/

variable {r : ℕ}

/-- Restriction of a multi-index to the interaction labels. -/
noncomputable def restrictR (α : (Fin 2 ⊕ Fin r) →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.comapDomain Sum.inr α (fun _ _ _ _ h => Sum.inr_injective h)

@[simp] theorem restrictR_apply (α : (Fin 2 ⊕ Fin r) →₀ ℕ) (j : Fin r) :
    restrictR α j = α (Sum.inr j) := rfl

theorem restrictR_add (α β : (Fin 2 ⊕ Fin r) →₀ ℕ) :
    restrictR (α + β) = restrictR α + restrictR β := by
  ext j
  simp

theorem restrictR_zero : restrictR (0 : (Fin 2 ⊕ Fin r) →₀ ℕ) = 0 := by
  ext j
  simp

/-- The multiplicative map sending the two source labels to `s` and `t`. -/
noncomputable def sourceLabelMonoidHom :
    Multiplicative ((Fin 2 ⊕ Fin r) →₀ ℕ) →* AddMonoidAlgebra DD (Fin r →₀ ℕ) where
  toFun α := AddMonoidAlgebra.single (restrictR (Multiplicative.toAdd α))
    (sD ^ (Multiplicative.toAdd α (Sum.inl 0)) * tD ^ (Multiplicative.toAdd α (Sum.inl 1)))
  map_one' := by
    simp only [toAdd_one, restrictR_zero, Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one]
    rfl
  map_mul' α β := by
    simp only [toAdd_mul, Finsupp.coe_add, Pi.add_apply, restrictR_add,
      AddMonoidAlgebra.single_mul_single, pow_add]
    congr 1
    ring

/-- The algebra map moving the two source labels into the coefficients. -/
noncomputable def sourceLabelAlgHom :
    AddMonoidAlgebra ℂ ((Fin 2 ⊕ Fin r) →₀ ℕ) →ₐ[ℂ] AddMonoidAlgebra DD (Fin r →₀ ℕ) :=
  AddMonoidAlgebra.lift ℂ _ _ sourceLabelMonoidHom

theorem sourceLabelAlgHom_single (α : (Fin 2 ⊕ Fin r) →₀ ℕ) (c : ℂ) :
    sourceLabelAlgHom (AddMonoidAlgebra.single α c) =
      AddMonoidAlgebra.single (restrictR α) (c • (sD ^ (α (Sum.inl 0)) * tD ^ (α (Sum.inl 1)))) := by
  rw [sourceLabelAlgHom, AddMonoidAlgebra.lift_single]
  change c • AddMonoidAlgebra.single _ _ = _
  rw [AddMonoidAlgebra.smul_single]
  rfl

theorem stc_sD_pow_mul_tD_pow (a b : ℕ) :
    stc (sD ^ a * tD ^ b) = if a = 1 ∧ b = 1 then 1 else 0 := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
    simp [pow_succ, sD_mul_self, tD_mul_self, stc_one, stc_sD, stc_tD, stc_sD_mul_tD, mul_assoc]

theorem sourceLabel_coeff_full (Q : AddMonoidAlgebra ℂ ((Fin 2 ⊕ Fin r) →₀ ℕ)) :
    stc ((sourceLabelAlgHom Q).coeff (firstSourceLabelDegree (Finset.univ : Finset (Fin r)))) =
      Q.coeff (firstSourceLabelDegree (Finset.univ : Finset (Fin 2 ⊕ Fin r))) := by
  classical
  induction Q using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, hf, hg,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | single α c =>
    rw [sourceLabelAlgHom_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    have hfull : ∀ v : Fin 2 ⊕ Fin r,
        firstSourceLabelDegree (Finset.univ : Finset (Fin 2 ⊕ Fin r)) v = 1 := by
      intro v
      simp
    by_cases hα : α = firstSourceLabelDegree (Finset.univ : Finset (Fin 2 ⊕ Fin r))
    · subst hα
      have hR : restrictR (firstSourceLabelDegree (Finset.univ : Finset (Fin 2 ⊕ Fin r))) =
          firstSourceLabelDegree (Finset.univ : Finset (Fin r)) := by
        ext j
        simp
      rw [if_pos hR, if_pos rfl, map_smul, stc_sD_pow_mul_tD_pow, hfull, hfull]
      simp
    · rw [if_neg hα]
      by_cases hR : restrictR α = firstSourceLabelDegree (Finset.univ : Finset (Fin r))
      · rw [if_pos hR, map_smul, stc_sD_pow_mul_tD_pow, if_neg, smul_zero]
        rintro ⟨h0, h1⟩
        apply hα
        ext v
        rcases v with x | j
        · rw [hfull]
          fin_cases x
          · exact h0
          · exact h1
        · rw [hfull]
          have := congrArg (fun f => f j) hR
          simpa using this
      · rw [if_neg hR, map_zero]

/-- Exponential polarization is additive and sends `1` to `1`. -/
theorem polarization_sub_one {B : Type*} [Ring B] [Algebra ℂ B] (f : PowerSeries B) :
    firstSourceExponentialPolarization (V := Fin r) (f - 1) =
      firstSourceExponentialPolarization (V := Fin r) f - 1 := by
  classical
  unfold firstSourceExponentialPolarization firstSourceExternalMomentPolynomial
  have h1 : (1 : AddMonoidAlgebra B (Fin r →₀ ℕ)) =
      ∑ S : Finset (Fin r), AddMonoidAlgebra.single (firstSourceLabelDegree S)
        ((S.card.factorial : ℂ) • PowerSeries.coeff S.card (1 : PowerSeries B)) := by
    rw [Finset.sum_eq_single ∅]
    · simp [firstSourceLabelDegree, AddMonoidAlgebra.one_def]
    · intro S _ hS
      have hc : S.card ≠ 0 := by simpa using hS
      simp [PowerSeries.coeff_one, hc]
    · simp
  rw [h1, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  dsimp only
  rw [map_sub, smul_sub, AddMonoidAlgebra.single_sub]

/-- The moment generating series of one source assignment. -/
noncomputable def momentSeries (m : Finset (Fin 2) → ℕ → ℂ) (x : Finset (Fin 2)) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => ((n.factorial : ℂ))⁻¹ * m x n

/-- The nilpotent-source moment series. -/
noncomputable def nilpotentSourceSeries (m : Finset (Fin 2) → ℕ → ℂ) : DD⟦X⟧ :=
  toD (momentSeries m ∅) + C sD * toD (momentSeries m {0}) + C tD * toD (momentSeries m {1}) +
    C (sD * tD) * toD (momentSeries m Finset.univ)

theorem univ_finset_fin_two :
    (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by decide

theorem factorial_smul_coeff_nilpotentSourceSeries (m : Finset (Fin 2) → ℕ → ℂ) (n : ℕ) :
    (n.factorial : ℂ) • PowerSeries.coeff n (nilpotentSourceSeries m) =
      ∑ A : Finset (Fin 2), m A n •
        (sD ^ (if (0 : Fin 2) ∈ A then 1 else 0) * tD ^ (if (1 : Fin 2) ∈ A then 1 else 0)) := by
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [univ_finset_fin_two, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [nilpotentSourceSeries, momentSeries, map_add, coeff_C_mul, coeff_map, coeff_mk,
    smul_add, Finset.notMem_empty, if_false, pow_zero, mul_one, Finset.mem_singleton,
    Finset.mem_univ, if_true, pow_one, one_mul]
  simp only [show ((0 : Fin 2) = 1) = False by decide, show ((1 : Fin 2) = 0) = False by decide,
    if_false, pow_zero, mul_one, one_mul]
  simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_smul, mul_one,
    ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  abel

/-- Moving the source labels into the coefficients turns the moment polynomial
of the full label set into the exponential polarization of the
nilpotent-source series. -/
theorem sourceLabelAlgHom_momentPolynomial (m : Finset (Fin 2) → ℕ → ℂ) :
    sourceLabelAlgHom (firstSourceExternalMomentPolynomial
      (fun S : Finset (Fin 2 ⊕ Fin r) => m S.toLeft S.toRight.card)) =
      firstSourceExponentialPolarization (V := Fin r) (nilpotentSourceSeries m) := by
  classical
  unfold firstSourceExternalMomentPolynomial firstSourceExponentialPolarization
    firstSourceExternalMomentPolynomial
  rw [map_sum]
  simp_rw [sourceLabelAlgHom_single]
  have hdeg (S : Finset (Fin 2 ⊕ Fin r)) :
      restrictR (firstSourceLabelDegree S) = firstSourceLabelDegree S.toRight := by
    ext j
    simp
  have hl (S : Finset (Fin 2 ⊕ Fin r)) (i : Fin 2) :
      firstSourceLabelDegree S (Sum.inl i) = if i ∈ S.toLeft then 1 else 0 := by
    simp
  simp_rw [hdeg, hl]
  have hre := Fintype.sum_equiv (Finset.sumEquiv (α := Fin 2) (β := Fin r)).toEquiv
    (fun S : Finset (Fin 2 ⊕ Fin r) => AddMonoidAlgebra.single (firstSourceLabelDegree S.toRight)
      (m S.toLeft S.toRight.card • (sD ^ (if (0 : Fin 2) ∈ S.toLeft then 1 else 0) *
        tD ^ (if (1 : Fin 2) ∈ S.toLeft then 1 else 0))))
    (fun p : Finset (Fin 2) × Finset (Fin r) => AddMonoidAlgebra.single (firstSourceLabelDegree p.2)
      (m p.1 p.2.card • (sD ^ (if (0 : Fin 2) ∈ p.1 then 1 else 0) *
        tD ^ (if (1 : Fin 2) ∈ p.1 then 1 else 0)))) (fun S => rfl)
  rw [hre, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  rw [factorial_smul_coeff_nilpotentSourceSeries]
  exact (map_sum (AddMonoidAlgebra.singleAddHom (firstSourceLabelDegree T)) _ _).symm

/-- **Linked-cluster identity.** The full labelled logarithmic coefficient
of two sources and `r` interaction labels is `r!` times the `r`-th Taylor
coefficient of the connected two-source series. -/
theorem logMomentPolynomial_coeff_eq_connectedSeries (m : Finset (Fin 2) → ℕ → ℂ)
    (h0 : m ∅ 0 = 1) :
    (firstSourceExternalLogMomentPolynomial
      (fun S : Finset (Fin 2 ⊕ Fin r) => m S.toLeft S.toRight.card)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset (Fin 2 ⊕ Fin r))) =
      (r.factorial : ℂ) * PowerSeries.coeff r
        (momentSeries m Finset.univ * (momentSeries m ∅)⁻¹ -
          momentSeries m {0} * momentSeries m {1} * ((momentSeries m ∅)⁻¹) ^ 2) := by
  classical
  have hw : constantCoeff (momentSeries m ∅) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, momentSeries, coeff_mk, h0]
    simp
  have hB := stc_coeff_truncatedLog (momentSeries m ∅) (momentSeries m {0}) (momentSeries m {1})
    (momentSeries m Finset.univ) hw r (Fintype.card (Fin 2 ⊕ Fin r)) (by simp; omega)
  rw [← hB, ← sourceLabel_coeff_full]
  unfold firstSourceExternalLogMomentPolynomial
  simp only [map_sum, map_smul, map_pow, map_sub, map_one, sourceLabelAlgHom_momentPolynomial,
    ← polarization_sub_one]
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply]
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [firstSourceExponentialPolarization_pow_coefficient, Finset.card_univ, Fintype.card_fin,
    coeff_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [nilpotentSourceSeries, smul_eq_mul]
  ring

end LinkedCluster

end TiltedIsing.Impl.RG
