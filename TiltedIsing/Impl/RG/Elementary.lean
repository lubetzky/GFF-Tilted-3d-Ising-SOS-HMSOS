-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib

/-!
# Elementary estimates for the source and RG sections

The source formulas are at eq. (5.32) [`eq:source-gain`]; eq. (5.33) [`eq:marked-gram-difference`]; eq. (5.37) [`eq:dyadic-source-sum`], and 10891--10894.
-/

@[expose] public section

open scoped BigOperators
open scoped Topology
open Filter
open MeasureTheory

/-- The gain in the paper, equation `eq:source-gain` (eq. (5.32) [`eq:source-gain`]).
The source's even Grassmann action and even-degree endpoint expansion are recorded at
§5.2 [`sec:grassmann-input`]; the source factor is quadratic at Lemma 4.2 [`lem:pattern-algebra`]; §5.2 [`sec:grassmann-input`]. -/
noncomputable def sourceGain (fn m : ℕ) : ℝ :=
  (fn : ℝ) / 2 + (m : ℝ) - 2 + if fn = 2 ∧ m = 1 then 1 else 0

/-- `eq:source-gain`: a nonconstant source vertex has even fermion degree. -/
theorem eq_source_gain (fn m : ℕ) (hfn : 2 ≤ fn) (heven : Even fn) (hm : 1 ≤ m) :
    1 ≤ sourceGain fn m := by
  rcases heven with ⟨q, hq⟩
  by_cases hborder : fn = 2 ∧ m = 1
  · rcases hborder with ⟨rfl, rfl⟩
    norm_num [sourceGain]
  · by_cases hfn2 : fn = 2
    · have hm2 : 2 ≤ m := by
        by_contra h
        have : m = 1 := by omega
        exact hborder ⟨hfn2, this⟩
      have hmne : m ≠ 1 := by omega
      simp [sourceGain, hfn2, hmne]
      have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    · have hq2 : 2 ≤ q := by omega
      have hfn4 : 4 ≤ fn := by omega
      simp [sourceGain, hborder]
      have hfn4' : (4 : ℝ) ≤ (fn : ℝ) := by exact_mod_cast hfn4
      have hhalf : (2 : ℝ) ≤ (fn : ℝ) / 2 := by linarith
      have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith

/-- The scale factor `2^(-k)` in `eq:dyadic-source-sum` (the proof of Lemma 5.33 [`lem:source-shell-summability`]),
written as an exponential. -/
noncomputable def dyadicScale (k : ℕ) : ℝ :=
  Real.exp (-((k : ℝ) * Real.log 2))

/-- `dyadicScale` is exactly `2^(-k)` for every natural scale. -/
theorem dyadicScale_eq_rpow (k : ℕ) :
    dyadicScale k = (2 : ℝ) ^ (-(k : ℝ)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  dsimp [dyadicScale]
  congr 1
  ring

/-- The weight `2^(-ϑ k)` from `eq:dyadic-source-sum` (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
noncomputable def dyadicWeight (ϑ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-((ϑ * (k : ℝ)) * Real.log 2))

/-- `dyadicWeight` is exactly `2^(-ϑ k)` on the whole carrier. -/
theorem dyadicWeight_eq_rpow (ϑ : ℝ) (k : ℕ) :
    dyadicWeight ϑ k = (2 : ℝ) ^ (-(ϑ * (k : ℝ))) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  dsimp [dyadicWeight]
  congr 1
  ring

/-- The stretched-exponential dyadic sequence used in the split at
`eq:dyadic-source-sum` the proof of Lemma 5.33 [`lem:source-shell-summability`]. -/
noncomputable def dyadicTailTerm (b A : ℝ) (k : ℕ) : ℝ :=
  Real.exp (b * (k : ℝ) * Real.log 2 - A * Real.exp ((k : ℝ) * Real.log 2 / 2))

private theorem summable_dyadicTailTerm (b A : ℝ) (hA : 0 < A) :
    Summable (dyadicTailTerm b A) := by
  let L : ℝ := Real.log 2
  let f : ℕ → ℝ := dyadicTailTerm b A
  have hL : 0 < L := by
    dsimp [L]
    exact Real.log_pos (by norm_num)
  have hArg : Tendsto (fun k : ℕ => (k : ℝ) * L / 2) atTop atTop := by
    have hmul := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      (show 0 < L / 2 by positivity)
    simpa [div_eq_mul_inv, L, mul_assoc] using hmul
  have hGrow : Tendsto (fun k : ℕ => Real.exp ((k : ℝ) * L / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hArg
  have hQ : 0 < Real.exp (L / 2) - 1 := by
    have := Real.one_lt_exp_iff.mpr (by positivity : 0 < L / 2)
    linarith
  have hCoef : 0 < A * (Real.exp (L / 2) - 1) := mul_pos hA hQ
  have hScaled : Tendsto (fun k : ℕ => (A * (Real.exp (L / 2) - 1)) *
      Real.exp ((k : ℝ) * L / 2)) atTop atTop := hGrow.const_mul_atTop hCoef
  have hNeg : Tendsto (fun k : ℕ => -(A * (Real.exp (L / 2) - 1)) *
      Real.exp ((k : ℝ) * L / 2)) atTop atBot := by
    simpa only [neg_mul, tendsto_neg_atBot_iff] using hScaled
  have hExp : Tendsto (fun k : ℕ => Real.exp (b * L -
      (A * (Real.exp (L / 2) - 1)) * Real.exp ((k : ℝ) * L / 2)))
      atTop (𝓝 0) := by
    have hArgBot : Tendsto (fun k : ℕ => b * L -
        (A * (Real.exp (L / 2) - 1)) * Real.exp ((k : ℝ) * L / 2)) atTop atBot := by
      simpa [sub_eq_add_neg, add_comm] using
        tendsto_atBot_add_const_right _ (b * L) hNeg
    exact Real.tendsto_exp_atBot.comp hArgBot
  have hRatio : Tendsto (fun k : ℕ => ‖f (k + 1)‖ / ‖f k‖) atTop (𝓝 0) := by
    have hEq : ∀ k : ℕ, ‖f (k + 1)‖ / ‖f k‖ = Real.exp (b * L -
        (A * (Real.exp (L / 2) - 1)) * Real.exp ((k : ℝ) * L / 2)) := by
      intro k
      have hf0 : 0 < f k := Real.exp_pos _
      have hf1 : 0 < f (k + 1) := Real.exp_pos _
      rw [Real.norm_eq_abs, abs_of_pos hf1, Real.norm_eq_abs, abs_of_pos hf0]
      dsimp [f, dyadicTailTerm, L]
      rw [← Real.exp_sub]
      simp only [Nat.cast_add, Nat.cast_one]
      rw [show ((k : ℝ) + 1) * Real.log 2 / 2 =
          (k : ℝ) * Real.log 2 / 2 + Real.log 2 / 2 by ring]
      rw [Real.exp_add]
      congr 1
      ring
    simpa only [hEq] using hExp
  have hfne : ∀ᶠ k : ℕ in atTop, f k ≠ 0 :=
    Filter.Eventually.of_forall fun k => (Real.exp_ne_zero _)
  change Summable f
  exact summable_of_ratio_test_tendsto_lt_one (l := 0) (by norm_num) hfne hRatio

/-- The summand in `eq:dyadic-source-sum` (eq. (5.37) [`eq:dyadic-source-sum`]), with `2^(-k)`
represented by `dyadicScale`. -/
noncomputable def dyadicSourceTerm (ϑ c R : ℝ) (k : ℕ) : ℝ :=
  dyadicWeight ϑ k * Real.exp (-c * Real.sqrt (dyadicScale k * R))

/-- The polynomial factor `(1 + R)^(-ϑ)` from `eq:dyadic-source-sum`
(eq. (5.37) [`eq:dyadic-source-sum`]), written as `exp-log`. -/
noncomputable def polyDecay (ϑ R : ℝ) : ℝ :=
  Real.exp (-ϑ * Real.log (1 + R))

/-- `polyDecay` is exactly `(1 + R)^(-ϑ)` on the source carrier `R ≥ 0`. -/
theorem polyDecay_eq_rpow (ϑ R : ℝ) (hR : 0 ≤ R) :
    polyDecay ϑ R = (1 + R) ^ (-ϑ) := by
  rw [Real.rpow_def_of_pos (by linarith : 0 < 1 + R)]
  dsimp [polyDecay]
  congr 1
  ring

/-- `eq:dyadic-source-sum` (eq. (5.37) [`eq:dyadic-source-sum`]), for every positive exponent `ϑ`.
The source's exponent `ϑ = 3/4` is included. -/
theorem eq_dyadic_source_sum (ϑ c : ℝ) (hϑ : 0 < ϑ) (hc : 0 < c) :
    ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R →
      (∑' k : ℕ, dyadicSourceTerm ϑ c R k) ≤ C * polyDecay ϑ R := by
  let L : ℝ := Real.log 2
  let r : ℝ := Real.exp (-ϑ * L)
  let W : ℝ := ∑' k : ℕ, dyadicWeight ϑ k
  let T : ℝ := ∑' l : ℕ, dyadicTailTerm ϑ c l
  let C : ℝ := Real.exp (2 * ϑ * L) * (W + T)
  have hL : 0 < L := by dsimp [L]; exact Real.log_pos (by norm_num)
  have hr : 0 < r := Real.exp_pos _
  have hrlt : r < 1 := by
    dsimp [r]
    rw [Real.exp_lt_one_iff]
    nlinarith
  have hWsum : Summable (dyadicWeight ϑ) := by
    change Summable (fun k : ℕ => Real.exp (-((ϑ * (k : ℝ)) * Real.log 2)))
    have hrate : -ϑ * L < 0 := by nlinarith
    convert (Real.summable_exp_nat_mul_iff.mpr hrate) using 1 <;>
      ext k <;> congr 1 <;> ring
  have hWnonneg : 0 ≤ W := tsum_nonneg fun k => (Real.exp_pos _).le
  have hTsum : Summable (dyadicTailTerm ϑ c) := summable_dyadicTailTerm ϑ c hc
  have hTnonneg : 0 ≤ T := tsum_nonneg fun l => (Real.exp_pos _).le
  refine ⟨C, ?_⟩
  intro R hR
  have hsrcSummable : Summable (dyadicSourceTerm ϑ c R) := by
    apply hWsum.of_nonneg_of_le
    · intro k
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    · intro k
      dsimp [dyadicSourceTerm, dyadicWeight]
      have hsqrt : 0 ≤ Real.sqrt (dyadicScale k * R) := Real.sqrt_nonneg _
      have hexp : Real.exp (-c * Real.sqrt (dyadicScale k * R)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        nlinarith
      have hw : 0 ≤ Real.exp (-((ϑ * (k : ℝ)) * Real.log 2)) := (Real.exp_pos _).le
      calc
        Real.exp (-((ϑ * (k : ℝ)) * Real.log 2)) *
            Real.exp (-c * Real.sqrt (dyadicScale k * R)) ≤
          Real.exp (-((ϑ * (k : ℝ)) * Real.log 2)) * 1 :=
            mul_le_mul_of_nonneg_left hexp hw
        _ = Real.exp (-((ϑ * (k : ℝ)) * Real.log 2)) := by ring
  by_cases hRsmall : R ≤ 1
  · have hupper : ∑' k : ℕ, dyadicSourceTerm ϑ c R k ≤ W := by
      calc
        ∑' k : ℕ, dyadicSourceTerm ϑ c R k ≤ ∑' k : ℕ, dyadicWeight ϑ k :=
          hsrcSummable.tsum_le_tsum (fun k => by
            dsimp [dyadicSourceTerm]
            have hsqrt : 0 ≤ Real.sqrt (dyadicScale k * R) := Real.sqrt_nonneg _
            have hexp : Real.exp (-c * Real.sqrt (dyadicScale k * R)) ≤ 1 := by
              apply Real.exp_le_one_iff.mpr
              nlinarith
            calc
              dyadicWeight ϑ k * Real.exp (-c * Real.sqrt (dyadicScale k * R)) ≤
                  dyadicWeight ϑ k * 1 :=
                mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
              _ = dyadicWeight ϑ k := by ring) hWsum
        _ = W := rfl
    have hpoly : Real.exp (-ϑ * Real.log (1 + R)) ≥ Real.exp (-ϑ * L) := by
      apply Real.exp_le_exp.mpr
      have hlog : Real.log (1 + R) ≤ Real.log 2 := by
        apply Real.log_le_log (by positivity) (by nlinarith [hRsmall])
      nlinarith
    dsimp [C, polyDecay]
    calc
      _ ≤ W := hupper
      _ ≤ Real.exp (2 * ϑ * L) * (W + T) * Real.exp (-ϑ * Real.log (1 + R)) := by
        have hmul : Real.exp (ϑ * L) ≤
            Real.exp (2 * ϑ * L) * Real.exp (-ϑ * Real.log (1 + R)) := by
          calc
            Real.exp (ϑ * L) = Real.exp (2 * ϑ * L) * Real.exp (-ϑ * L) := by
              rw [← Real.exp_add]
              congr 1
              ring
            _ ≤ Real.exp (2 * ϑ * L) * Real.exp (-ϑ * Real.log (1 + R)) :=
              mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
        have hfac : 1 ≤ Real.exp (ϑ * L) := by
          apply Real.one_le_exp_iff.mpr
          positivity
        calc
          W ≤ Real.exp (ϑ * L) * W := by nlinarith [hfac, hWnonneg]
          _ ≤ (Real.exp (2 * ϑ * L) * Real.exp (-ϑ * Real.log (1 + R))) * (W + T) := by
            gcongr
            exact le_add_of_nonneg_right hTnonneg
          _ = Real.exp (2 * ϑ * L) * (W + T) * Real.exp (-ϑ * Real.log (1 + R)) := by ring
      _ = Real.exp (2 * ϑ * L) * (W + T) * Real.exp (-ϑ * Real.log (1 + R)) := rfl
  · have hRbig : 1 < R := lt_of_not_ge hRsmall
    have hKexists : ∃ K : ℕ, R ≤ Real.exp ((K : ℝ) * L) := by
      have hEv : ∀ᶠ K : ℕ in atTop, R ≤ Real.exp ((K : ℝ) * L) := by
        apply (Real.tendsto_exp_atTop.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hL)).eventually_ge_atTop
      exact hEv.exists
    let K : ℕ := Nat.find hKexists
    have hKspec : R ≤ Real.exp ((K : ℝ) * L) := by
      simpa [K] using Nat.find_spec hKexists
    have hKpos : 0 < K := by
      by_contra h
      have hK0 : K = 0 := by omega
      rw [hK0] at hKspec
      simp [L] at hKspec
      linarith
    have hKprev : Real.exp (((K - 1 : ℕ) : ℝ) * L) < R := by
      have hlt : K - 1 < K := Nat.sub_one_lt hKpos.ne'
      have hnot := Nat.find_min hKexists hlt
      exact lt_of_not_ge hnot
    let f : ℕ → ℝ := dyadicSourceTerm ϑ c R
    have hsplit := hsrcSummable.sum_add_tsum_nat_add K
    have hprefix : (∑ k ∈ Finset.range K, f k) ≤
        Real.exp (ϑ * L) * Real.exp (-ϑ * (K : ℝ) * L) * T := by
      let φ : ℕ → ℕ := fun k => K - 1 - k
      have hφ_inj : Set.InjOn φ (Finset.range K) := by
        intro x hx y hy hxy
        dsimp [φ] at hxy
        have hxlt := Finset.mem_range.mp hx
        have hylt := Finset.mem_range.mp hy
        omega
      have hφ_sum :
          (∑ k ∈ Finset.range K, dyadicTailTerm ϑ c (φ k)) =
            ∑ l ∈ Finset.range K, dyadicTailTerm ϑ c l := by
        apply Finset.sum_bij (fun k _ => φ k)
        · intro k hk
          dsimp [φ]
          have hklt := Finset.mem_range.mp hk
          exact Finset.mem_range.mpr
            (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_one_lt hKpos.ne'))
        · intro x hx y hy hxy
          exact hφ_inj hx hy hxy
        · intro l hl
          have hllt := Finset.mem_range.mp hl
          refine ⟨K - 1 - l, ?_, ?_⟩
          · simp only [Finset.mem_range]
            omega
          · dsimp [φ]
            omega
        · intro k hk
          rfl
      calc
        _ = ∑ k ∈ Finset.range K, f k := rfl
        _ ≤ ∑ k ∈ Finset.range K,
              Real.exp (ϑ * L) * Real.exp (-ϑ * (K : ℝ) * L) *
                dyadicTailTerm ϑ c (φ k) := by
          apply Finset.sum_le_sum
          intro k hk
          dsimp [f, dyadicSourceTerm, dyadicScale, dyadicWeight, φ, dyadicTailTerm, L]
          have hkK : k < K := Finset.mem_range.mp hk
          have hpow : Real.exp (((K - 1 : ℕ) : ℝ) * L) < R := hKprev
          have hbase : Real.exp ((φ k : ℝ) * L) * Real.exp ((k : ℝ) * L) < R := by
            calc
              Real.exp ((φ k : ℝ) * L) * Real.exp ((k : ℝ) * L) =
                  Real.exp (((φ k : ℝ) + (k : ℝ)) * L) := by
                    rw [← Real.exp_add]
                    congr 1
                    ring
              _ = Real.exp (((K - 1 : ℕ) : ℝ) * L) := by
                    congr 2
                    dsimp [φ]
                    norm_cast
                    omega
              _ < R := hKprev
          have harg : Real.exp ((φ k : ℝ) * L) ≤ R * Real.exp (-((k : ℝ) * L)) := by
            have hcancel : Real.exp ((k : ℝ) * L) * Real.exp (-((k : ℝ) * L)) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            calc
              Real.exp ((φ k : ℝ) * L) =
                  (Real.exp ((φ k : ℝ) * L) * Real.exp ((k : ℝ) * L)) *
                    Real.exp (-((k : ℝ) * L)) := by rw [mul_assoc, hcancel, mul_one]
              _ ≤ R * Real.exp (-((k : ℝ) * L)) :=
                mul_le_mul_of_nonneg_right hbase.le (Real.exp_pos _).le
          have hsqrt : Real.exp ((φ k : ℝ) * L / 2) ≤
              Real.sqrt (R * Real.exp (-((k : ℝ) * L))) := by
            have hsqrt := Real.sqrt_le_sqrt harg
            simpa only [← Real.exp_half] using hsqrt
          have hweight : Real.exp (-((ϑ * (k : ℝ)) * L)) =
              Real.exp (ϑ * L) * Real.exp (-ϑ * (K : ℝ) * L) *
                Real.exp (ϑ * (φ k : ℝ) * L) := by
            have hφcast : (φ k : ℝ) = (K : ℝ) - 1 - (k : ℝ) := by
              dsimp [φ]
              have hnat : K - 1 - k + k + 1 = K := by omega
              have hcast : ((K - 1 - k : ℕ) : ℝ) + (k : ℝ) + 1 = (K : ℝ) := by
                exact_mod_cast hnat
              linarith
            have hargEq : -((ϑ * (k : ℝ)) * L) =
                ϑ * L + (-ϑ * (K : ℝ) * L) + ϑ * (φ k : ℝ) * L := by
              rw [hφcast]
              ring
            rw [hargEq, ← Real.exp_add, ← Real.exp_add]
          rw [hweight]
          have hdec : Real.exp (-c * Real.sqrt (R * dyadicScale k)) ≤
              Real.exp (-c * Real.exp ((φ k : ℝ) * L / 2)) := by
            apply Real.exp_le_exp.mpr
            dsimp [dyadicScale]
            nlinarith [hsqrt]
          have hrad : Real.exp (-((k : ℝ) * Real.log 2)) * R =
              R * dyadicScale k := by
            rw [dyadicScale, mul_comm]
          calc
            _ = Real.exp (ϑ * L) * Real.exp (-ϑ * (K : ℝ) * L) *
                (Real.exp (ϑ * (φ k : ℝ) * L) *
                  Real.exp (-c * Real.sqrt (R * dyadicScale k))) := by
                    rw [hrad]
                    ring
            _ ≤ Real.exp (ϑ * L) * Real.exp (-ϑ * (K : ℝ) * L) *
                Real.exp (ϑ * (φ k : ℝ) * L - c * Real.exp ((φ k : ℝ) * L / 2)) := by
                  exact mul_le_mul_of_nonneg_left (calc
                    Real.exp (ϑ * (φ k : ℝ) * L) *
                        Real.exp (-c * Real.sqrt (R * dyadicScale k)) ≤
                      Real.exp (ϑ * (φ k : ℝ) * L) *
                        Real.exp (-c * Real.exp ((φ k : ℝ) * L / 2)) :=
                          mul_le_mul_of_nonneg_left hdec (Real.exp_pos _).le
                    _ = Real.exp (ϑ * (φ k : ℝ) * L -
                        c * Real.exp ((φ k : ℝ) * L / 2)) := by
                          rw [← Real.exp_add]
                          congr 1
                          ring)
                    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            _ = _ := by rw [← Real.exp_add]
        _ = Real.exp (ϑ * L) * Real.exp (-ϑ * (K : ℝ) * L) *
              ∑ l ∈ Finset.range K, dyadicTailTerm ϑ c l := by
          calc
            _ = (Real.exp (ϑ * L) * Real.exp (-ϑ * (K : ℝ) * L)) *
                ∑ k ∈ Finset.range K, dyadicTailTerm ϑ c (φ k) := by
                  rw [← Finset.mul_sum]
            _ = (Real.exp (ϑ * L) * Real.exp (-ϑ * (K : ℝ) * L)) *
                ∑ l ∈ Finset.range K, dyadicTailTerm ϑ c l := by rw [hφ_sum]
            _ = _ := by rw [Finset.mul_sum]
        _ ≤ Real.exp (ϑ * L) * Real.exp (-ϑ * (K : ℝ) * L) * T := by
          exact mul_le_mul_of_nonneg_left
            (hTsum.sum_le_tsum _ fun l _ => (Real.exp_pos _).le)
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have htail : (∑' l : ℕ, f (l + K)) ≤ Real.exp (-ϑ * (K : ℝ) * L) * W := by
      let A : ℝ := Real.exp (-ϑ * (K : ℝ) * L)
      have hshift : Summable (fun l : ℕ => f (l + K)) :=
        (summable_nat_add_iff K).2 hsrcSummable
      have hmajor : Summable (fun l : ℕ => A * dyadicWeight ϑ l) :=
        Summable.mul_left A hWsum
      calc
        _ ≤ ∑' l : ℕ, A * dyadicWeight ϑ l := hshift.tsum_le_tsum (fun l => by
          dsimp [f, dyadicSourceTerm]
          have hdec : Real.exp (-c * Real.sqrt (dyadicScale (l + K) * R)) ≤ 1 := by
            apply Real.exp_le_one_iff.mpr
            nlinarith [Real.sqrt_nonneg (dyadicScale (l + K) * R)]
          have hweight : dyadicWeight ϑ (l + K) = A * dyadicWeight ϑ l := by
            dsimp [A, dyadicWeight]
            have harg : -((ϑ * ((l + K : ℕ) : ℝ)) * L) =
                -ϑ * (K : ℝ) * L + (-((ϑ * (l : ℝ)) * L)) := by
              push_cast
              ring
            rw [harg, Real.exp_add]
          calc
            _ ≤ dyadicWeight ϑ (l + K) * 1 :=
              mul_le_mul_of_nonneg_left hdec (Real.exp_pos _).le
            _ = dyadicWeight ϑ (l + K) := by ring
            _ = A * dyadicWeight ϑ l := hweight) hmajor
        _ = A * W := by simp [A, W, tsum_mul_left]
        _ = Real.exp (-ϑ * (K : ℝ) * L) * W := rfl
    have hscaled : Real.exp (-ϑ * (K : ℝ) * L) ≤
        Real.exp (ϑ * L) * polyDecay ϑ R := by
      have hRexp : 1 + R ≤ 2 * Real.exp ((K : ℝ) * L) := by
        have hpow : 1 ≤ Real.exp ((K : ℝ) * L) := by
          apply Real.one_le_exp_iff.mpr
          positivity
        nlinarith [hKspec]
      have hOneRpos : 0 < 1 + R := by linarith
      have hlog : Real.log (1 + R) ≤ Real.log 2 + (K : ℝ) * L := by
        calc
          Real.log (1 + R) ≤ Real.log (2 * Real.exp ((K : ℝ) * L)) :=
            Real.log_le_log hOneRpos hRexp
          _ = Real.log 2 + (K : ℝ) * L := by rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
      have hbase : Real.exp (-ϑ * (K : ℝ) * L) ≤
          Real.exp (ϑ * L - ϑ * Real.log (1 + R)) := by
        have hlog' : Real.log (1 + R) ≤ L + (K : ℝ) * L := by
          simpa [L, add_comm] using hlog
        have hmul := mul_le_mul_of_nonneg_left hlog' hϑ.le
        apply Real.exp_le_exp.mpr
        nlinarith
      calc
        _ ≤ Real.exp (ϑ * L - ϑ * Real.log (1 + R)) := hbase
        _ = Real.exp (ϑ * L) * polyDecay ϑ R := by
          simp only [polyDecay]
          rw [← Real.exp_add]
          congr 1
          ring
    have hsumBound : (∑' k : ℕ, dyadicSourceTerm ϑ c R k) ≤
        Real.exp (-ϑ * (K : ℝ) * L) * (Real.exp (ϑ * L) * T + W) := by
      rw [← hsplit]
      calc
        _ ≤ Real.exp (ϑ * L) * Real.exp (-ϑ * (K : ℝ) * L) * T +
              Real.exp (-ϑ * (K : ℝ) * L) * W := add_le_add hprefix htail
        _ = Real.exp (-ϑ * (K : ℝ) * L) * (Real.exp (ϑ * L) * T + W) := by ring
    dsimp [C, polyDecay]
    have hq : 1 ≤ Real.exp (ϑ * L) := by
      apply Real.one_le_exp_iff.mpr
      positivity
    have hcoeff : Real.exp (ϑ * L) * (Real.exp (ϑ * L) * T + W) ≤
        Real.exp (2 * ϑ * L) * (W + T) := by
      have hq2 : Real.exp (ϑ * L) ≤ Real.exp (ϑ * L) ^ 2 := by
        have hpos : 0 < Real.exp (ϑ * L) := Real.exp_pos _
        nlinarith [hq]
      have hW : 0 ≤ W := hWnonneg
      calc
        _ = Real.exp (ϑ * L) ^ 2 * T + Real.exp (ϑ * L) * W := by ring
        _ ≤ Real.exp (ϑ * L) ^ 2 * T + Real.exp (ϑ * L) ^ 2 * W := by
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hq2 hW)
        _ = Real.exp (2 * ϑ * L) * (W + T) := by
          have hqpow : Real.exp (ϑ * L) ^ 2 = Real.exp (2 * ϑ * L) := by
            calc
              Real.exp (ϑ * L) ^ 2 = Real.exp (ϑ * L) * Real.exp (ϑ * L) := by rw [pow_two]
              _ = Real.exp (ϑ * L + ϑ * L) := by rw [← Real.exp_add]
              _ = Real.exp (2 * ϑ * L) := by congr 1 <;> ring
          rw [hqpow]
          ring
    have hfac : 0 ≤ Real.exp (ϑ * L) * T + W := by positivity
    calc
      _ ≤ Real.exp (-ϑ * (K : ℝ) * L) *
            (Real.exp (ϑ * L) * T + W) := hsumBound
      _ ≤ (Real.exp (ϑ * L) * polyDecay ϑ R) *
            (Real.exp (ϑ * L) * T + W) :=
          mul_le_mul_of_nonneg_right hscaled hfac
      _ = (Real.exp (ϑ * L) * (Real.exp (ϑ * L) * T + W)) *
            polyDecay ϑ R := by ring
      _ ≤ (Real.exp (2 * ϑ * L) * (W + T)) *
            polyDecay ϑ R :=
          mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
      _ = _ := by simp only [polyDecay]

/-- The straight-line interpolation between two matrices. This equals
`(1 - u) • G + u • G'` and is the path `G_u` in the proof of Lemma 5.32 [`lem:marked-source-comparison`]. -/
noncomputable def markedGramPath {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G G' : Matrix ι ι ℝ) (u : ℝ) : Matrix ι ι ℝ :=
  G + u • (G' - G)

/-- The path definition agrees with the source interpolation
`(1 - u) • G + u • G'` in the proof of Lemma 5.32 [`lem:marked-source-comparison`], for every real parameter. -/
theorem markedGramPath_eq_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G G' : Matrix ι ι ℝ) (u : ℝ) :
    markedGramPath G G' u = (1 - u) • G + u • G' := by
  ext i j
  simp [markedGramPath, Matrix.add_apply, Matrix.sub_apply]
  ring

/-- The integrand in `eq:marked-gram-difference` (eq. (5.33) [`eq:marked-gram-difference`]). Our
cofactor convention is `cof_ab(M) = M.adjugate b a`: Mathlib's adjugate is
the transpose of the cofactor matrix. -/
noncomputable def markedGramIntegrand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G G' : Matrix ι ι ℝ) (u : ℝ) : ℝ :=
  ∑ a, ∑ b, (G' - G) a b * (markedGramPath G G' u).adjugate b a

private theorem detRowAlternating_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : ι → ι → ℝ) :
    ‖(Matrix.detRowAlternating (R := ℝ) rows)‖ ≤
      (Fintype.card (Equiv.Perm ι) : ℝ) * ∏ i, ‖rows i‖ := by
  change ‖Matrix.det (Matrix.of rows)‖ ≤ _
  rw [Matrix.det_apply']
  calc
    ‖∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, rows (σ i) i‖ ≤
        ∑ σ : Equiv.Perm ι,
          ‖((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, rows (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ σ : Equiv.Perm ι, ∏ i, ‖rows (σ i)‖ := by
      apply Finset.sum_le_sum
      intro σ hσ
      calc
        ‖((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, rows (σ i) i‖ =
            ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ * ‖∏ i, rows (σ i) i‖ := by rw [norm_mul]
        _ ≤ 1 * ∏ i, ‖rows (σ i) i‖ := by
          gcongr
          · have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 := by
              simp [Real.norm_eq_abs, ← Int.cast_abs, Equiv.Perm.sign_abs]
            rw [hsign]
          · exact Finset.norm_prod_le _ _
        _ ≤ ∏ i, ‖rows (σ i)‖ := by
          simp only [one_mul]
          apply Finset.prod_le_prod₀
          · intro i hi
            exact norm_nonneg _
          · intro i hi
            exact norm_le_pi_norm (rows (σ i)) i
    _ = (Fintype.card (Equiv.Perm ι) : ℝ) * ∏ i, ‖rows i‖ := by
      calc
        _ = ∑ σ : Equiv.Perm ι, ∏ i, ‖rows i‖ := by
          apply Finset.sum_congr rfl
          intro σ hσ
          rw [Equiv.prod_comp σ (fun i => ‖rows i‖)]
        _ = _ := by simp

private noncomputable def detRowContinuousMultilinear {ι : Type*}
    [Fintype ι] [DecidableEq ι] :
    ContinuousMultilinearMap ℝ (fun _ : ι => (ι → ℝ)) ℝ :=
  (Matrix.detRowAlternating (R := ℝ)).toMultilinearMap.mkContinuous
    (Fintype.card (Equiv.Perm ι)) detRowAlternating_bound

private theorem hasDerivAt_markedGramPath_det_rows {ι : Type*}
    [Fintype ι] [DecidableEq ι] (G G' : Matrix ι ι ℝ) (u : ℝ) :
    HasDerivAt
      (fun t : ℝ => Matrix.detRowAlternating (fun i => markedGramPath G G' t i))
      (∑ i, Matrix.detRowAlternating
        (Function.update (fun j => markedGramPath G G' u j) i ((G' - G) i))) u := by
  let F := detRowContinuousMultilinear (ι := ι)
  have hrow (i : ι) : HasDerivAt (fun t : ℝ => markedGramPath G G' t i)
      ((G' - G) i) u := by
    apply hasDerivAt_pi.mpr
    intro j
    dsimp [markedGramPath]
    convert (hasDerivAt_id' u).mul_const ((G' - G) i j) |>.const_add (G i j) using 1 <;>
      simp [Matrix.sub_apply]
  have hrows (i : ι) : HasFDerivAt (fun t : ℝ => markedGramPath G G' t i)
      (ContinuousLinearMap.toSpanSingleton ℝ ((G' - G) i)) u := (hrow i).hasFDerivAt
  have h := (HasFDerivAt.multilinear_comp F hrows).hasDerivAt
  simpa [F, detRowContinuousMultilinear, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply] using h

private theorem det_updateRows_eq_adjugate_sum {ι : Type*}
    [Fintype ι] [DecidableEq ι] (M D : Matrix ι ι ℝ) :
    (∑ a, (M.updateRow a (D a)).det) = ∑ a, ∑ b, D a b * M.adjugate b a := by
  calc
    (∑ a, (M.updateRow a (D a)).det) =
        ∑ a, ∑ b, (M.updateRow a (D a)) a b *
          (M.updateRow a (D a)).adjugate b a := by
            apply Finset.sum_congr rfl
            intro a ha
            exact Matrix.det_eq_sum_mul_adjugate_row _ a
    _ = ∑ a, ∑ b, D a b * M.adjugate b a := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [Matrix.updateRow_self]
      have hcof : (M.updateRow a (D a)).adjugate b a = M.adjugate b a := by
        rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
        congr 1
        ext i j
        by_cases hi : i = a
        · subst i
          simp
        · simp [Matrix.updateRow_ne, hi]
      rw [hcof]

private theorem det_updateRows_eq_rowFunctionSum {ι : Type*}
    [Fintype ι] [DecidableEq ι] (M D : Matrix ι ι ℝ) :
    (∑ i, (M.updateRow i (D i)).det) =
      ∑ i, Matrix.detRowAlternating (Function.update (fun j => M j) i (D i)) := by
  apply Finset.sum_congr rfl
  intro i hi
  change Matrix.detRowAlternating (M.updateRow i (D i)) =
    Matrix.detRowAlternating (Function.update (fun j => M j) i (D i))
  congr 1

private theorem continuous_markedGramIntegrand {ι : Type*}
    [Fintype ι] [DecidableEq ι] (G G' : Matrix ι ι ℝ) :
    Continuous (markedGramIntegrand G G') := by
  have hp : Continuous (markedGramPath G G') :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hAdj : Continuous (fun u : ℝ => (markedGramPath G G' u).adjugate) :=
    hp.matrix_adjugate
  exact continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun b _ => continuous_const.mul (hAdj.matrix_elem b a)

/-- `eq:marked-gram-difference` (eq. (5.33) [`eq:marked-gram-difference`]), for real square matrices.
The cofactor with row `a` and column `b` is `adjugate b a`, following the
transpose convention documented on `markedGramIntegrand`. -/
theorem eq_marked_gram_difference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G G' : Matrix ι ι ℝ) :
    G'.det - G.det =
      ∫ u in (0 : ℝ)..(1 : ℝ), markedGramIntegrand G G' u := by
  have hderiv (u : ℝ) :
      HasDerivAt
        (fun t : ℝ => Matrix.detRowAlternating (fun i => markedGramPath G G' t i))
        (markedGramIntegrand G G' u) u := by
    have hupdate (i : ι) :
        (markedGramPath G G' u).updateRow i ((G' - G) i) =
          Function.update (fun j => markedGramPath G G' u j) i ((G' - G) i) := rfl
    have hsum : markedGramIntegrand G G' u =
        ∑ i, Matrix.detRowAlternating
          (Function.update (fun j => markedGramPath G G' u j) i ((G' - G) i)) := by
      dsimp [markedGramIntegrand]
      exact (det_updateRows_eq_adjugate_sum (markedGramPath G G' u) (G' - G)).symm.trans <| by
        rw [det_updateRows_eq_rowFunctionSum]
    exact (hasDerivAt_markedGramPath_det_rows G G' u).congr_deriv hsum.symm
  have hint : IntervalIntegrable (markedGramIntegrand G G') volume (0 : ℝ) (1 : ℝ) :=
    (continuous_markedGramIntegrand G G').intervalIntegrable (0 : ℝ) (1 : ℝ)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hderiv u) hint
  have hzero : markedGramPath G G' 0 = G := by simp [markedGramPath]
  have hone : markedGramPath G G' 1 = G' := by
    ext i j
    simp [markedGramPath, Matrix.add_apply, Matrix.sub_apply]
  change Matrix.detRowAlternating G' - Matrix.detRowAlternating G =
    (∫ u in (0 : ℝ)..(1 : ℝ), markedGramIntegrand G G' u)
  simpa [hzero, hone] using hFTC.symm

/-- `eq:winding-pays-relevance` (eq. (5.42) [`eq:winding-pays-relevance`]). The lower-bound phrase
`N s_j` bounded below is encoded as `a ≤ x`, where `x = N s_j`; the relation
`N s_k = 2^(j-k) N s_j` is substituted by the summand's dyadic scale. -/
theorem eq_winding_pays_relevance (a b c c' : ℝ) (ha : 0 < a)
    (hc' : 0 < c') (hcc' : c' < c) :
    ∃ C : ℝ, ∀ (x : ℝ), a ≤ x → ∀ j : ℕ,
      (∑ l ∈ Finset.range (j + 1),
        Real.exp (b * (l : ℝ) * Real.log 2) *
          Real.exp (-c * Real.sqrt (x * Real.exp ((l : ℝ) * Real.log 2)))) ≤
        C * Real.exp (-c' * Real.sqrt x) := by
  let A : ℝ := (c - c') * Real.sqrt a
  have hA : 0 < A := mul_pos (by linarith) (Real.sqrt_pos.2 ha)
  let C : ℝ := ∑' l : ℕ, dyadicTailTerm b A l
  have hsum : Summable (dyadicTailTerm b A) := summable_dyadicTailTerm b A hA
  refine ⟨C, ?_⟩
  intro x hax j
  have hx : 0 < x := lt_of_lt_of_le ha hax
  have hpow_nonneg (l : ℕ) : 0 ≤ Real.exp ((l : ℝ) * Real.log 2) := (Real.exp_pos _).le
  have hpow_ge_one (l : ℕ) : 1 ≤ Real.exp ((l : ℝ) * Real.log 2) := by
    apply Real.one_le_exp_iff.mpr
    positivity
  have hterm (l : ℕ) :
      Real.exp (b * (l : ℝ) * Real.log 2) *
          Real.exp (-c * Real.sqrt (x * Real.exp ((l : ℝ) * Real.log 2))) ≤
        Real.exp (-c' * Real.sqrt x) * dyadicTailTerm b A l := by
    have hsx : Real.sqrt x ≤ Real.sqrt (x * Real.exp ((l : ℝ) * Real.log 2)) := by
      apply Real.sqrt_le_sqrt
      nlinarith [hpow_ge_one l]
    have hsa : Real.sqrt a * Real.exp ((l : ℝ) * Real.log 2 / 2) =
        Real.sqrt (a * Real.exp ((l : ℝ) * Real.log 2)) := by
      rw [Real.sqrt_mul (le_of_lt ha), ← Real.exp_half]
    have hsa_le : Real.sqrt a * Real.exp ((l : ℝ) * Real.log 2 / 2) ≤
        Real.sqrt (x * Real.exp ((l : ℝ) * Real.log 2)) := by
      rw [hsa]
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_right hax (hpow_nonneg l)
    have hExpo : b * (l : ℝ) * Real.log 2 -
        c * Real.sqrt (x * Real.exp ((l : ℝ) * Real.log 2)) ≤
        -c' * Real.sqrt x + (b * (l : ℝ) * Real.log 2 -
          A * Real.exp ((l : ℝ) * Real.log 2 / 2)) := by
      dsimp [A]
      nlinarith [mul_nonneg (le_of_lt hc') (sub_nonneg.mpr hcc'.le),
        mul_nonneg (sub_nonneg.mpr hcc'.le) (sub_nonneg.mpr hcc'.le)]
    calc
      _ = Real.exp (b * (l : ℝ) * Real.log 2 -
            c * Real.sqrt (x * Real.exp ((l : ℝ) * Real.log 2))) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (-c' * Real.sqrt x +
            (b * (l : ℝ) * Real.log 2 - A * Real.exp ((l : ℝ) * Real.log 2 / 2))) :=
          Real.exp_le_exp.mpr hExpo
      _ = Real.exp (-c' * Real.sqrt x) * dyadicTailTerm b A l := by
          rw [Real.exp_add]
          rfl
  calc
    _ ≤ ∑ l ∈ Finset.range (j + 1),
          Real.exp (-c' * Real.sqrt x) * dyadicTailTerm b A l :=
        Finset.sum_le_sum fun l hl => by
          exact hterm l
    _ = Real.exp (-c' * Real.sqrt x) *
          ∑ l ∈ Finset.range (j + 1), dyadicTailTerm b A l := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-c' * Real.sqrt x) * C := by
        gcongr
        exact hsum.sum_le_tsum _ fun l _ => (Real.exp_pos _).le
    _ = C * Real.exp (-c' * Real.sqrt x) := by ring

