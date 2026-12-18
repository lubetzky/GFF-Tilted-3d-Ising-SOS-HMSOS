-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnEvolution
import TiltedIsing.Impl.Reference.NativeSourceSymmetry
import Mathlib.Tactic

/-! # Fixed-depth bounds for the native birth and initial columns -/

public section

open Filter
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The first UV transfer has its own cost. All subsequent transfers pay
the same rate, with an eventual period statement at each depth. -/
theorem nativeRemainderEvolution_eventually_of_uvStep_and_rowStep
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (seed : (L : ℝ) → Alg (irDim (packet7InitialRadius D) L))
    (rep : (L : ℝ) → ℕ → Alg (irDim (packet7InitialRadius D) L) → ℝ≥0∞ → Prop)
    (θ B M : ℝ≥0∞)
    (hseed : ∀ᶠ L : ℝ in atTop, rep L 0 (seed L) M)
    (hfirst : ∀ᶠ L : ℝ in atTop, ∀ x m,
      rep L 0 x m → rep L 1 (nativeReceivingRemainder D g w L 0 x) (B * m))
    (hstep : ∀ j, 1 ≤ j → ∀ᶠ L : ℝ in atTop, ∀ x m,
      rep L j x m → rep L (j+1) (nativeReceivingRemainder D g w L j x) (θ * m))
    (j : ℕ) :
    ∀ᶠ L : ℝ in atTop, rep L j
      (sourceRemainderEvolution (nativeReceivingRemainder D g w L) 0 j (seed L))
      (if j = 0 then M else θ ^ (j-1) * (B * M)) := by
  have hpos (n : ℕ) :
      ∀ᶠ L : ℝ in atTop, rep L (n+1)
        (sourceRemainderEvolution (nativeReceivingRemainder D g w L) 0 (n+1) (seed L))
        (θ ^ n * (B * M)) := by
    induction n with
    | zero =>
      filter_upwards [hseed, hfirst] with L hs hf
      simpa [sourceRemainderEvolution] using hf _ _ hs
    | succ n ih =>
      filter_upwards [ih, hstep (n+1) (by omega)] with L hp hn
      rw [sourceRemainderEvolution, ite_eq_left (Nat.zero_le _), LinearMap.comp_apply,
        pow_succ', mul_assoc]
      exact hn _ _ hp
  cases j with
  | zero => simpa [sourceRemainderEvolution] using hseed
  | succ n => simpa only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] using hpos n

/-- Lift the bound for the birth representation to the actual native
birth read. At positive lag the remaining exponent omits the transfer
which creates the seed. -/
theorem nativeBirthColumn_eventually_enorm_le_of_rowStep
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (t j : ℕ) (ht : t < j)
    (rep : (L : ℝ) → ℕ → Alg (irDim (packet7InitialRadius D) L) → ℝ≥0∞ → Prop)
    (θ B M : ℝ≥0∞)
    (hseed : ∀ᶠ L : ℝ in atTop, rep L (t+1)
      (nativeReceivingRemainder D g w L t (nativeSourceUnit D g w L t)) M)
    (hstep : ∀ k, t+1 ≤ k → ∀ᶠ L : ℝ in atTop, ∀ x m,
      rep L k x m → rep L (k+1) (nativeReceivingRemainder D g w L k x) (θ * m))
    (hread : ∀ᶠ L : ℝ in atTop, ∀ x m, rep L j x m →
      ‖nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j x)‖ₑ ≤ B * m) :
    ∀ᶠ L : ℝ in atTop, ‖nativeBirthColumn D g w L j t‖ₑ ≤ B * (θ ^ (j-(t+1)) * M) := by
  have h := nativeRemainderEvolution_eventually_of_rowStep D g w (t+1)
    (fun L => nativeReceivingRemainder D g w L t (nativeSourceUnit D g w L t))
    rep θ M hseed hstep j (Nat.succ_le_of_lt ht)
  filter_upwards [h, hread] with L hm hr
  rw [nativeBirthColumn_eq_read_iterate D g w L ht.ne, nativeBirthIterate]
  exact hr _ _ hm

/-- The same readout bound applies to the actual calibrated UV column
with the separate first-shell budget. -/
theorem nativeInitialColumn_eventually_enorm_le_of_rowStep
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (rep : (L : ℝ) → ℕ → Alg (irDim (packet7InitialRadius D) L) → ℝ≥0∞ → Prop)
    (θ B₀ B M : ℝ≥0∞)
    (hseed : ∀ᶠ L : ℝ in atTop, rep L 0
      (nativeCalibratedInsertion D g w L 0 -
        nativeFiniteDensity D g w L 0 • nativeSourceUnit D g w L 0) M)
    (hfirst : ∀ᶠ L : ℝ in atTop, ∀ x m,
      rep L 0 x m → rep L 1 (nativeReceivingRemainder D g w L 0 x) (B₀ * m))
    (hstep : ∀ k, 1 ≤ k → ∀ᶠ L : ℝ in atTop, ∀ x m,
      rep L k x m → rep L (k+1) (nativeReceivingRemainder D g w L k x) (θ * m))
    (hread : ∀ᶠ L : ℝ in atTop, ∀ x m, rep L j x m →
      ‖nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j x)‖ₑ ≤ B * m) :
    ∀ᶠ L : ℝ in atTop, ‖nativeInitialColumn D g w L j‖ₑ ≤
      B * (if j = 0 then M else θ ^ (j-1) * (B₀ * M)) := by
  have h := nativeRemainderEvolution_eventually_of_uvStep_and_rowStep D g w
    (fun L => nativeCalibratedInsertion D g w L 0 -
      nativeFiniteDensity D g w L 0 • nativeSourceUnit D g w L 0)
    rep θ B₀ M hseed hfirst hstep j
  filter_upwards [h, hread] with L hm hr
  exact hr _ _ hm

/-- Combine the birth and UV columns at the source-path rate. Each
birth and transfer hypothesis is eventual only at its own fixed depth. -/
theorem nativeColumns_eventually_norm_le_of_rowSteps
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (rep : (L : ℝ) → ℕ → Alg (irDim (packet7InitialRadius D) L) → ℝ≥0∞ → Prop)
    (A B U V : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    let r := decay (3/4)
    let a := ENNReal.ofReal (A * ‖g‖)
    let u := ENNReal.ofReal (U * ‖g‖)
    (∀ t, ∀ᶠ L : ℝ in atTop, rep L (t+1)
      (nativeReceivingRemainder D g w L t (nativeSourceUnit D g w L t)) a) →
    (∀ᶠ L : ℝ in atTop, rep L 0
      (nativeCalibratedInsertion D g w L 0 -
        nativeFiniteDensity D g w L 0 • nativeSourceUnit D g w L 0) u) →
    (∀ᶠ L : ℝ in atTop, ∀ x m, rep L 0 x m →
      rep L 1 (nativeReceivingRemainder D g w L 0 x) (ENNReal.ofReal V * m)) →
    (∀ k, 1 ≤ k → ∀ᶠ L : ℝ in atTop, ∀ x m, rep L k x m →
      rep L (k+1) (nativeReceivingRemainder D g w L k x) (ENNReal.ofReal r * m)) →
    (∀ k, ∀ᶠ L : ℝ in atTop, ∀ x m, rep L k x m →
      ‖nativeOutgoingProbe D g w L (k+1) (nativeReceivingTransfer D g L k x)‖ₑ ≤ ENNReal.ofReal B * m) →
    (∀ j, ∀ᶠ L : ℝ in atTop, ‖nativeBirthColumn D g w L j j‖ ≤ A * ‖g‖) →
    ∀ j t, t ≤ j → ∀ᶠ L : ℝ in atTop,
      ‖nativeBirthColumn D g w L j t + (if t = 0 then nativeInitialColumn D g w L j else 0)‖ ≤
        (max A (B*A/r) + max (B*U) (B*(V*U)/r)) * ‖g‖ * r^(j-t) := by
  intro r a u hBirth hUV hFirst hStep hRead hLocal j t ht
  have hr : 0 < r := decay_pos _
  let C := max A (B*A/r)
  let C₀ := max (B*U) (B*(V*U)/r)
  have hC₀ : 0 ≤ C₀ := (mul_nonneg hB hU).trans (le_max_left ..)
  have hBirthNorm : ∀ᶠ L : ℝ in atTop, ‖nativeBirthColumn D g w L j t‖ ≤ C * ‖g‖ * r^(j-t) := by
    rcases ht.lt_or_eq with h | hEq
    · have hLag : j-t = j-(t+1)+1 := by omega
      filter_upwards [nativeBirthColumn_eventually_enorm_le_of_rowStep D g w t j h rep
        (ENNReal.ofReal r) (ENNReal.ofReal B) a (hBirth t)
        (fun k hk => hStep k (by omega)) (hRead j)] with L hL
      dsimp only [a] at hL
      rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hB, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hL
      calc
        _ ≤ B * (r^(j-(t+1)) * (A * ‖g‖)) := hL
        _ = (B*A/r) * ‖g‖ * r^(j-t) := by rw [hLag, pow_succ]; field_simp <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)) (by positivity)
    · subst t
      filter_upwards [hLocal j] with L hL
      simpa only [Nat.sub_self, pow_zero, mul_one] using
        hL.trans (mul_le_mul_of_nonneg_right (le_max_left A (B*A/r)) (norm_nonneg _))
  have hInitialNorm (k : ℕ) : ∀ᶠ L : ℝ in atTop, ‖nativeInitialColumn D g w L k‖ ≤ C₀ * ‖g‖ * r^k := by
    have h := nativeInitialColumn_eventually_enorm_le_of_rowStep D g w k rep
      (ENNReal.ofReal r) (ENNReal.ofReal V) (ENNReal.ofReal B) u hUV hFirst hStep (hRead k)
    filter_upwards [h] with L hL
    dsimp only [u] at hL
    cases k with
    | zero =>
      simp only [ite_true] at hL
      rw [← ENNReal.ofReal_mul hB, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hL
      rw [pow_zero, mul_one]
      rw [← mul_assoc] at hL
      exact hL.trans (mul_le_mul_of_nonneg_right (le_max_left (B*U) (B*(V*U)/r)) (norm_nonneg _))
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hL
      rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul hV, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hB, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hL
      calc
        _ ≤ B * (r^k * (V * (U * ‖g‖))) := hL
        _ = (B*(V*U)/r) * ‖g‖ * r^(k+1) := by rw [pow_succ]; field_simp <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)) (by positivity)
  filter_upwards [hBirthNorm, hInitialNorm j] with L hb hu
  have hUVNorm : ‖if t = 0 then nativeInitialColumn D g w L j else 0‖ ≤ C₀ * ‖g‖ * r^(j-t) := by
    by_cases h : t = 0
    · simpa [h] using hu
    · simpa only [ite_eq_right h, norm_zero] using
        (by positivity : 0 ≤ C₀ * ‖g‖ * r^(j-t))
  exact (norm_add_le _ _).trans ((add_le_add hb hUVNorm).trans_eq (by dsimp only [C, C₀]; ring))

end TiltedIsing.Impl.Reference.Packet7R1
