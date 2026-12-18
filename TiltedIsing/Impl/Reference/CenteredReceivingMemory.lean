-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeLagRows
import Mathlib.Tactic

/-! # Propagation on the centered source space -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The signed trim lands in the kernel of the outgoing probe whenever
that probe reads its local unit as one. -/
theorem read_trimSourceTransfer_eq_zero
    (T : ℕ → E →ₗ[ℂ] E) (read : ℕ → E →ₗ[ℂ] ℂ) (unit : ℕ → E)
    (j : ℕ) (hunit : read (j + 1) (unit (j + 1)) = 1) (x : E) :
    read (j + 1) (trimSourceTransfer T read unit j x) = 0 := by
  simp [trimSourceTransfer, hunit]

/-- The centered size bound iterates on the probe kernel at each depth.
The incoming unit has probe one and has its own birth estimate. -/
theorem centeredSourceRemainderEvolution_size_le
    (T : ℕ → E →ₗ[ℂ] E) (read : ℕ → E →ₗ[ℂ] ℂ) (unit : ℕ → E)
    (size : ℕ → E → ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hunit : ∀ j, read j (unit j) = 1)
    (hstep : ∀ j x, read j x = 0 →
      size (j + 1) (trimSourceTransfer T read unit j x) ≤ θ * size j x)
    (b j : ℕ) (hb : b ≤ j) (x : E) (hx : read b x = 0) :
    let R := trimSourceTransfer T read unit
    let y := sourceRemainderEvolution R b j x
    read j y = 0 ∧ size j y ≤ θ ^ (j - b) * size b x := by
  intro R y
  change read j (sourceRemainderEvolution R b j x) = 0 ∧
    size j (sourceRemainderEvolution R b j x) ≤ θ ^ (j - b) * size b x
  induction j, hb using Nat.le_induction with
  | base => simpa [sourceRemainderEvolution_self] using hx
  | succ j hj ih =>
    rw [sourceRemainderEvolution, ite_eq_left hj, LinearMap.comp_apply]
    refine ⟨read_trimSourceTransfer_eq_zero T read unit j (hunit _) _, ?_⟩
    calc
      _ ≤ θ * size j (sourceRemainderEvolution R b j x) := hstep j _ ih.1
      _ ≤ θ * (θ ^ (j - b) * size b x) := mul_le_mul_of_nonneg_left ih.2 hθ
      _ = _ := by rw [show j + 1 - b = (j - b) + 1 by omega, pow_succ']; ring

/-- The signed lag bound uses a readout estimate and a contraction only
on centered inputs. The local birth and the direct readout of the unit
are charged separately. The initial remainder contributes to the same
column at maximal lag (the proof of Proposition 5.31 [`prop:source-flow-bound`]; the proof of Proposition 5.50 [`thm:sharp-source-flow`]). -/
theorem sourceReceivingLag_le_of_centered_oneStep
    (T : ℕ → E →ₗ[ℂ] E) (read : ℕ → E →ₗ[ℂ] ℂ) (unit : ℕ → E)
    (X₀ : E) (a : ℕ → ℂ) (size : ℕ → E → ℝ) {A B I η : ℝ}
    (hB : 0 ≤ B) (hI : 0 ≤ I) (hη : 0 ≤ η)
    (hunit : ∀ j, read j (unit j) = 1) (hX₀ : read 0 X₀ = 0) :
    let R := trimSourceTransfer T read unit
    let θ := decay (3 / 4)
    (∀ j x, read j x = 0 → size (j + 1) (R j x) ≤ θ * size j x) →
    (∀ j x, read j x = 0 → ‖read (j + 1) (T j x)‖ ≤ B * size j x) →
    (∀ j, size (j + 1) (R j (unit j)) ≤ A * η) →
    (∀ j, ‖read (j + 1) (T j (unit j)) - a j‖ ≤ A * η) →
    size 0 X₀ ≤ I * η →
    ∀ j t, t ≤ j →
      let born := if t = j then read (j + 1) (T j (unit j)) - a j
        else read (j + 1) (T j (sourceRemainderEvolution R (t + 1) j (R t (unit t))))
      let initial := if t = 0 then read (j + 1) (T j (sourceRemainderEvolution R 0 j X₀)) else 0
      ‖born + initial‖ ≤ (max A (B * A / θ) + B * I) * η * θ ^ (j - t) := by
  intro R θ hstep hread hbirth hlocal hinit j t ht born initial
  have hθ : 0 < θ := decay_pos _
  have propagate (b : ℕ) (hb : b ≤ j) (x : E) (hx : read b x = 0) {M : ℝ}
      (hsize : size b x ≤ M) :
      ‖read (j + 1) (T j (sourceRemainderEvolution R b j x))‖ ≤ B * (θ ^ (j - b) * M) := by
    obtain ⟨hy, hs⟩ := centeredSourceRemainderEvolution_size_le T read unit size hθ.le
      hunit hstep b j hb x hx
    exact (hread j _ hy).trans (mul_le_mul_of_nonneg_left
      (hs.trans (mul_le_mul_of_nonneg_left hsize (pow_nonneg hθ.le _))) hB)
  have hu : ‖born‖ ≤ max A (B * A / θ) * η * θ ^ (j - t) := by
    rcases eq_or_lt_of_le ht with hEq | hlt
    · subst t
      simpa only [born, ite_true, Nat.sub_self, pow_zero, mul_one] using
        (hlocal j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hη)
    · simp only [born, hlt.ne, ite_false]
      calc
        _ ≤ B * (θ ^ (j - (t + 1)) * (A * η)) :=
          propagate (t + 1) (Nat.succ_le_of_lt hlt) (R t (unit t))
            (read_trimSourceTransfer_eq_zero T read unit t (hunit _) _) (hbirth t)
        _ = (B * A / θ) * η * θ ^ (j - t) := by
          rw [show j - t = (j - (t + 1)) + 1 by omega, pow_succ]
          field_simp [hθ.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hη) (pow_nonneg hθ.le _)
  have hi : ‖initial‖ ≤ (B * I) * η * θ ^ (j - t) := by
    by_cases ht₀ : t = 0
    · simpa only [initial, ht₀, ite_true, mul_assoc, mul_left_comm, mul_comm] using
        propagate 0 (Nat.zero_le j) X₀ hX₀ hinit
    · simpa only [initial, ht₀, ite_false, norm_zero] using
        (show 0 ≤ (B * I) * η * θ ^ (j - t) by positivity)
  exact (norm_add_le born initial).trans ((add_le_add hu hi).trans_eq (by ring))

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- Apply the centered propagation bound to the actual finite native
columns. At depth zero the initial term and unit birth are both present. -/
theorem nativeReceivingLag_le_of_centered_oneStep
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hdiv : ∀ j, nativeDivisor D g j ≠ 0)
    (size : ℕ → Alg (irDim (packet7InitialRadius D) L) → ℝ) {A B I : ℝ}
    (hB : 0 ≤ B) (hI : 0 ≤ I) :
    let T := nativeReceivingTransfer D g L
    let R := nativeReceivingRemainder D g w L
    let read := nativeOutgoingProbe D g w L
    let unit := nativeSourceUnit D g w L
    let X₀ := nativeCalibratedInsertion D g w L 0 - nativeFiniteDensity D g w L 0 • unit 0
    let θ := decay (3 / 4)
    (∀ j x, read j x = 0 → size (j + 1) (R j x) ≤ θ * size j x) →
    (∀ j x, read j x = 0 → ‖read (j + 1) (T j x)‖ ≤ B * size j x) →
    (∀ j, size (j + 1) (R j (unit j)) ≤ A * ‖g‖) →
    (∀ j, ‖read (j + 1) (T j (unit j)) - nativeCarry D j g‖ ≤ A * ‖g‖) →
    size 0 X₀ ≤ I * ‖g‖ →
    ∀ j t, t ≤ j →
      ‖nativeBirthColumn D g w L j t + (if t = 0 then nativeInitialColumn D g w L j else 0)‖ ≤
        (max A (B * A / θ) + B * I) * ‖g‖ * θ ^ (j - t) := by
  intro T R read unit X₀ θ hstep hread hbirth hlocal hinit
  have hunit (j : ℕ) : read j (unit j) = 1 := nativeOutgoingProbe_unit w hL hn j (hdiv j)
  have hX₀ : read 0 X₀ = 0 := by
    simp only [X₀, map_sub, map_smul, hunit, smul_eq_mul, mul_one]
    exact sub_self (nativeFiniteDensity D g w L 0)
  intro j t ht
  have H := sourceReceivingLag_le_of_centered_oneStep T read unit X₀ (fun j => nativeCarry D j g)
    size hB hI (norm_nonneg g) hunit hX₀ hstep hread hbirth hlocal hinit j t ht
  have hR : nativeReceivingRemainder D g w L =
      trimSourceTransfer (nativeReceivingTransfer D g L) (nativeOutgoingProbe D g w L)
        (nativeSourceUnit D g w L) := rfl
  simpa only [nativeBirthColumn, nativeInitialColumn, R, hR, X₀,
    T, read, unit, θ] using H

end TiltedIsing.Impl.Reference.Packet7R1
