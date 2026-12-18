-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellMergerEngineering
import Mathlib.Tactic

/-! # Separate point costs in the fixed-source winding normalization -/

public section

namespace TiltedIsing.Impl.Transfer

/-- The integrated edge cost is the base for the arity count. Each
extra pin replaces that cost by the point cost and contributes one
power of the incoming scale after the pinned child's normalization. -/
theorem hmsosSampledShell_windingPinCosts_eq
    {r : ℕ} (pins : Finset (Fin (r + 1))) {s Λ point : ℝ}
    (hΛ : 0 < Λ) (M : Fin (r + 1) → ℝ) :
    let k := pins.card - 1
    ((point ^ k * Λ ^ (r - k)) * (s ^ 2) ^ k) * ∏ i, M i =
      (s ^ 2) ^ k * (Λ ^ r * ∏ i, M i) * (point / Λ) ^ k := by
  intro k
  have hcard := Finset.card_le_univ pins
  rw [Fintype.card_fin] at hcard
  have hk : k ≤ r := by dsimp only [k]; omega
  have hpow : (point / Λ) ^ k * Λ ^ k = point ^ k := by
    rw [← mul_pow, div_mul_cancel₀ _ hΛ.ne']
  calc
    _ = (point / Λ) ^ k * (Λ ^ k * Λ ^ (r - k)) *
        (s ^ 2) ^ k * ∏ i, M i := by rw [← hpow]; ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hk]; ring

set_option backward.isDefEq.respectTransparency false in
/-- Restore the physical Gram power and outgoing field multiplier,
using the wider degree weight only in the incoming child profiles.
The winding injection is now in the engineering units of the
successor shell (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_windingHalfScale_le_of_pointCosts
    {r q k : ℕ} (f e : Fin (r + 1) → ℕ)
    (hf : (∑ i, f i) = 2 * q + 2 * k) (he : (∑ i, e i) = 2 * k)
    (hle : ∀ i, e i ≤ f i) (hq : r ≤ q)
    (pins : Finset (Fin (r + 1))) (hpins : pins.Nonempty)
    {ρOut ρWide s Cgram Λ point ε : ℝ} {ζ : ℂ} (hρOut : 0 ≤ ρOut) (hρWide : 0 < ρWide)
    (hs : 0 < s) (hgram : 0 < Cgram) (hζ : ζ ≠ 0) (hΛ : 0 < Λ)
    (M : Fin (r + 1) → ℝ) (mass : ℝ) :
    let p := pins.card - 1
    let A := ρOut ^ (2 * k) * (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ k‖ * ‖((r + 1).factorial : ℂ)⁻¹‖
    let R := (4 / 5 : ℝ) ^ (∑ i, f i)
    let a := (ρOut / ρWide) * ((5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)))
    let τ := (5 / 4 : ℝ) * (Real.sqrt Cgram / ρWide)
    let W (i : Fin (r + 1)) := ρWide ^ (f i) * (Real.sqrt s) ^ (f i)
    let P (i : Fin (r + 1)) := (if i ∈ pins then s⁻¹ else (s ^ 2)⁻¹) * W i * M i
    R * (s ^ 2) ^ r * mass ≤ ε *
      (((point ^ p * Λ ^ (r - p)) * (s ^ 2) ^ p) * ∏ i, M i) →
    ((s / 2) ^ 2 * A) * ((Cgram * s) ^ q * mass) ≤
      (ε * s) * (Λ ^ r / ((r + 1).factorial : ℝ)) *
        (∏ i, a ^ (e i) * τ ^ (f i - e i)) *
        (s * point / Λ) ^ p * ∏ i, P i := by
  intro p A R a τ W P hMass
  rw [hmsosSampledShell_windingPinCosts_eq pins hΛ M] at hMass
  have hMass' : R * (s ^ 2) ^ r * mass ≤
      (ε * (point / Λ) ^ p) * ((s ^ 2) ^ p * (Λ ^ r * ∏ i, M i)) :=
    hMass.trans_eq (by ring)
  have hBound := hmsosSampledShell_windingHalfScale_le f e hf he hle hq pins hpins
    hρWide hs hgram hζ M mass hMass'
  dsimp only at hBound
  let η := ρOut / ρWide
  let aWide := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
  let AWide := ρWide ^ (2 * k) * (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 2) *
    ‖ζ⁻¹ ^ k‖ * ‖((r + 1).factorial : ℂ)⁻¹‖
  have hEta : 0 ≤ η := div_nonneg hρOut hρWide.le
  have hAWide : A = η ^ (2 * k) * AWide := by
    dsimp only [A, AWide]
    rw [show ρOut = η * ρWide from (div_mul_cancel₀ ρOut hρWide.ne').symm, mul_pow]
    ring
  have hLeg : η ^ (2 * k) * (∏ i, aWide ^ (e i) * τ ^ (f i - e i)) =
      ∏ i, a ^ (e i) * τ ^ (f i - e i) := by
    rw [← he, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    change η ^ (e i) * (aWide ^ (e i) * τ ^ (f i - e i)) =
      (η * aWide) ^ (e i) * τ ^ (f i - e i)
    rw [mul_pow η aWide]
    exact (mul_assoc _ _ _).symm
  have hChild : (∏ i, (if i ∈ pins then W i else (s ^ 2)⁻¹ * W i) * M i) =
      s ^ pins.card * ∏ i, P i := by
    have hEach (i : Fin (r + 1)) :
        (if i ∈ pins then W i else (s ^ 2)⁻¹ * W i) * M i =
          (if i ∈ pins then s else 1) * P i := by
      by_cases hi : i ∈ pins
      · simp only [P, ite_eq_left hi]
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
      · simp only [P, ite_eq_right hi, one_mul]
    simp only [hEach, Finset.prod_mul_distrib (f := fun i => if i ∈ pins then s else 1),
      Finset.prod_ite_mem_eq, Finset.prod_const]
  have hRest : s ^ pins.card * (point / Λ) ^ p = s * (s * point / Λ) ^ p := by
    rw [show pins.card = p + 1 from (Nat.sub_add_cancel hpins.card_pos).symm,
      pow_succ', show s * point / Λ = s * (point / Λ) by ring, mul_pow, mul_assoc]
  change _ ≤ _ at hBound
  have hBound' := mul_le_mul_of_nonneg_left hBound (pow_nonneg hEta (2 * k))
  calc
    _ = η ^ (2 * k) * (((s / 2) ^ 2 * AWide) * ((Cgram * s) ^ q * mass)) := by rw [hAWide]; ring
    _ ≤ _ := hBound'
    _ = _ := by
      change η ^ (2 * k) * ((ε * (point / Λ) ^ p) * (Λ ^ r / _) *
        (∏ i, aWide ^ (e i) * τ ^ (f i - e i)) *
        (∏ i, (if i ∈ pins then W i else (s ^ 2)⁻¹ * W i) * M i)) = _
      rw [hChild]
      calc
        _ = (ε * (s ^ pins.card * (point / Λ) ^ p)) * (Λ ^ r / ((r + 1).factorial : ℝ)) *
            (η ^ (2 * k) * ∏ i, aWide ^ (e i) * τ ^ (f i - e i)) * ∏ i, P i := by ring
        _ = _ := by rw [hLeg, hRest]; ring

end TiltedIsing.Impl.Transfer

end
