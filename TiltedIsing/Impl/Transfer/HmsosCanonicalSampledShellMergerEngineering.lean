-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TiltedIsing.Impl.RG.JetKernelOneStepEngineering
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFPositiveMass
import Mathlib.Tactic

/-! # Engineering normalization for a shell with fixed physical sources -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- For a nonempty marked set, the area factors from the pinned tree
convert the positive-source children to fixed-source units. The root
uses the next-scale fixed-source units. Ordinary children keep the
usual area normalization (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_mergerEngineering_eq
    {V : Type*} [Fintype V] [DecidableEq V] (pins : Finset V)
    (hpins : pins.Nonempty) {s : ℝ} (hs : 0 < s) (W M : V → ℝ) :
    4 * (s / 2) ^ 2 * (s ^ 2) ^ (pins.card - 1) *
        (∏ i, ((s ^ 2)⁻¹ * W i) * M i) =
      ∏ i, (if i ∈ pins then W i else (s ^ 2)⁻¹ * W i) * M i := by
  let A (i : V) := ((s ^ 2)⁻¹ * W i) * M i
  have hA (i : V) :
      (if i ∈ pins then s ^ 2 else 1) * A i =
        (if i ∈ pins then W i else (s ^ 2)⁻¹ * W i) * M i := by
    by_cases hi : i ∈ pins
    · simp only [ite_eq_left hi, A]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]
    · simp only [ite_eq_right hi, one_mul, A]
  rw [Finset.prod_congr rfl (fun i _ => (hA i).symm),
    Finset.prod_mul_distrib (f := fun i => if i ∈ pins then s ^ 2 else 1)]
  have hprod : (∏ i : V, if i ∈ pins then s ^ 2 else 1) = (s ^ 2) ^ pins.card := by
    rw [Finset.prod_ite_mem_eq, Finset.prod_const]
  rw [hprod, show (s ^ 2) ^ pins.card = s ^ 2 * (s ^ 2) ^ (pins.card - 1) by
    nth_rw 1 [← Nat.sub_add_cancel hpins.card_pos]
    rw [pow_succ']]
  change 4 * (s / 2) ^ 2 * (s ^ 2) ^ (pins.card - 1) * (∏ i, A i) =
    s ^ 2 * (s ^ 2) ^ (pins.card - 1) * (∏ i, A i)
  ring

/-- Half-scale engineering of the connected marked majorant. Each
additional pinned child contributes its area gain exactly once. The
coefficient of the product uses the same tree and field selection
costs for all nonzero source orders, including the scalar output
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_markedHalfScale_factor
    {r q k : ℕ} (f e : Fin (r + 1) → ℕ)
    (hf : (∑ i, f i) = 2 * q + 2 * k) (he : (∑ i, e i) = 2 * k)
    (hle : ∀ i, e i ≤ f i) (hq : r ≤ q)
    (pins : Finset (Fin (r + 1))) (hpins : pins.Nonempty)
    {ρ s Cgram Cint : ℝ} {ζ : ℂ} (hρ : 0 < ρ) (hs : 0 < s)
    (hgram : 0 < Cgram) (hζ : ζ ≠ 0) (M : Fin (r + 1) → ℝ) :
    let A := ρ ^ (2 * k) * (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ k‖ * ‖((r + 1).factorial : ℂ)⁻¹‖
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let τ := Real.sqrt Cgram / ρ
    let W (i : Fin (r + 1)) := ρ ^ (f i) * (Real.sqrt s) ^ (f i)
    ((s / 2) ^ 2 * A) * (((s ^ 2) ^ r)⁻¹ * (s ^ 2) ^ (pins.card - 1)) *
        ((Cgram * s) ^ (q - r) * (Cint * s) ^ r) * ∏ i, M i =
      ((Cint / Cgram) ^ r / ((r + 1).factorial : ℝ)) *
        (∏ i, a ^ (e i) * τ ^ (f i - e i)) *
          ∏ i, (if i ∈ pins then W i else (s ^ 2)⁻¹ * W i) * M i := by
  intro A a τ W
  let ratio := Cint / Cgram
  let B := ratio ^ r / ((r + 1).factorial : ℝ) * ∏ i, a ^ (e i) * τ ^ (f i - e i)
  have hratio : Cint * s = ratio * (Cgram * s) := by
    dsimp only [ratio]
    field_simp [hgram.ne']
  have hcov : (Cgram * s) ^ (q - r) * (Cint * s) ^ r = (Cgram * s) ^ q * ratio ^ r := by
    rw [hratio, mul_pow ratio (Cgram * s), mul_comm (ratio ^ r), ← mul_assoc,
      ← pow_add, Nat.sub_add_cancel hq]
  have hcomp : (∑ i, (f i - e i)) = 2 * q := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => hle i), hf, he, Nat.add_sub_cancel]
  have hEng : A * (Cgram * s) ^ q * ratio ^ r * ((s ^ 2) ^ r)⁻¹ =
      (4 * B) * ∏ i, (s ^ 2)⁻¹ * W i := by
    have h := jetKernelOneStep_engineering_factor (r + 1) q k ρ s Cgram ζ hρ hs hgram hζ
    change A * (Cgram * s) ^ q =
      (4 / ((r + 1).factorial : ℝ) * a ^ (2 * k) * τ ^ (2 * q)) *
        (s ^ 2)⁻¹ * ρ ^ (2 * q + 2 * k) * (Real.sqrt s) ^ (2 * q + 2 * k) at h
    rw [h]
    simp only [B, W, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow_eq_pow_sum, hf, he, hcomp, ← inv_pow, pow_succ']
    ring
  rw [hcov]
  change _ = B * _
  calc
    _ = ((s / 2) ^ 2 * (s ^ 2) ^ (pins.card - 1)) *
        (A * (Cgram * s) ^ q * ratio ^ r * ((s ^ 2) ^ r)⁻¹) * ∏ i, M i := by ring
    _ = B * (4 * (s / 2) ^ 2 * (s ^ 2) ^ (pins.card - 1) *
        (∏ i, ((s ^ 2)⁻¹ * W i) * M i)) := by
      rw [hEng, Finset.prod_mul_distrib (f := fun i => (s ^ 2)⁻¹ * W i)]
      ring
    _ = _ := by rw [hmsosSampledShell_mergerEngineering_eq pins hpins hs W M]

set_option backward.isDefEq.respectTransparency false in
/-- A selected winding mass is measured with the common unit-Gram
normalization. Restoring its covariance factors and changing to
fixed-source units spends the field-degree reserve on the marked
cofactor and line counts. The resulting two inflated field costs
are the arguments of the complete selection bound
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_windingHalfScale_le
    {r q k : ℕ} (f e : Fin (r + 1) → ℕ)
    (hf : (∑ i, f i) = 2 * q + 2 * k) (he : (∑ i, e i) = 2 * k)
    (hle : ∀ i, e i ≤ f i) (hq : r ≤ q)
    (pins : Finset (Fin (r + 1))) (hpins : pins.Nonempty)
    {ρ s Cgram Λ ε : ℝ} {ζ : ℂ} (hρ : 0 < ρ) (hs : 0 < s)
    (hgram : 0 < Cgram) (hζ : ζ ≠ 0) (M : Fin (r + 1) → ℝ) (mass : ℝ) :
    let A := ρ ^ (2 * k) * (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ k‖ * ‖((r + 1).factorial : ℂ)⁻¹‖
    let R := (4 / 5 : ℝ) ^ (∑ i, f i)
    let a := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
    let τ := (5 / 4 : ℝ) * (Real.sqrt Cgram / ρ)
    let W (i : Fin (r + 1)) := ρ ^ (f i) * (Real.sqrt s) ^ (f i)
    R * (s ^ 2) ^ r * mass ≤ ε * ((s ^ 2) ^ (pins.card - 1) * (Λ ^ r * ∏ i, M i)) →
    ((s / 2) ^ 2 * A) * ((Cgram * s) ^ q * mass) ≤
      ε * (Λ ^ r / ((r + 1).factorial : ℝ)) *
        (∏ i, a ^ (e i) * τ ^ (f i - e i)) *
        ∏ i, (if i ∈ pins then W i else (s ^ 2)⁻¹ * W i) * M i := by
  intro A R a τ W hmass
  let B := (s / 2) ^ 2 * A
  let C := (Cgram * s) ^ q
  let S := (s ^ 2) ^ r
  let L := (s ^ 2) ^ (pins.card - 1)
  let P := ∏ i, (if i ∈ pins then W i else (s ^ 2)⁻¹ * W i) * M i
  have hR : 0 < R := by dsimp only [R]; positivity
  have hS : 0 < S := by dsimp only [S]; positivity
  have hB : 0 ≤ B := by dsimp only [B, A]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hfactor := hmsosSampledShell_markedHalfScale_factor (Cint := Λ * Cgram) f e hf he hle hq
    pins hpins hρ hs hgram hζ M
  have hcov : (Cgram * s) ^ (q - r) * (Λ * Cgram * s) ^ r = Λ ^ r * C := by
    calc
      _ = Λ ^ r * ((Cgram * s) ^ (q - r) * (Cgram * s) ^ r) := by
        rw [mul_assoc Λ, mul_pow Λ]
        ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hq]
  have hquot : Λ * Cgram / Cgram = Λ := by field_simp [hgram.ne']
  dsimp only at hfactor
  rw [hcov, hquot, finiteVolumeBBF_selection_degree_reserve f e hle] at hfactor
  change B * (S⁻¹ * L) * (Λ ^ r * C) * (∏ i, M i) =
    (Λ ^ r / ((r + 1).factorial : ℝ)) * (R * ∏ i, a ^ (e i) * τ ^ (f i - e i)) * P at hfactor
  change R * S * mass ≤ ε * (L * (Λ ^ r * ∏ i, M i)) at hmass
  change B * (C * mass) ≤ _
  refine le_of_mul_le_mul_left ?_ hR
  calc
    _ = (B * C * S⁻¹) * (R * S * mass) := by field_simp
    _ ≤ (B * C * S⁻¹) * (ε * (L * (Λ ^ r * ∏ i, M i))) :=
      mul_le_mul_of_nonneg_left hmass (mul_nonneg (mul_nonneg hB hC) (inv_nonneg.mpr hS.le))
    _ = ε * (B * (S⁻¹ * L) * (Λ ^ r * C) * (∏ i, M i)) := by ring
    _ = _ := by rw [hfactor]; change _ = R * (ε * (Λ ^ r / _) * _ * P); ring

end TiltedIsing.Impl.Transfer

end
