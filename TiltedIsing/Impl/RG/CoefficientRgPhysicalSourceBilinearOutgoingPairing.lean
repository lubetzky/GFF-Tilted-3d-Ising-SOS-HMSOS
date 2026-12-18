-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingSum
import Mathlib.Tactic

/-! # Testing the outgoing remainder after the absolute datum sum -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators Classical

private theorem one_le_displacement_of_ne_zero {z : ℤ × ℤ} (hz : z ≠ 0) :
    1 ≤ ‖rgIntegerDisplacement z‖ := by
  rw [rgIntegerDisplacement, Prod.norm_def]
  by_cases h : z.1 = 0
  · have h' : z.2 ≠ 0 := fun hh => hz (Prod.ext h hh)
    have hp : (0 : ℤ) < |z.2| := abs_pos.mpr h'
    apply le_max_of_le_right
    rw [Real.norm_eq_abs]
    change 1 ≤ |(z.2 : ℝ)|
    exact_mod_cast (show (1 : ℤ) ≤ |z.2| by omega)
  · have hp : (0 : ℤ) < |z.1| := abs_pos.mpr h
    apply le_max_of_le_left
    rw [Real.norm_eq_abs]
    change 1 ≤ |(z.1 : ℝ)|
    exact_mod_cast (show (1 : ℤ) ≤ |z.1| by omega)

/-- A bounded positional test that vanishes at the local bilinear
coordinate is dominated on each fixed label row by the outgoing
remainder weight (Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawOutgoingTest_le_of_bounded {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (k : ℕ) (α : Fin (2 * k + 2) → JetLeg)
    (ψ : (Fin (2 * k + 2) → ℤ × ℤ) → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hψ : ∀ x, ‖ψ x‖ ≤ B)
    (hlocal : k + jetWordOrder α = 0 → ψ 0 = 0) :
    ∃ C ≥ 0, ∀ x,
      ‖ψ x‖ ≤ C * sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) ⟨k, α, x⟩ := by
  let t := s / 2
  have ht : 0 < t := by dsimp only [t]; positivity
  let c := (ρ ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)) *
    t ^ (k + jetWordOrder α)
  have hc : 0 < c := by dsimp only [c]; positivity
  let m := min 1 t
  have hm : 0 < m := lt_min zero_lt_one ht
  let C := B / (c * m)
  have hC : 0 ≤ C := div_nonneg hB (mul_nonneg hc.le hm.le)
  refine ⟨C, hC, ?_⟩
  intro x
  let R := if k + jetWordOrder α = 0 then t * ∑ l, ‖rgIntegerDisplacement (x l)‖ else 1
  let W := sourceRGRawAnchoredRemainderWeight 0 κ ρ t ⟨k, α, x⟩
  have he : W = c * R * jetPositionWeight κ t (Fin.cons 0 x) := by
    simp only [W, c, R, sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight,
      sourceRGRawSourceWeight, jetPositionWeight, zero_mul, Real.exp_zero, mul_one]
  have hJ : 1 ≤ jetPositionWeight κ t (Fin.cons 0 x) := by
    unfold jetPositionWeight
    exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  by_cases h : k + jetWordOrder α = 0 ∧ x = 0
  · rw [h.2, hlocal h.1, norm_zero]
    have hW : 0 ≤ W := by
      rw [he]
      unfold R
      split <;> positivity
    simpa only [h.2, W] using mul_nonneg hC hW
  · have hR : m ≤ R := by
      unfold R
      split
      · rename_i hzero
        have hx : x ≠ 0 := fun hx => h ⟨hzero, hx⟩
        have hsome : ∃ l, x l ≠ 0 := by
          contrapose! hx
          exact funext hx
        obtain ⟨l, hl⟩ := hsome
        have hl' := one_le_displacement_of_ne_zero hl
        have hsum : 1 ≤ ∑ l, ‖rgIntegerDisplacement (x l)‖ :=
          hl'.trans (Finset.single_le_sum (f := fun v => ‖rgIntegerDisplacement (x v)‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ l))
        exact (min_le_right 1 t).trans (le_mul_of_one_le_right ht.le hsum)
      · exact min_le_left 1 t
    change ‖ψ x‖ ≤ C * W
    have hW : c * m ≤ W := by
      rw [he]
      exact (mul_le_mul_of_nonneg_left hR hc.le).trans
        (le_mul_of_one_le_right (mul_nonneg hc.le (hm.le.trans hR)) hJ)
    calc
      _ ≤ B := hψ x
      _ = C * (c * m) := (div_mul_cancel₀ B (mul_pos hc hm).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hW hC

/-- The summed coefficients can be tested on an outgoing remainder
row by exchanging the datum and position sums. Only local-zero tests
are required in the leading bilinear row (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawOutgoingPairing_tsum_eq_of_weightedMass
    {A : Type*} {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (T : SourceRGRawSourceIndex → A → ℂ)
    (hT : Summable fun v : SourceRGRawSourceIndex × A =>
      sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) v.1 * ‖T v.1 v.2‖)
    (k : ℕ) (α : Fin (2 * k + 2) → JetLeg)
    (ψ : (Fin (2 * k + 2) → ℤ × ℤ) → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hψ : ∀ x, ‖ψ x‖ ≤ B)
    (hlocal : k + jetWordOrder α = 0 → ψ 0 = 0) :
    let row (x : Fin (2 * k + 2) → ℤ × ℤ) := ⟨k, α, x⟩
    Summable (fun v : (Fin (2 * k + 2) → ℤ × ℤ) × A => ‖T (row v.1) v.2 * ψ v.1‖) ∧
      (∑' x, (∑' a, T (row x) a) * ψ x) = ∑' a, ∑' x, T (row x) a * ψ x := by
  intro row
  let e (v : (Fin (2 * k + 2) → ℤ × ℤ) × A) : SourceRGRawSourceIndex × A :=
    (row v.1, v.2)
  have he : Function.Injective e := by
    rintro ⟨x, a⟩ ⟨x', a'⟩ h
    have hx : x = x' := congrArg Prod.snd (Sigma.mk.inj (congrArg Prod.fst h)).2.eq
    have ha : a = a' := congrArg Prod.snd h
    subst x'
    subst a'
    rfl
  obtain ⟨C, hC, hdom⟩ := sourceRGRawOutgoingTest_le_of_bounded hκ hρ hs k α ψ hB hψ hlocal
  let F (v : (Fin (2 * k + 2) → ℤ × ℤ) × A) := T (row v.1) v.2 * ψ v.1
  have h := ((hT.comp_injective he).mul_left C).of_nonneg_of_le
    (fun v => norm_nonneg (F v)) (fun v => by
      dsimp only [F, e, Function.comp_apply, row]
      rw [norm_mul]
      calc
        _ ≤ ‖T ⟨k, α, v.1⟩ v.2‖ *
            (C * sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) ⟨k, α, v.1⟩) :=
          mul_le_mul_of_nonneg_left (hdom v.1) (norm_nonneg _)
        _ = _ := by ring)
  refine ⟨h, ?_⟩
  calc
    _ = ∑' x, ∑' a, T (row x) a * ψ x :=
      tsum_congr fun x => tsum_mul_right.symm
    _ = ∑' v, F v := h.of_norm.tsum_prod.symm
    _ = ∑' v : A × (Fin (2 * k + 2) → ℤ × ℤ), F v.swap :=
      (Equiv.prodComm (Fin (2 * k + 2) → ℤ × ℤ) A).tsum_eq (fun v => F v.swap)
    _ = _ := h.of_norm.prod_symm.tsum_prod

/-- The outgoing low-field product with the local value removed
in the leading bilinear sector (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
@[expose] noncomputable def sourceRGRawOutgoingLowTest {R : ℝ} {k : ℕ}
    (φ : JetLowFamily R (2 * k + 2)) (α : Fin (2 * k + 2) → JetLeg)
    (x : Fin (2 * k + 2) → ℤ × ℤ) : ℂ :=
  (∏ i, φ.jetValue i (α i) (x i)) -
    if k + jetWordOrder α = 0 then ∏ i, φ.jetValue i (α i) 0 else 0

/-- The actual localized low-field test exchanges the summed
representatives and the position sum on each retained row. -/
theorem sourceRGRawOutgoingLowTest_tsum_eq_of_weightedMass
    {A : Type*} {κ ρ s R : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (T : SourceRGRawSourceIndex → A → ℂ)
    (hT : Summable fun v : SourceRGRawSourceIndex × A =>
      sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) v.1 * ‖T v.1 v.2‖)
    (k : ℕ) (φ : JetLowFamily R (2 * k + 2)) (α : Fin (2 * k + 2) → JetLeg) :
    let row (x : Fin (2 * k + 2) → ℤ × ℤ) := ⟨k, α, x⟩
    let ψ := sourceRGRawOutgoingLowTest φ α
    Summable (fun v : (Fin (2 * k + 2) → ℤ × ℤ) × A => ‖T (row v.1) v.2 * ψ v.1‖) ∧
      (∑' x, (∑' a, T (row x) a) * ψ x) = ∑' a, ∑' x, T (row x) a * ψ x := by
  let B := ∏ i, ∫ p, ‖((φ i (α i).1).jet (α i).2).density p‖
    ∂((φ i (α i).1).jet (α i).2).spectralMeasure
  have hB : 0 ≤ B := Finset.prod_nonneg fun _ _ => MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)
  have hnorm (x : Fin (2 * k + 2) → ℤ × ℤ) : ‖∏ i, φ.jetValue i (α i) (x i)‖ ≤ B := by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => ((φ i (α i).1).jet (α i).2).norm_value_le _)
  apply sourceRGRawOutgoingPairing_tsum_eq_of_weightedMass hκ hρ hs T hT k α
    (sourceRGRawOutgoingLowTest φ α) (B := B + B) (add_nonneg hB hB)
  · intro x
    unfold sourceRGRawOutgoingLowTest
    split
    · exact (norm_sub_le _ _).trans (add_le_add (hnorm x) (hnorm 0))
    · rw [sub_zero]
      exact (hnorm x).trans (le_add_of_nonneg_right hB)
  · intro h
    simp [sourceRGRawOutgoingLowTest, h]

end TiltedIsing.Impl.RG
