-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityGraphMoments
import Mathlib.Tactic

/-! # Joint first moments of shifted signed Wick graphs -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- Absolute summability of a connected graph with variable internal
word displacements, including a first moment at the retained leg.
A shifted collection of increments is still injective at fixed
internal positions. The cost of the shifts is paid by their joint
first moment, while the shell factors are summed in their actual
position arguments (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem DiracConnectedIncidence.shiftedMoment_summable
    {V Y : Type*} {q : ℕ} (G : DiracConnectedIncidence V q) (v : V)
    (A : Y → ℂ) (δ : Y → Fin q → ℤ × ℤ) (η : Y → ℤ × ℤ)
    (g : Fin q → ℤ × ℤ → ℂ)
    (hA : Summable (fun y => (1 + ‖η y‖ + ∑ i, ‖δ y i‖) * ‖A y‖))
    (hg : ∀ i, Summable (fun z => (1 + ‖z‖) * ‖g i z‖)) :
    Summable (fun y : Y × DiracAnchoredPositions G =>
      (1 + ‖y.2.val v + η y.1‖) * ‖A y.1‖ * ∏ i, ‖g i (G.increments y.2 i + δ y.1 i)‖) := by
  obtain ⟨C, _, hpos⟩ := G.position_le_increments v
  let B := max 1 C
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  let U (y : Y) := (1 + ‖η y‖ + ∑ i, ‖δ y i‖) * ‖A y‖
  let f (i : Fin q) (z : ℤ × ℤ) := (1 + ‖z‖) * ‖g i z‖
  let Z (z : Fin q → ℤ × ℤ) := ∏ i, f i (z i)
  have hZ : Summable Z := dirac_independent_edge_product_summable q f hg (fun _ _ => by positivity)
  have hprod : Summable (fun yz : Y × (Fin q → ℤ × ℤ) => U yz.1 * Z yz.2) := by
    apply (summable_prod_of_nonneg (fun yz => mul_nonneg (by dsimp [U]; positivity)
      (Finset.prod_nonneg fun _ _ => by dsimp [f]; positivity))).mpr
    refine ⟨fun y => hZ.mul_left (U y), ?_⟩
    change Summable (fun y => ∑' z, U y * Z z)
    simpa only [hZ.tsum_mul_left] using hA.mul_right (∑' z, Z z)
  let E (y : Y × DiracAnchoredPositions G) : Y × (Fin q → ℤ × ℤ) :=
    (y.1, fun i => G.increments y.2 i + δ y.1 i)
  have hE : Function.Injective E := by
    rintro ⟨y, x⟩ ⟨z, t⟩ he
    have h : y = z := congrArg Prod.fst he
    subst z
    have hi (i : Fin q) : G.increments x i + δ y i = G.increments t i + δ y i :=
      congrFun (congrArg Prod.snd he) i
    exact congrArg (fun x => (y, x)) (G.increments_injective (funext fun i => add_right_cancel (hi i)))
  apply ((hprod.comp_injective hE).mul_left (B * (1 + q))).of_nonneg_of_le
    (fun _ => by positivity)
  rintro ⟨y, x⟩
  let e := fun i => G.increments x i + δ y i
  let M := 1 + ‖η y‖ + ∑ i, ‖δ y i‖
  let P := ∏ i, ‖g i (e i)‖
  have hM : 1 ≤ M := by
    dsimp [M]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hZpos : 0 ≤ Z e := Finset.prod_nonneg fun _ _ => by dsimp [f]; positivity
  have hP : P ≤ Z e := by
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
  have hterm (i : Fin q) : ‖e i‖ * P ≤ Z e := by
    have ht : f i (e i) = (1 + ‖e i‖) * ‖g i (e i)‖ := rfl
    have hp' (j : Fin q) : ‖g j (e j)‖ ≤ f j (e j) :=
      le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
    calc
      _ ≤ (1 + ‖e i‖) * P := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = f i (e i) * ∏ j ∈ Finset.univ.erase i, ‖g j (e j)‖ := by
        rw [ht, mul_assoc, Finset.mul_prod_erase Finset.univ
          (fun j => ‖g j (e j)‖) (Finset.mem_univ i)]
      _ ≤ f i (e i) * ∏ j ∈ Finset.univ.erase i, f j (e j) :=
        mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hp' j)) (by dsimp [f]; positivity)
      _ = Z e := Finset.mul_prod_erase Finset.univ (fun j => f j (e j)) (Finset.mem_univ i)
  have hs (i : Fin q) : ‖G.increments x i‖ ≤ ‖e i‖ + ‖δ y i‖ := by
    have h : G.increments x i = e i - δ y i := (add_sub_cancel_right _ _).symm
    rw [h]
    exact norm_sub_le _ _
  have hv : 1 + ‖x.val v + η y‖ ≤ B * (M + ∑ i, ‖e i‖) := by
    have ha := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q))) (fun i _ => hs i)
    rw [Finset.sum_add_distrib] at ha
    calc
      _ ≤ 1 + (C * ∑ i, ‖G.increments x i‖) + ‖η y‖ := by
        linarith [norm_add_le (x.val v) (η y), hpos x]
      _ ≤ B * ((∑ i, ‖e i‖) + ∑ i, ‖δ y i‖) + B * (1 + ‖η y‖) := by
        have hincr := mul_le_mul (le_max_right 1 C) ha
          (Finset.sum_nonneg fun _ _ => norm_nonneg _) hB
        linarith [le_mul_of_one_le_left (by positivity : 0 ≤ 1 + ‖η y‖) (le_max_left 1 C)]
      _ ≤ B * (M + ∑ i, ‖e i‖) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) hB
  have hsum : (∑ i, ‖e i‖) * P ≤ q * Z e := by
    rw [Finset.sum_mul]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q))) (fun i _ => hterm i))
  have H : (M + ∑ i, ‖e i‖) * P ≤ (1 + q) * M * Z e := by
    rw [add_mul]
    calc
      _ ≤ M * Z e + q * Z e := add_le_add (mul_le_mul_of_nonneg_left hP (by positivity)) hsum
      _ ≤ M * Z e + (q * M) * Z e :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (Nat.cast_nonneg _) hM) hZpos)
      _ = _ := by ring
  change (1 + ‖x.val v + η y‖) * ‖A y‖ * P ≤ (B * (1 + q)) * (U y * Z e)
  calc
    _ ≤ (B * (M + ∑ i, ‖e i‖)) * ‖A y‖ * P := by gcongr
    _ = (B * ‖A y‖) * ((M + ∑ i, ‖e i‖) * P) := by ring
    _ ≤ (B * ‖A y‖) * ((1 + q) * M * Z e) := mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by dsimp [U, M]; ring

end TiltedIsing.Impl.RG
