-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSignedWords
import Mathlib.Tactic

/-! # Summing the restored fast colors after resolving a pairing

A single pair forces equal Majorana colors. Two disjoint pairs give
independent copies of that color sum, including when a fast
pairing has one cross line and one line within a plaquette.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- A fast pairing uses the full restored color sum and gives the
original-field covariance at the signed displacement. -/
theorem planeTopFastPairColorSum (x y : Position) :
    (∑ a : Fin 4, ∑ b : Fin 4, constantSiteVector x a * constantSiteVector y b *
      planeCovariance 0 0 (x, a) (y, b)) = planeTopPhysicalLine (x - y) := by
  rw [← planeTopPhysicalLine_eq_restored_pair]
  apply Finset.sum_congr rfl
  intro a _
  refine Finset.sum_eq_single_of_mem a (Finset.mem_univ a) ?_
  intro b _ hb
  simp [planeCovariance, Ne.symm hb]

/-- The color factor of two disjoint fast pairs is the product of
their two original-field covariances. -/
theorem planeTopFastDoublePairColorSum (x y u v : Position) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (constantSiteVector x a * constantSiteVector y b * planeCovariance 0 0 (x, a) (y, b)) *
      (constantSiteVector u c * constantSiteVector v d * planeCovariance 0 0 (u, c) (v, d))) =
      planeTopPhysicalLine (x - y) * planeTopPhysicalLine (u - v) := by
  calc
    _ = (∑ a : Fin 4, ∑ b : Fin 4, constantSiteVector x a * constantSiteVector y b *
          planeCovariance 0 0 (x, a) (y, b)) *
        (∑ c : Fin 4, ∑ d : Fin 4, constantSiteVector u c * constantSiteVector v d *
          planeCovariance 0 0 (u, c) (v, d)) := by
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = _ := by rw [planeTopFastPairColorSum, planeTopFastPairColorSum]

/-- With an ordered retained word and one fast pair, the full color
sum factors into the external readout and the original-field line.
The order of the pair in the splitting equivalence fixes its
displacement sign. -/
theorem planeTopSinglePair_fullColorSum {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (slots : Fin n ⊕ Fin 2 ≃ α) (pos : α → Position) (weight : (Fin n → Fin 4) → ℂ) :
    let x := pos (slots (Sum.inr 0))
    let y := pos (slots (Sum.inr 1))
    (∑ color : α → Fin 4,
      weight (fun i => color (slots (Sum.inl i))) *
        (∏ a, constantSiteVector (pos a) (color a)) *
        planeCovariance 0 0 (x, color (slots (Sum.inr 0))) (y, color (slots (Sum.inr 1)))) =
    (∑ color : Fin n → Fin 4, weight color *
      ∏ i, constantSiteVector (pos (slots (Sum.inl i))) (color i)) * planeTopPhysicalLine (x - y) := by
  classical
  intro x y
  let E := ((Equiv.arrowCongr slots.symm (Equiv.refl (Fin 4))).trans
      (Equiv.sumArrowEquivProdArrow (Fin n) (Fin 2) (Fin 4))).trans
    ((Equiv.refl (Fin n → Fin 4)).prodCongr (finTwoArrowEquiv (Fin 4)))
  let F (c : Fin n → Fin 4) := weight c *
    ∏ i, constantSiteVector (pos (slots (Sum.inl i))) (c i)
  let H (a b : Fin 4) := constantSiteVector x a * constantSiteVector y b *
    planeCovariance 0 0 (x, a) (y, b)
  calc
    _ = ∑ p : (Fin n → Fin 4) × (Fin 4 × Fin 4), F p.1 * H p.2.1 p.2.2 := by
      apply Fintype.sum_equiv E
      intro c
      have hprod := Fintype.prod_equiv slots
        (fun a => constantSiteVector (pos (slots a)) (c (slots a)))
        (fun a => constantSiteVector (pos a) (c a)) (fun _ => rfl)
      rw [Fintype.prod_sum_type, Fin.prod_univ_two] at hprod
      rw [← hprod]
      change _ = F (fun i => c (slots (Sum.inl i))) *
        H (c (slots (Sum.inr 0))) (c (slots (Sum.inr 1)))
      dsimp only [F, H, x, y]
      ring
    _ = (∑ c, F c) * (∑ a : Fin 4, ∑ b : Fin 4, H a b) := by
      simp only [Fintype.sum_prod_type]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = _ := by rw [show (∑ a : Fin 4, ∑ b : Fin 4, H a b) =
      planeTopPhysicalLine (x - y) from planeTopFastPairColorSum x y]

end TiltedIsing.Impl.Reference.GMT17Native
