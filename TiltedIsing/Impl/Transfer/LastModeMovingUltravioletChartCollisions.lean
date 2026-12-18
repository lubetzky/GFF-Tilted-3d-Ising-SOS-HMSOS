-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartReadout
import Mathlib.Tactic

/-! # Repeated physical generators in the ordered ultraviolet chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

/-- A row with repeated physical generators has zero alternating chart
coefficient at every translating origin. This holds termwise for any
support coefficient, including the regular planar and actual moving
logarithm coefficients (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletAlternatingRow_zero_of_collision
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
    (τ : Fin 2 → AddChar HexCoord ℂ) {d n : ℕ}
    (out : Fin (2 * d) ≃ (HexCoord ⧸ Γ) × Bool)
    (c : Finset (Fin (2 * d)) → ℂ)
    (b : Fin (n + 2) → Bool) (w : Fin (n + 2) → Fin 2)
    (x : Fin (n + 1) → HexCoord ⧸ Γ) :
    let z : Fin (n + 2) → HexCoord ⧸ Γ := Fin.cons 0 x
    let K := lastMode_ultravioletGroupedSiteRows (fun j => (out j).2) (fun j => (out j).1) c
    ¬ Function.Injective (fun j => (z j, b j)) →
    finiteVolumeBBFAlternatingRow Γ τ
      (lastModeUltravioletRelativeRows Γ τ (lastModeUltravioletMeanRows Γ K) n)
      (ultravioletWordLabels id b w) x = 0 := by
  intro z K hcollision
  rw [lastMode_ultravioletAlternatingRow_eq_orderedSupport Γ τ out c b w x]
  have hz (t : HexCoord ⧸ Γ) :
      ExteriorAlgebra.ιMulti ℂ (n + 2)
        (fun j => (Pi.single (out.symm (z j + t, b j)) 1 : GeneratorSpace d)) = 0 := by
    apply AlternatingMap.map_eq_zero_of_not_injective
    intro hinj
    apply hcollision
    intro i j hij
    apply hinj
    have hi : z i = z j := congrArg Prod.fst hij
    have hj : b i = b j := congrArg Prod.snd hij
    simp only [hi, hj]
  dsimp only [z] at hz
  simp only [hz, map_zero, zero_mul, Finset.sum_const_zero, mul_zero]

/-- A support coefficient that vanishes on unequal colour counts also
vanishes on all unbalanced rows of the alternating chart. Coincident
generators are handled by the alternating product (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_ultravioletAlternatingRow_zero_of_unbalanced
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
    (τ : Fin 2 → AddChar HexCoord ℂ) {d n : ℕ}
    (out : Fin (2 * d) ≃ (HexCoord ⧸ Γ) × Bool)
    (c : Finset (Fin (2 * d)) → ℂ)
    (b : Fin (n + 2) → Bool) (w : Fin (n + 2) → Fin 2)
    (x : Fin (n + 1) → HexCoord ⧸ Γ)
    (hc : ∀ U : Finset (Fin (2 * d)),
      (U.filter fun j => (out j).2 = true).card ≠
        (U.filter fun j => (out j).2 = false).card → c U = 0)
    (hb : (Finset.univ.filter fun j => b j = true).card ≠
      (Finset.univ.filter fun j => b j = false).card) :
    let K := lastMode_ultravioletGroupedSiteRows (fun j => (out j).2) (fun j => (out j).1) c
    finiteVolumeBBFAlternatingRow Γ τ
      (lastModeUltravioletRelativeRows Γ τ (lastModeUltravioletMeanRows Γ K) n)
      (ultravioletWordLabels id b w) x = 0 := by
  intro K
  let z : Fin (n + 2) → HexCoord ⧸ Γ := Fin.cons 0 x
  by_cases hword : Function.Injective (fun j => (z j, b j))
  · let v (t : HexCoord ⧸ Γ) j := out.symm (z j + t, b j)
    have hv (t : HexCoord ⧸ Γ) : Function.Injective (v t) := by
      intro i j h
      have hh : (z i + t, b i) = (z j + t, b j) := out.symm.injective h
      have hp : z i + t = z j + t := congrArg Prod.fst hh
      have hcol : b i = b j := congrArg Prod.snd hh
      exact hword (Prod.ext (add_right_cancel hp) hcol)
    have hcol (t : HexCoord ⧸ Γ) (j : Fin (n + 2)) : (out (v t j)).2 = b j :=
      congrArg Prod.snd (out.apply_symm_apply _)
    have hcount (t : HexCoord ⧸ Γ) (a : Bool) :
        ((Finset.univ.image (v t)).filter fun j => (out j).2 = a).card =
          (Finset.univ.filter fun j => b j = a).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ (hv t)]
      simp only [hcol]
    have hzero (t : HexCoord ⧸ Γ) : c (Finset.univ.image (v t)) = 0 := by
      apply hc
      rw [hcount, hcount]
      exact hb
    rw [lastMode_ultravioletAlternatingRow_eq_orderedSupport Γ τ out c b w x]
    dsimp only [v, z] at hzero
    simp only [hzero, mul_zero, Finset.sum_const_zero]
  · exact lastMode_ultravioletAlternatingRow_zero_of_collision Γ τ out c b w x hword

end TiltedIsing.Impl.Transfer
