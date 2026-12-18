-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.RootingClasses
public import TiltedIsing.Frozen.Defs.IsingEnergy

/-! # The physical graph area and frozen bond energy
§6.2.3 [`sec:hmsos-rooting`]; the proof of Proposition 6.19 [`prop:physical-interface-law`]. Count horizontal bonds by the
integer interval between adjacent graph heights, and vertical bonds by
the single cut in each base column. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
noncomputable section
open scoped Classical BigOperators

/-- The frozen Ising bond count of a graph is its SOS gradient energy
plus one horizontal plaquette per physical base square, §6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalGraph_isingEnergy (n : ℕ+) (H : ℤ × ℤ → ℤ) :
    (TiltedIsing.isingEnergy n (occupiedCubeConfiguration H) : ℤ) =
      ((n : ℕ) : ℤ)^2 + TiltedIsing.sosEnergy n H := by
  let cell := Finset.Ico (0 : ℤ) (n : ℕ) ×ˢ Finset.Ico (0 : ℤ) (n : ℕ)
  let I (p : (ℤ × ℤ) × Fin 3) : Finset ℤ :=
    if p.2 = 0 then Finset.Ico (min (H p.1) (H (p.1.1+1,p.1.2)))
      (max (H p.1) (H (p.1.1+1,p.1.2)))
    else if p.2 = 1 then Finset.Ico (min (H p.1) (H (p.1.1,p.1.2+1)))
      (max (H p.1) (H (p.1.1,p.1.2+1)))
    else Finset.Ico (H p.1-1) (H p.1)
  let f : (Σ _ : (ℤ × ℤ) × Fin 3, ℤ) ↪ (ℤ × ℤ × ℤ) × Fin 3 :=
    ⟨fun p => ((p.1.1.1,p.1.1.2,p.2),p.1.2),by
      rintro ⟨⟨⟨x,y⟩,i⟩,z⟩ ⟨⟨⟨x',y'⟩,i'⟩,z'⟩ he
      cases he
      rfl⟩
  let E := ((cell ×ˢ (Finset.univ : Finset (Fin 3))).sigma I).map f
  have hmem (x y z : ℤ) (i : Fin 3) :
      ((x,y,z),i) ∈ E ↔ (x,y) ∈ cell ∧ z ∈ I ((x,y),i) := by
    constructor
    · rintro hm
      obtain ⟨⟨⟨⟨x',y'⟩,i'⟩,z'⟩,hp,he⟩ := Finset.mem_map.mp hm
      change ((x',y',z'),i') = ((x,y,z),i) at he
      cases he
      exact ⟨(Finset.mem_product.mp (Finset.mem_sigma.mp hp).1).1,
        (Finset.mem_sigma.mp hp).2⟩
    · rintro ⟨hx,hz⟩
      apply Finset.mem_map.mpr
      exact ⟨⟨((x,y),i),z⟩,Finset.mem_sigma.mpr
        ⟨Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩,hz⟩,rfl⟩
  have hset : {p : (ℤ × ℤ × ℤ) × Fin 3 |
      0 ≤ p.1.1 ∧ p.1.1 < ((n : ℕ) : ℤ) ∧ 0 ≤ p.1.2.1 ∧ p.1.2.1 < ((n : ℕ) : ℤ) ∧
      occupiedCubeConfiguration H p.1 ≠ occupiedCubeConfiguration H
        (p.1 + ![((1 : ℤ), (0 : ℤ), (0 : ℤ)), (0, 1, 0), (0, 0, 1)] p.2)} =
      (E : Set _) := by
    ext ⟨⟨x,y,z⟩,i⟩
    rw [Finset.mem_coe,hmem]
    fin_cases i <;>
      simp [cell,I,occupiedCubeConfiguration,Prod.add_def] <;> omega
  have hcard (p : (ℤ × ℤ) × Fin 3) : (I p).card =
      if p.2 = 0 then (max (H p.1) (H (p.1.1+1,p.1.2)) -
        min (H p.1) (H (p.1.1+1,p.1.2))).toNat
      else if p.2 = 1 then (max (H p.1) (H (p.1.1,p.1.2+1)) -
        min (H p.1) (H (p.1.1,p.1.2+1))).toNat else 1 := by
    rcases p with ⟨x,i⟩
    fin_cases i <;> simp [I,Int.card_Ico]
  unfold TiltedIsing.isingEnergy
  rw [hset,Set.ncard_coe_finset]
  change (E.card : ℤ) = _
  simp only [E,Finset.card_map,Finset.card_sigma,hcard,Finset.sum_product]
  simp only [Fin.sum_univ_succ,Fin.isValue,Fin.reduceFinMk,Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two,Finset.sum_empty,add_zero,ite_true,ite_false]
  push_cast
  simp only [Int.toNat_of_nonneg (sub_nonneg.mpr (min_le_max)),max_sub_min_eq_abs]
  unfold TiltedIsing.sosEnergy
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_product,
    Int.card_Ico,Nat.cast_mul,nsmul_eq_mul]
  simp [cell,abs_sub_comm]
  <;> ring

end
end TiltedIsing.Impl.Transfer
