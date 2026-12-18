-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairCoefficient
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairCoefficient
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareOrderedMasks
import Mathlib.Tactic

/-! # The fixed-site directed contraction on a complete unary sector -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- A raw unary row with the first fast block black and the second white. -/
@[expose] noncomputable def printedPreparedUnaryDirectedRow {m N : ℕ}
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    (v : Fin N → JetLeg × Position) (z : Fin (m + m) → JetLeg × Position) : ℂ :=
  if PrintedPreparedBareOrdered (Fin.append z v) then
    printedPreparedUnaryFixedSiteRow g K v z else 0

private theorem directedRow_perm {m N : ℕ}
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    (π : Equiv.Perm (Fin N)) (v : Fin N → JetLeg × Position) (z : Fin (m + m) → JetLeg × Position) :
    printedPreparedUnaryDirectedRow g K (v ∘ π) z =
      (Equiv.Perm.sign π : ℂ) * printedPreparedUnaryDirectedRow g K v z := by
  have hp : PrintedPreparedBareOrdered (Fin.append z (v ∘ π)) ↔
      PrintedPreparedBareOrdered (Fin.append z v) := by
    simp only [PrintedPreparedBareOrdered, Fin.append_left]
  unfold printedPreparedUnaryDirectedRow
  by_cases h : PrintedPreparedBareOrdered (Fin.append z v)
  · rw [if_pos (hp.mpr h), if_pos h]
    exact unaryFixedSiteRow_perm g K π v z
  · rw [if_neg (fun h' => h (hp.mp h')), if_neg h, mul_zero]

private theorem directedRow_factor (m N : ℕ) :
    let f := m + m + N
    ((f.choose N : ℂ) * ((m + m).choose m : ℂ) * (N.factorial : ℂ)) *
      (printedPreparedFibreFactor f * pairNormalization m) =
    pairNormalization m / (m.factorial : ℂ)^2 := by
  intro f
  have h₁ : (f.choose N : ℂ) * ((m + m).factorial : ℂ) * (N.factorial : ℂ) =
      (f.factorial : ℂ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial (m + m) N
  have h₂ : ((m + m).choose m : ℂ) * (m.factorial : ℂ) * (m.factorial : ℂ) =
      ((m + m).factorial : ℂ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m m
  have hf : (f.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero f
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have h : (f.choose N : ℂ) * ((m + m).choose m : ℂ) *
      (N.factorial : ℂ) * (m.factorial : ℂ)^2 = (f.factorial : ℂ) := by
    calc
      _ = (f.choose N : ℂ) *
          (((m + m).choose m : ℂ) * (m.factorial : ℂ) * (m.factorial : ℂ)) *
          (N.factorial : ℂ) := by ring
      _ = _ := by rw [h₂, h₁]
  unfold printedPreparedFibreFactor
  field_simp
  linear_combination pairNormalization m * h

/-- Summing the selection and colour masks at fixed retained sites gives
one directed determinant, divided by the two fast ordering factorials.
The retained permutation sign cancels against antisymmetry before the
next shell is contracted. -/
theorem printedPreparedUnary_sum_masks_value_of_mask_summable {f m N : ℕ}
    (hf : f + 2 = m + m + N) (hN : 2 ≤ N) (he : Even (f + 2))
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    (v : Fin N → JetLeg × Position)
    (hK : ∀ (π : Equiv.Perm (Fin N)) (P : (Fin (m + m) → JetLeg × Position) → Prop),
      Summable (fun z => if P z then printedPreparedUnaryFixedSiteRow g K (v ∘ π) z else 0)) :
    let I := JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => N)
    let J (S : I) := JetKernelOneStepColorFiber (fun _ : Fin 1 => f) (fun _ => N) S
    (∑ S : I, ∑ b : J S,
      (JetKernel.oneStepColorContraction g 1
        (jetKernelOneStepDatumOfFiber (by decide) _ _ S b) (fun _ => K)).value N
        (fun j => (v j).1) (fun j => (v j).2)) =
      (pairNormalization m / (m.factorial : ℂ)^2) * ∑' z, printedPreparedUnaryDirectedRow (m := m) g K v z := by
  classical
  intro I J
  let d (S : I) (b : J S) :=
    jetKernelOneStepDatumOfFiber (by decide : 0 < 1) (fun _ => f) (fun _ => N) S b
  let A := printedPreparedFibreFactor (m + m + N) * pairNormalization m
  have hExt (S : I) (b : J S) : (d S b).external = N := by
    have h := (d S b).external_eq
    rw [Fin.sum_univ_one] at h
    exact h.trans rfl
  have hAll (S : I) (b : J S) :
      (d S b).pairs + (d S b).pairs + (d S b).external = m + m + N := by
    rw [← (d S b).total_degree, Fin.sum_univ_one]
    exact hf
  have hPair (S : I) (b : J S) : (d S b).pairs = m := by
    have ht := hAll S b
    rw [hExt] at ht
    omega
  let M (S : I) (b : J S) (π : Equiv.Perm (Fin N)) (z : Fin (m + m) → JetLeg × Position) :=
    if (d S b).mask 0 (fun j => (Fin.append z (v ∘ π)
      (Fin.cast (hAll S b) (((d S b).family.words 0).get j))).1)
    then printedPreparedUnaryFixedSiteRow g K (v ∘ π) z else 0
  have hs (S : I) (b : J S) (π : Equiv.Perm (Fin N)) : Summable (M S b π) :=
    hK π _
  have hRow (S : I) (b : J S) :
      (JetKernel.oneStepColorContraction g 1 (d S b) (fun _ => K)).value N
        (fun j => (v j).1) (fun j => (v j).2) =
        A * ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' z, M S b π z :=
    unaryColour_value_reindex g (d S b) (hPair S b) (hExt S b) K v
  have hMasks (S : I) (π : Equiv.Perm (Fin N)) (z : Fin (m + m) → JetLeg × Position) :
      (∑ b : J S, M S b π z) =
        ((m + m).choose m : ℂ) * printedPreparedUnaryDirectedRow g K (v ∘ π) z := by
    let V := Fin.append z (v ∘ π)
    let U := printedPreparedUnaryFixedSiteRow g K (v ∘ π) z
    have h := printedPreparedBare_sum_orderedMasks S hf hN he (fun j => (V j).1) U
    refine h.trans ?_
    change (if PrintedPreparedBareOrdered V then ((m + m).choose m : ℂ) * U else 0) =
      ((m + m).choose m : ℂ) * (if PrintedPreparedBareOrdered V then U else 0)
    split_ifs <;> first | rfl | exact (mul_zero _).symm
  have hOne (S : I) (π : Equiv.Perm (Fin N)) :
      (∑ b : J S, ∑' z, M S b π z) =
        ((m + m).choose m : ℂ) * ((Equiv.Perm.sign π : ℂ) *
          ∑' z, printedPreparedUnaryDirectedRow (m := m) g K v z) := by
    rw [← Summable.tsum_finsetSum (fun b _ => hs S b π)]
    simp_rw [hMasks S π, directedRow_perm g K π v, tsum_mul_left]
  have hSign (π : Equiv.Perm (Fin N)) (x : ℂ) :
      (Equiv.Perm.sign π : ℂ) * (((m + m).choose m : ℂ) * ((Equiv.Perm.sign π : ℂ) * x)) =
        ((m + m).choose m : ℂ) * x := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  let R := ∑' z, printedPreparedUnaryDirectedRow (m := m) g K v z
  change (∑ S : I, ∑ b : J S,
    (JetKernel.oneStepColorContraction g 1 (d S b) (fun _ => K)).value N
      (fun j => (v j).1) (fun j => (v j).2)) = _
  have hSector (S : I) :
      (∑ b : J S, (JetKernel.oneStepColorContraction g 1 (d S b) (fun _ => K)).value N
        (fun j => (v j).1) (fun j => (v j).2)) =
        A * ((N.factorial : ℂ) * (((m + m).choose m : ℂ) * R)) := by
    simp_rw [hRow S]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    simp_rw [← Finset.mul_sum, hOne S]
    change (∑ π : Equiv.Perm (Fin N),
      (Equiv.Perm.sign π : ℂ) * (((m + m).choose m : ℂ) *
        ((Equiv.Perm.sign π : ℂ) * R))) = _
    simp_rw [hSign]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hSector]
  rw [Finset.sum_const, Finset.card_univ, jetKernelOneStepSelections_card, Fin.prod_univ_one,
    nsmul_eq_mul]
  change (f + 2).choose N * (A * ((N.factorial : ℂ) * (((m + m).choose m : ℂ) * R))) = _
  calc
    _ = ((((m + m + N).choose N : ℂ) * ((m + m).choose m : ℂ) * (N.factorial : ℂ)) * A) * R := by
      rw [hf]
      ring
    _ = _ := by rw [directedRow_factor]

/-- Finite pinned support supplies the fixed-site mask majorant. -/
theorem printedPreparedUnary_sum_masks_value {f m N : ℕ}
    (hf : f + 2 = m + m + N) (hN : 2 ≤ N) (he : Even (f + 2))
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    (v : Fin N → JetLeg × Position)
    (hK : ∀ i x, {u : Fin (m + m + N) → JetLeg × Position |
      (u i).2 = x ∧ K.value (m + m + N) (fun j => (u j).1) (fun j => (u j).2) ≠ 0}.Finite) :
    let I := JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => N)
    let J (S : I) := JetKernelOneStepColorFiber (fun _ : Fin 1 => f) (fun _ => N) S
    (∑ S : I, ∑ b : J S,
      (JetKernel.oneStepColorContraction g 1
        (jetKernelOneStepDatumOfFiber (by decide) _ _ S b) (fun _ => K)).value N
        (fun j => (v j).1) (fun j => (v j).2)) =
      (pairNormalization m / (m.factorial : ℂ)^2) * ∑' z, printedPreparedUnaryDirectedRow (m := m) g K v z := by
  apply printedPreparedUnary_sum_masks_value_of_mask_summable hf hN he g K v
  intro π P
  exact unaryFixedSiteRow_withMask_summable g K ⟨0, by omega⟩ (v ∘ π) hK P

end TiltedIsing.Impl.Reference.GMT17Printed
