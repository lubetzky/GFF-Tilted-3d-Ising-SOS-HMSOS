-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellIncrement
import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputEmptyBlock
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellArity

/-! # Reindexing the common-input shell increment by occupied blocks -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The exact connected increment pairs the lower and empty shell on each
occupied block. All occupied blocks use the same measures on both bands. -/
theorem nativeUVC3PinnedInputShellIncrement_eq_blockDifferences
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M h : ℕ) (K : NativeUVC3PinnedCoefficients)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) :
    let A := referenceUV_incomingFamilies (r := r) (q := q)
    let block (l : ℤ) (S : A) :=
      let layout := referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)
      let ι := (Fintype.equivFin S.val).symm
      nativeUVC3PinnedInputShellBlock L hL (M+1) l (h+1 : ℕ) S.val layout u α
        (fun β i => K (layout.couplingOrder (ι i)) (layout.sourceOrder (ι i)) (ι i).val.2.val
          (χ ∘ layout.sourceLabels (ι i)) (β i))
    nativeUVC3PinnedInputShellIncrement (r := r) L hL M h K χ u α j =
      ∑ S ∈ A.attach, ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
        (block h S - block (h+1 : ℕ) S) := by
  classical
  intro A block
  let shell (l : ℤ) (b : ℕ) :=
    nativeUVC3PinnedInputShellArity (r := r) L hL M l (h+1 : ℕ) b K χ u α j
  let δ (S : A) := ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
    (block h S - block (h+1 : ℕ) S)
  have hpos (S : A) : 0 < S.val.card := by
    obtain ⟨i⟩ := (inferInstance : Nonempty (Fin (r+q)))
    have hc := referenceUV_incomingBlocks_filter_card_eq_one S.val (referenceUV_incomingFamily_full S) i
    have hl := Finset.card_filter_le S.val (fun B => i ∈ B.1.val)
    omega
  have hgroup (k : ℕ) :
      ∑ S ∈ A.attach.filter (fun S => S.val.card-1 = k), δ S =
        shell h (k+1) - shell (h+1 : ℕ) (k+1) := by
    unfold shell nativeUVC3PinnedInputShellArity
    rw [← Finset.sum_sub_distrib]
    have hs : A.attach.filter (fun S => S.val.card-1 = k) =
        A.attach.filter (fun S => S.val.card = k+1) := by
      ext S
      simp only [Finset.mem_filter]
      have hp := hpos S
      rw [show S.val.card - 1 = k ↔ S.val.card = k+1 by omega]
    rw [hs]
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only [δ, block]
    rw [map_sub, smul_sub]
  have hmap : ∀ S ∈ A.attach, S.val.card-1 ∈ Finset.range (r+q) := by
    intro S _
    have hp := hpos S
    have hc := incomingFamily_card_le S
    exact Finset.mem_range.mpr (by omega)
  have hup (k : ℕ) : shell (h+1 : ℕ) (k+2) = 0 := by
    unfold shell nativeUVC3PinnedInputShellArity
    refine Finset.sum_eq_zero fun S hS => ?_
    have hc := (Finset.mem_filter.mp hS).2
    dsimp only
    rw [nativeUVC3PinnedInputShellBlock_emptyBand_eq_zero_of_many L hL (M+1)
      (h+1 : ℕ) S.val (by omega) _ u α, map_zero, smul_zero]
  change _ = ∑ S ∈ A.attach, δ S
  rw [← Finset.sum_fiberwise_of_maps_to hmap δ]
  simp only [hgroup]
  have hr : r+q = (r+q-1)+1 := by
    obtain ⟨i⟩ := (inferInstance : Nonempty (Fin (r+q)))
    have hi := i.isLt
    omega
  conv_rhs => rw [hr, Finset.sum_range_succ']
  simp only [show ∀ k : ℕ, k + 1 + 1 = k + 2 by omega, hup, sub_zero, zero_add]
  rw [add_comm]
  unfold nativeUVC3PinnedInputShellIncrement nativeUVC3PinnedInputNonlinearShell
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rfl

end TiltedIsing.Impl.Reference
