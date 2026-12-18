-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthFamily
public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrackRead
public import TiltedIsing.Impl.RG.DensityTransferHistoryRouting

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- Both singleton vertices use the same one-source table and all
ordinary vertices use the zero-source table. -/
@[expose] def wardEarlierJoinBirthSlotKind (r : ℕ) (k : Fin (r+2)) : Fin 2 :=
  ⟨earlierJoinBirthArity r k, by unfold earlierJoinBirthArity; split <;> omega⟩

@[simp] theorem wardEarlierJoinBirthSlotKind_left (r : ℕ) (k : Fin r) :
    wardEarlierJoinBirthSlotKind r (Fin.castAdd 2 k) = 0 :=
  Fin.ext (if_neg (not_le.mpr k.isLt))

@[simp] theorem wardEarlierJoinBirthSlotKind_right (r : ℕ) (k : Fin 2) :
    wardEarlierJoinBirthSlotKind r (Fin.natAdd r k) = 1 :=
  Fin.ext (if_pos (Nat.le_add_right r _))

/-- At birth, the two marked vertices each pay the single divided
singleton price. -/
theorem wardEarlierJoinBirthSlot_budget_prod (B : Fin 2 → ℝ≥0∞) (r : ℕ) :
    (∏ k : Fin (r+2), B (wardEarlierJoinBirthSlotKind r k)) = (B 1 * B 1) * (B 0)^r := by
  simp only [Fin.prod_univ_add, wardEarlierJoinBirthSlotKind_left, wardEarlierJoinBirthSlotKind_right,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_two, mul_comm]

set_option backward.isDefEq.respectTransparency false in
/-- Assemble the ordinary and singleton reads in the signed vertex order
used by the birth coefficient. -/
theorem wardEarlierJoinBirthSlotRows_masked_hasSum_of_reads
    (w : Window) (j : ℕ) (g d : ℂ) {I : Type}
    (row : ∀ m : Fin 2, I → NativeEarlierJoinWord m.val) :
    let D := w.D
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c w.L j
    let V := p8Exponent D g w.L j
    ∀ (X Y : Alg (irDim c w.L)) (n : ℤ × ℤ),
      let q (k : Fin 2) := if k = 0 then -n else n
      (∀ u, HasSum (fun a => (basis _).coord u (Q (earlierJoinEval w Fin.elim0 (row 0 a))))
        ((basis _).coord u (Q V))) →
      (∀ u, HasSum (fun a => (basis _).coord u (Q (earlierJoinEval w (fun _ => -n) (row 1 a))))
        ((basis _).coord u (Q (rescaleEven d X)))) →
      (∀ u, HasSum (fun a => (basis _).coord u (Q (earlierJoinEval w (fun _ => n) (row 1 a))))
        ((basis _).coord u (Q (rescaleEven d Y)))) →
      ∀ r k u,
        let input : Fin (r+2) → Alg (irDim c w.L) := Fin.addCases (fun _ : Fin r => V)
          (fun p : Fin 2 => if p = 0 then rescaleEven d X else rescaleEven d Y)
        HasSum (fun a => (basis _).coord u (Q (earlierJoinEval w
          (fun z => q ((earlierJoinBirthSlots r).symm ⟨k,z⟩)) (row (wardEarlierJoinBirthSlotKind r k) a))))
          ((basis _).coord u (Q (input k))) := by
  intro D c Q V X Y n q hOrd hX hY r k u input
  let read (m : Fin 2) (z : Fin m.val → ℤ × ℤ) (a : I) :=
    (basis _).coord u (Q (earlierJoinEval w z (row m a)))
  have hReadOrd (m : Fin 2) (hm : m = 0) (z : Fin m.val → ℤ × ℤ) :
      HasSum (read m z) ((basis _).coord u (Q V)) := by
    subst m
    have hz : z = Fin.elim0 := funext fun x => x.elim0
    exact hz.symm ▸ hOrd u
  have hReadMark (m : Fin 2) (hm : m = 1) (i : Fin 2) (z : Fin m.val → ℤ × ℤ)
      (hz : ∀ a, z a = q i) : HasSum (read m z)
        ((basis _).coord u (Q (if i = 0 then rescaleEven d X else rescaleEven d Y))) := by
    subst m
    rw [show z = fun _ => q i from funext hz]
    fin_cases i
    · exact hX u
    · exact hY u
  induction k using Fin.addCases with
  | left k =>
    simpa only [read, input, Fin.addCases_left] using! hReadOrd _ (wardEarlierJoinBirthSlotKind_left r k)
      (fun z => q ((earlierJoinBirthSlots r).symm ⟨Fin.castAdd 2 k,z⟩))
  | right k =>
    have hSlot (z : Fin (earlierJoinBirthArity r (Fin.natAdd r k))) :
        (earlierJoinBirthSlots r).symm ⟨Fin.natAdd r k,z⟩ = k := Fin.ext (Nat.add_sub_cancel_left r k.val)
    simpa only [read, input, Fin.addCases_right] using! hReadMark _ (wardEarlierJoinBirthSlotKind_right r k) k
      (fun z => q ((earlierJoinBirthSlots r).symm ⟨Fin.natAdd r k,z⟩)) (fun z => congrArg q (hSlot z))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
