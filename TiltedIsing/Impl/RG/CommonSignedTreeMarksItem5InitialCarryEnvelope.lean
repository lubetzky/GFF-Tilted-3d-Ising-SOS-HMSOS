-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MarkedFieldParts
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RatioBirthCarry

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Telescope
import Mathlib.Tactic

/-! # The identity carry of the separate endpoint switch -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

private def carryInherited {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (p : Item5RemainderSlot) (v : (X.markedFieldPart Y 0 false p).Ix) : Bool :=
  v.1.isLeft

private theorem initialCarry_partTransport_inherited (X Y : Item5PrimitivePrefix D)
    {m : ℕ} (u : Pt) (r : Item5RelativeSourceSlot m) (v : (X.markedFieldPart Y 0 false (r.atAnchor 0)).Ix) :
    carryInherited X Y (r.atAnchor u) (X.markedFieldPartTransport Y 0 false m u r v) =
      carryInherited X Y (r.atAnchor 0) v := by
  have hcast {p p' : Item5RemainderSlot} (h : p = p')
      (v : (X.markedFieldPart Y 0 false p).Ix) :
      carryInherited X Y p' (Equiv.cast (congrArg (fun q => (X.markedFieldPart Y 0 false q).Ix) h) v) =
        carryInherited X Y p v := by
    subst p'
    rfl
  unfold markedFieldPartTransport
  rw [Equiv.trans_apply, hcast (r.atAnchor_eq_translate_zero u).symm]
  rcases v with ⟨c, v⟩
  rfl

private theorem initial_carry_row_le (X Y : Item5PrimitivePrefix D)
    (hH : X.history 0 = Y.history 0) (hΓ : X.source 0 = Y.source 0)
    (hz : (Y.history 0).2 = 0)
    (p : Item5RemainderSlot) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W W' : ENNReal) (hW : W ≤ W') (v : (X.markedFieldPart Y 0 false p).Ix) :
    let C := X.markedFieldPart Y 0 false p
    let A := X.addressRemainderChange Y 0 p
    Item5RemainderSlot.trimOccurrenceMass C F w W v ≤
      if carryInherited X Y p v then Item5RemainderSlot.trimOccurrenceMass A F w W' () else 0 := by
  intro C A
  let H : Hist 0 := fun i => X.history i.val
  let K : Hist 0 := fun i => Y.history i.val
  have hHK : H = K := funext fun i => by simpa [H, K, Fin.eq_zero i] using hH
  have hk : KernelChart.z K = 0 := hz
  let C' : Item5CarryMark p → Item5AddressFamily
    | .inl _ => A.scale ((1 + KernelChart.z K)⁻¹ ^ (p.degree / 2))
    | .inr (.inl k) => (X.addressRemainder 0 p).scale
        (item5ProductMark (fun _ => (1 + KernelChart.z H)⁻¹)
          (fun _ => (1 + KernelChart.z K)⁻¹) k)
    | .inr (.inr _) => Item5AddressFamily.single
        ((Item5CenteredState.localState D).prepared K (Y.source 0) p.word p.degree p.legs p.positions -
          (Item5CenteredState.localState D).prepared H (X.source 0) p.word p.degree p.legs p.positions)
  rcases v with ⟨c, v⟩
  have hc : Item5RemainderSlot.trimOccurrenceMass C F w W ⟨c, v⟩ =
      Item5RemainderSlot.trimOccurrenceMass (C' c) F w W v :=
    Item5CenteredAddress.bindUniv_occurrenceMass C' F w W ⟨c, v⟩
  rw [hc]
  rcases c with _ | (k | _)
  · change Item5RemainderSlot.trimOccurrenceMass
      (A.scale ((1 + KernelChart.z K)⁻¹ ^ (p.degree / 2))) F w W v ≤
      Item5RemainderSlot.trimOccurrenceMass A F w W' ()
    rw [hk, add_zero, inv_one, one_pow]
    have he := Item5CenteredAddress.scale_occurrenceMass A (1 : ℂ) F w W v
    refine he.le.trans ?_
    rw [enorm_one, one_mul]
    cases v
    unfold Item5RemainderSlot.trimOccurrenceMass
    split
    · exact mul_le_mul_left hW _
    · exact le_rfl
  · let z := item5ProductMark (fun _ => (1 + KernelChart.z H)⁻¹)
        (fun _ => (1 + KernelChart.z K)⁻¹) k
    have he : z = 0 := by
      unfold z
      rw [hHK]
      simp only [item5ProductMark, sub_self, mul_zero]
    change Item5RemainderSlot.trimOccurrenceMass ((X.addressRemainder 0 p).scale z) F w W v ≤ 0
    have hl := Item5CenteredAddress.scale_occurrenceMass (X.addressRemainder 0 p) z F w W v
    refine hl.le.trans ?_
    simp only [he, enorm_zero, zero_mul, le_rfl]
  · let L := Item5CenteredState.localState D
    let z := L.prepared K (Y.source 0) p.word p.degree p.legs p.positions -
      L.prepared H (X.source 0) p.word p.degree p.legs p.positions
    have he : z = 0 := by unfold z; rw [hHK, hΓ, sub_self]
    change Item5RemainderSlot.trimOccurrenceMass (Item5AddressFamily.single z) F w W v ≤ 0
    cases v
    exact (congrArg (fun a => Item5RemainderSlot.trimOccurrenceMass (.single a) F w W ()) he).le.trans
      (by simp [Item5RemainderSlot.trimOccurrenceMass, Item5AddressFamily.single])

/-- On the separate initial endpoint comparison, the only nonzero carry
address is the marked predecessor. Its endpoint tree and tag restriction
are already in the predecessor row. -/
theorem initialCarry_env_of_predecessor (X Y : Item5PrimitivePrefix D)
    (hH : X.history 0 = Y.history 0) (hΓ : X.source 0 = Y.source 0)
    (hz : (Y.history 0).2 = 0)
    (m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b : ℝ) (hb : 0 ≤ b) {cap : ENNReal} :
    let s := infraredScale D.shell 0
    let A := X.addressRemainderChange Y 0
    let T := D.item5PositiveAddressTransport
    Env (item5RelativeOccurrenceRow A (T.marked X Y 0 m) F w κ b s s) cap →
    Env (item5RelativeOccurrenceRow (X.markedFieldPart Y 0 false)
      (X.markedFieldPartTransport Y 0 false m) F w κ b s (infraredScale D.shell 1)) cap := by
  intro s A T h
  let J := X.markedFieldPart Y 0 false
  let I := (Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix)
  let embed : I → (Σ r : Item5RelativeSourceSlot m, (J (r.atAnchor 0)).Ix) :=
    fun v => ⟨v.1, .inl (), v.2⟩
  refine h.fiber embed ?_
  rintro u ⟨r, v⟩
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hd : (0 : ℝ) ≤ -engineeringDimension (r.1 + 2) (m + 1) + (jetWordOrder r.2.2 : ℝ) := by
    unfold engineeringDimension
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) r.1, Nat.cast_nonneg (α := ℝ) m,
      Nat.cast_nonneg (α := ℝ) (jetWordOrder r.2.2)]
  have hW : r.weight κ b s (infraredScale D.shell 1) u ≤ r.weight κ b s s u := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, infraredScale_succ]
    simpa only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] using
      r.weight_halve_le_of_le_exponent u κ b s 0 hb hs hd
  let W := r.weight κ b s (infraredScale D.shell 1) u
  let Q := r.weight κ b s s u
  let p := r.atAnchor u
  let pull := X.markedFieldPartTransport Y 0 false m
  let v' := pull u r v
  change Item5RemainderSlot.trimOccurrenceMass (J p) F w W v' ≤ _
  have hrow := X.initial_carry_row_le Y hH hΓ hz p F w W Q hW v'
  rw [X.initialCarry_partTransport_inherited Y u r v] at hrow
  refine hrow.trans ?_
  rcases v with ⟨c, v⟩
  rcases c with _ | (_ | _)
  · cases v
    let i : I := ⟨r, ()⟩
    exact ENNReal.le_tsum (f := fun a : {i // embed i = ⟨r, .inl (), ()⟩} =>
      item5RelativeOccurrenceRow A (T.marked X Y 0 m) F w κ b s s u a.val) ⟨i, rfl⟩
  · exact zero_le
  · exact zero_le

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
