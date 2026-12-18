-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedWordSlots
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchorTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryEvenStarts
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryCrossed
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryCrossPackets
import Mathlib.Tactic

/-! # The fresh-start count with the actual folded lines and retained probes -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG MeasureTheory

private noncomputable def scaleMixedPacket {j : ℕ} (c : ℂ) (p : Packet j) : Packet j :=
  ⟨fun k => c * p.density k, contDiff_const.mul p.smooth, fun k hk =>
    p.supported (fun hz => hk (by simp [hz]))⟩

private theorem scaleMixedPacket_at {j : ℕ} (c : ℂ) (p : Packet j) (x : Position) :
    packetAt (scaleMixedPacket c p) x = c * packetAt p x := by
  unfold packetAt
  simp only [scaleMixedPacket]
  simp_rw [mul_left_comm (positionCharacter _ _) c, integral_const_mul]
  ring

private noncomputable def mixedChargeFastPacket (j : ℕ) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (a b : Fin 4) : Packet j :=
  scaleMixedPacket (if infraredLabelFlavor a = infraredLabelFlavor b then 2 else 0)
    (printedPreparedFastPacket j hj z hz (chartFirstMajorana (infraredLabelFlavor a)))

private theorem mixedChargeFastPacket_at (j : ℕ) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (a b : Fin 4) (ha : a.val % 2 = 0) (hb : b.val % 2 = 1) (x y : Position) :
    packetAt (mixedChargeFastPacket j hj z hz a b) (x - y) =
      chartChargeFourierLine j z a b x y := by
  rw [mixedChargeFastPacket, scaleMixedPacket_at]
  by_cases h : infraredLabelFlavor a = infraredLabelFlavor b
  · have hBlack := freshBinary_blackLabel_eq a ha
    have hWhite := freshBinary_whiteLabel_eq b hb
    rw [← h] at hWhite
    rw [ite_eq_left h]
    simpa only [hBlack, hWhite] using
      (chartChargeFourierLine_blackWhite_packet hj z hz (infraredLabelFlavor a) x y).symm
  · simp [h, chartChargeFourierLine]

private theorem positiveAllowedModes_antitone {j l : ℕ} (hj : 1 ≤ j) (hjl : j ≤ l) :
    allowedModes l ⊆ allowedModes j := by
  induction hjl with
  | refl => exact Set.Subset.rfl
  | @step l hjl ih =>
    apply Set.Subset.trans _ ih
    intro k hk
    have hpos : 1 ≤ l := hj.trans hjl
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    change GMT17NativeShell.cutoff (m + 1 + 1) k ≠ 0 at hk
    change GMT17NativeShell.cutoff (m + 1) k ≠ 0
    intro h0
    have hNext := GMT17NativeShell.cutoff_mul_next (m + 1) k
    rw [h0, zero_mul] at hNext
    exact hk hNext.symm

/-- A positive-shell packet can also be used on every preceding
positive shell. Its density and physical-space values are preserved. -/
private def mixedPacket_onEarlierShell {j l : ℕ} (hj : 1 ≤ j) (hjl : j ≤ l)
    (p : Packet l) : Packet j where
  density := p.density
  smooth := p.smooth
  supported := fun _ hk => positiveAllowedModes_antitone hj hjl (p.supported hk)

private noncomputable def mixedChargeSlowPacket_of_le {j l n : ℕ}
    (hj : 1 ≤ j) (hjl : j ≤ l) (q : Probe l n) (i : Fin n) (a : Fin 4) : Packet j :=
  scaleMixedPacket (if q.color i = a then 1 else 0) (mixedPacket_onEarlierShell hj hjl (q.packet i))

private noncomputable def mixedChargeSlowPacket {j n : ℕ} (hj : 1 ≤ j)
    (q : Probe (j + 1) n) (i : Fin n) (a : Fin 4) : Packet j :=
  scaleMixedPacket (if q.color i = a then 1 else 0) (freshBinary_incomingPacket hj (q.packet i))

private theorem mixedChargeSlowPacket_at (D : InfraredShellData) {j n : ℕ} (hj : 1 ≤ j)
    (q : Probe (j + 1) n) (i : Fin n) (a : Fin 4) (x : Position) :
    packetAt (mixedChargeSlowPacket hj q i a) (x - chartCellSite a 0) =
      preparedParentRestoredCellFieldTest D q 0 i (preparedParentPhysicalCharge a x) := by
  rw [mixedChargeSlowPacket, scaleMixedPacket_at, freshBinary_retained_at_physical D (by omega)]
  change (if q.color i = a then (1 : ℂ) else 0) *
    packetAt (q.packet i) (x - chartCellSite a 0) = _
  split <;> simp_all

private theorem mixedChargeSlowPacket_at_of_le (D : InfraredShellData) {j l n : ℕ} (hj : 1 ≤ j)
    (hjl : j ≤ l) (q : Probe l n) (i : Fin n) (a : Fin 4) (x : Position) :
    packetAt (mixedChargeSlowPacket_of_le hj hjl q i a) (x - chartCellSite a 0) =
      preparedParentRestoredCellFieldTest D q 0 i (preparedParentPhysicalCharge a x) := by
  rw [mixedChargeSlowPacket_of_le, scaleMixedPacket_at, freshBinary_retained_at_physical D (hj.trans hjl)]
  change (if q.color i = a then (1 : ℂ) else 0) *
    packetAt (q.packet i) (x - chartCellSite a 0) = _
  split <;> simp_all

/-- At fixed original ordered occurrences and relative offsets, the physical
mixed-branch anchor sum equals its even-start restriction times two per fresh
quartic. The matrix uses the folded charge line at both original sites,
including same-vertex entries. The retained probes keep their original order
and labels. The coefficient can include the Wick sign, the insertion
factorial and the prepared word weights. -/
theorem printedPreparedFreshStarts_tsum_of_foldedChargeRow_of_packet_le {r j m d l : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    {degree : Fin (r + 2) → ℕ} (fresh : Finset (Fin (r + 2)))
    (hdegree : ∀ i ∈ fresh, degree i = 1)
    (slot : ((Fin m ⊕ Fin m) ⊕ Fin (d + 1)) ↪ PlaneSlot degree)
    (charge : PlaneSlot degree → Fin 4) (offset : PlaneSlot degree → Position)
    (hblack : ∀ i, (charge (slot (.inl (.inl i)))).val % 2 = 0)
    (hwhite : ∀ i, (charge (slot (.inl (.inr i)))).val % 2 = 1)
    (hjl : j ≤ l) (q : Probe l (d + 1)) (c : (Fin (r + 2) → Position) → ℂ) {B : ℝ}
    (hB : ∀ x, ‖c x‖ ≤ B)
    (hc : ∀ i ∈ fresh, ∀ x t, c (Function.update x i t) = c x) :
    let b (i : Fin m) := slot (.inl (.inl i))
    let w (i : Fin m) := slot (.inl (.inr i))
    let v (i : Fin (d + 1)) := slot (.inr i)
    let M (x : Fin (r + 2) → Position) := Matrix.of fun a e =>
      chartChargeFourierLine j z (charge (b a)) (charge (w e))
        (offset (b a) + x (b a).1) (offset (w e) + x (w e).1)
    let C (x : Fin (r + 2) → Position) :=
      c x * gaussianReplicaConnectedMoment (Sigma.fst ∘ b) (Sigma.fst ∘ w) (M x) *
        ∏ i, preparedParentRestoredCellFieldTest D q 0 i
          (preparedParentPhysicalCharge (charge (v i)) (offset (v i) + x (v i).1))
    Summable (fun x => ‖C x‖) ∧
      (∑' x, C x) = (2 : ℂ) ^ fresh.card * ∑' x : Fin (r + 2) → Position,
        C (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i) := by
  intro b w v M C
  let fast (a e : Fin m) := mixedChargeFastPacket j hj z hz (charge (b a)) (charge (w e))
  let slow (i : Fin (d + 1)) := mixedChargeSlowPacket_of_le hj hjl q i (charge (v i))
  let f (a e : Fin m) := offset (b a) - offset (w e)
  let s (i : Fin (d + 1)) := offset (v i) - chartCellSite (charge (v i)) 0
  have hM (x : Fin (r + 2) → Position) : (Matrix.of fun a e =>
      packetAt (fast a e) (f a e + x (b a).1 - x (w e).1)) = M x := by
    ext a e
    simp only [Matrix.of_apply, M]
    rw [show f a e + x (b a).1 - x (w e).1 =
        (offset (b a) + x (b a).1) - (offset (w e) + x (w e).1) by
      dsimp only [f]
      abel]
    exact mixedChargeFastPacket_at j hj z hz _ _ (hblack a) (hwhite e) _ _
  have hslow (x : Fin (r + 2) → Position) (i : Fin (d + 1)) :
      packetAt (slow i) (s i + x (v i).1) =
        preparedParentRestoredCellFieldTest D q 0 i
          (preparedParentPhysicalCharge (charge (v i)) (offset (v i) + x (v i).1)) := by
    rw [show s i + x (v i).1 = offset (v i) + x (v i).1 - chartCellSite (charge (v i)) 0 by
      dsimp only [s]
      abel]
    exact mixedChargeSlowPacket_at_of_le D hj hjl q i _ _
  let G (x : Fin (r + 2) → Position) :=
    c x * gaussianReplicaConnectedMoment (Sigma.fst ∘ b) (Sigma.fst ∘ w)
      (Matrix.of fun a e => packetAt (fast a e) (f a e + x (b a).1 - x (w e).1)) *
      ∏ i, packetAt (slow i) (s i + x (v i).1)
  have hG : G = C := by
    funext x
    simp only [G, hM, hslow, C]
  have he := printedPreparedFreshStarts_tsum_of_wordSlots hj fresh hdegree slot f s fast slow c hB hc
  change Summable (fun x => ‖G x‖) ∧
    (∑' x, G x) = (2 : ℂ) ^ fresh.card * ∑' x : Fin (r + 2) → Position,
      G (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i) at he
  exact hG ▸ he

/-- At fixed original ordered occurrences and relative offsets, the physical
mixed-branch anchor sum equals its even-start restriction times two per fresh
quartic. The matrix uses the folded charge line at both original sites,
including same-vertex entries. The retained probes keep their original order
and labels. The coefficient can include the Wick sign, the insertion
factorial and the prepared word weights. -/
theorem printedPreparedFreshStarts_tsum_of_foldedChargeRow {r j m d : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    {degree : Fin (r + 2) → ℕ} (fresh : Finset (Fin (r + 2)))
    (hdegree : ∀ i ∈ fresh, degree i = 1)
    (slot : ((Fin m ⊕ Fin m) ⊕ Fin (d + 1)) ↪ PlaneSlot degree)
    (charge : PlaneSlot degree → Fin 4) (offset : PlaneSlot degree → Position)
    (hblack : ∀ i, (charge (slot (.inl (.inl i)))).val % 2 = 0)
    (hwhite : ∀ i, (charge (slot (.inl (.inr i)))).val % 2 = 1)
    (q : Probe (j + 1) (d + 1)) (c : (Fin (r + 2) → Position) → ℂ) {B : ℝ}
    (hB : ∀ x, ‖c x‖ ≤ B)
    (hc : ∀ i ∈ fresh, ∀ x t, c (Function.update x i t) = c x) :
    let b (i : Fin m) := slot (.inl (.inl i))
    let w (i : Fin m) := slot (.inl (.inr i))
    let v (i : Fin (d + 1)) := slot (.inr i)
    let M (x : Fin (r + 2) → Position) := Matrix.of fun a e =>
      chartChargeFourierLine j z (charge (b a)) (charge (w e))
        (offset (b a) + x (b a).1) (offset (w e) + x (w e).1)
    let C (x : Fin (r + 2) → Position) :=
      c x * gaussianReplicaConnectedMoment (Sigma.fst ∘ b) (Sigma.fst ∘ w) (M x) *
        ∏ i, preparedParentRestoredCellFieldTest D q 0 i
          (preparedParentPhysicalCharge (charge (v i)) (offset (v i) + x (v i).1))
    Summable (fun x => ‖C x‖) ∧
      (∑' x, C x) = (2 : ℂ) ^ fresh.card * ∑' x : Fin (r + 2) → Position,
        C (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i) :=
  printedPreparedFreshStarts_tsum_of_foldedChargeRow_of_packet_le D hj z hz fresh hdegree slot charge offset
    hblack hwhite (Nat.le_succ _) q c hB hc

end TiltedIsing.Impl.Reference.GMT17Printed
