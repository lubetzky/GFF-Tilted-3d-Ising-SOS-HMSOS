-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedAnchors
import TiltedIsing.Impl.RG.JetKernelOneStepWickLoopBound
import Mathlib.Tactic

/-! # Fresh-start counts on the original slots of a mixed word -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem planeSlot_cast_snd {r : ℕ} {degree : Fin r → ℕ} {i : Fin r}
    (p : PlaneSlot degree) (h : p.1 = i) : (⟨i, h ▸ p.2⟩ : PlaneSlot degree) = p := by
  cases p
  cases h
  rfl

/-- In a connected mixed branch, a fresh quartic has a crossing fast
line and each of its active packets uses a distinct original slot.
Same-vertex lines are constant in that vertex's anchor. -/
private theorem mixedWordSlot_incident_card {r j m d : ℕ} {degree : Fin (r + 2) → ℕ}
    (slot : ((Fin m ⊕ Fin m) ⊕ Fin (d + 1)) ↪ PlaneSlot degree)
    (σ : Equiv.Perm (Fin m)) (i : Fin (r + 2)) (hi : degree i = 1)
    (fastOffset : Fin m → Position) (slowOffset : Fin (d + 1) → Position)
    (fast : Fin m → Packet j) (slow : Fin (d + 1) → Packet j) :
    let black (k : Fin m) := (slot (.inl (.inl k))).1
    let white (k : Fin m) := (slot (.inl (.inr k))).1
    let retained (k : Fin (d + 1)) := (slot (.inr k)).1
    let p := printedPreparedWickAnchorPackets black white σ retained fastOffset slowOffset fast slow
    (diracWickContractionGraph black white σ).reachableSetoid = ⊤ →
    let s := Finset.univ.filter (fun l => (p l).incident i)
    0 < s.card ∧ s.card ≤ 4 := by
  classical
  intro black white retained p hc s
  have hn : 0 < s.card := by
    obtain ⟨l, hl⟩ := diracWickContractionGraph_exists_crossingAt black white σ hc i
    refine Finset.card_pos.mpr ⟨.inl l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change (if black (σ l) = i then some (white l) ≠ some i else some (white l) = some i)
    rcases hl with ⟨hb, hw⟩ | ⟨hw, hb⟩
    · simp [hb, hw]
    · simp [hb, hw]
  let pick : Fin m ⊕ Fin (d + 1) → (Fin m ⊕ Fin m) ⊕ Fin (d + 1)
    | .inl l => if black (σ l) = i then .inl (.inl (σ l)) else .inl (.inr l)
    | .inr l => .inr l
  let forget : (Fin m ⊕ Fin m) ⊕ Fin (d + 1) → Fin m ⊕ Fin (d + 1)
    | .inl (.inl l) => .inl (σ.symm l)
    | .inl (.inr l) => .inl l
    | .inr l => .inr l
  have hpf : Function.LeftInverse forget pick := by
    rintro (l | l)
    · dsimp only [pick]
      split <;> simp [forget]
    · rfl
  have hslot (l : s) : (slot (pick l.val)).1 = i := by
    obtain ⟨l, hl⟩ := l
    have h := (Finset.mem_filter.mp hl).2
    rcases l with l | l
    · change (if black (σ l) = i then some (white l) ≠ some i else some (white l) = some i) at h
      by_cases hb : black (σ l) = i
      · simpa only [pick, ite_eq_left hb] using hb
      · have hw : white l = i := by simpa [hb] using h
        simpa only [pick, ite_eq_right hb] using hw
    · change (if retained l = i then none ≠ some i else none = some i) at h
      have he : retained l = i := by
        by_contra hne
        simp [hne] at h
      exact he
  let toWord (l : s) : Fin (2 * (degree i + 1)) := hslot l ▸ (slot (pick l.val)).2
  have hcanon (l : s) : (⟨i, toWord l⟩ : PlaneSlot degree) = slot (pick l.val) :=
    planeSlot_cast_snd _ _
  have hinj : Function.Injective toWord := by
    intro l v h
    apply Subtype.ext
    apply hpf.injective
    apply slot.injective
    exact (hcanon l).symm.trans ((congrArg (Sigma.mk i) h).trans (hcanon v))
  have hcard := Fintype.card_le_of_injective toWord hinj
  rw [Fintype.card_coe, Fintype.card_fin, hi] at hcard
  exact ⟨hn, hcard⟩

/-- The mixed replica moment pays two starts for each fresh quartic.
The fast black, fast white, and retained occurrences are embedded
disjointly in the original word, so the count follows from its degree. -/
theorem printedPreparedFreshStarts_tsum_of_wordSlots {r j m d : ℕ}
    (hj : 1 ≤ j) {degree : Fin (r + 2) → ℕ} (fresh : Finset (Fin (r + 2)))
    (hdegree : ∀ i ∈ fresh, degree i = 1)
    (slot : ((Fin m ⊕ Fin m) ⊕ Fin (d + 1)) ↪ PlaneSlot degree)
    (fastOffset : Fin m → Fin m → Position) (slowOffset : Fin (d + 1) → Position)
    (fast : Fin m → Fin m → Packet j) (slow : Fin (d + 1) → Packet j)
    (A : (Fin (r + 2) → Position) → ℂ) {B : ℝ} (hB : ∀ x, ‖A x‖ ≤ B)
    (hA : ∀ i ∈ fresh, ∀ x t, A (Function.update x i t) = A x) :
    let black (k : Fin m) := (slot (.inl (.inl k))).1
    let white (k : Fin m) := (slot (.inl (.inr k))).1
    let retained (k : Fin (d + 1)) := (slot (.inr k)).1
    let M (x : Fin (r + 2) → Position) := Matrix.of fun a b =>
      packetAt (fast a b) (fastOffset a b + x (black a) - x (white b))
    let C (x : Fin (r + 2) → Position) := A x * gaussianReplicaConnectedMoment black white (M x) *
      ∏ l, packetAt (slow l) (slowOffset l + x (retained l))
    Summable (fun x => ‖C x‖) ∧
      (∑' x, C x) = (2 : ℂ) ^ fresh.card * ∑' x : Fin (r + 2) → Position,
        C (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i) := by
  intro black white retained M C
  apply printedPreparedFreshStarts_tsum_of_replicaMoment hj fresh black white retained
    fastOffset slowOffset fast slow A hB hA
  intro σ hc i hi
  exact mixedWordSlot_incident_card slot σ i (hdegree i hi) (fun l => fastOffset (σ l) l)
    slowOffset (fun l => fast (σ l) l) slow hc

end TiltedIsing.Impl.Reference.GMT17Printed
