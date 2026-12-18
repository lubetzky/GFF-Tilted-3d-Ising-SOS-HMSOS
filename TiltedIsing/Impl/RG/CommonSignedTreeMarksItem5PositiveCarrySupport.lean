-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveCarryEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveAddressParity
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimCarrySupport
import Mathlib.Tactic

/-! # Predecessor support on the original positive cutoff -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem relativeOccurrenceRow_eq_zero_of_cutoffMass {m : ℕ}
    (A : Item5RemainderSlot → Item5AddressFamily)
    (pull : Item5RelativeOccurrenceTransport A)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (u : Pt) (r : Item5RelativeSourceSlot m) (i : (A (r.atAnchor 0)).Ix)
    (h : (A (r.atAnchor u)).cutoffMass F w = 0) :
    item5RelativeOccurrenceRow A (pull m) F w κ b s t u ⟨r, i⟩ = 0 := by
  unfold item5RelativeOccurrenceRow
  dsimp only
  split_ifs with hi
  · let B := A (r.atAnchor u)
    let e (v : B.Ix) := ‖B.coefficient v‖ₑ *
      w (B.ordinaryEndpoints v) (B.wickLinks v) (B.endpointLinks v)
    have he : e (pull m u r i) ≤ B.cutoffMass F w :=
      Finset.single_le_sum (f := e) (fun _ _ => zero_le) hi
    rw [h] at he
    change r.weight κ b s t u * e (pull m u r i) = 0
    rw [le_antisymm he zero_le, mul_zero]
  · rfl

private theorem Item5RelativeSourceSlot.atAnchor_eq_cons {m : ℕ}
    (r : Item5RelativeSourceSlot m) (u : Pt) :
    r.atAnchor u = ⟨item5TranslateSource u r.posWord.1 ::
      r.posWord.2.map (item5TranslateSource u), r.1 + 2, r.2.2,
      fun k => r.2.1.1 k + u⟩ := by
  rw [r.atAnchor_eq_translate_zero u, r.atAnchor_zero]
  rfl

/-- A positive predecessor is supported on even field degrees and,
in the singleton bilinear sector, words with positive jet order. The
support implication holds for each weighted occurrence. -/
theorem item5RelativeOccurrenceRow_eq_zero_of_not_carrySupport {m : ℕ}
    (A : Item5RemainderSlot → Item5AddressFamily)
    (pull : Item5RelativeOccurrenceTransport A)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (hodd : ∀ (e : CoefficientRgEdge) (es : List CoefficientRgEdge) (n : ℕ)
      (l : Fin n → JetLeg) (x : Fin n → Pt), ¬ Even n →
      (A ⟨e :: es, n, l, x⟩).cutoffMass F w = 0)
    (hzero : ∀ (e : CoefficientRgEdge) (l : Fin 2 → Fin 4) (x : Fin 2 → Pt),
      (A ⟨[e], 2, fun k => (l k, JetMultiIndex.zero), x⟩).cutoffMass F w = 0)
    (κ b s t : ℝ) (u : Pt) (r : Item5RelativeSourceSlot m) (i : (A (r.atAnchor 0)).Ix)
    (h : ¬ r.CarrySupport) :
    item5RelativeOccurrenceRow A (pull m) F w κ b s t u ⟨r, i⟩ = 0 := by
  apply relativeOccurrenceRow_eq_zero_of_cutoffMass
  rw [r.atAnchor_eq_cons u]
  by_cases he : Even (r.1 + 2)
  · have hn : ¬ (r.1 = 0 → m = 0 → 1 ≤ jetWordOrder r.2.2) :=
      fun hj => h ⟨he, hj⟩
    push Not at hn
    obtain ⟨hd, hm, hj⟩ := hn
    subst m
    rcases r with ⟨n, ⟨x, e⟩, l⟩
    change n = 0 at hd
    subst n
    have hl (k : Fin 2) : (l k).2 = JetMultiIndex.zero := by
      change jetWordOrder l < 1 at hj
      have hk : (l k).2.order ≤ jetWordOrder l :=
        Finset.single_le_sum (f := fun k => (l k).2.order) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have hz : (l k).2.order = 0 := by omega
      apply Subtype.ext
      funext a
      change (l k).2.val a = 0
      have ha : (l k).2.val a ≤ (l k).2.order :=
        Finset.single_le_sum (f := (l k).2.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      omega
    have heq : l = fun k => ((l k).1, JetMultiIndex.zero) :=
      funext fun k => Prod.ext rfl (hl k)
    let r := Item5RelativeSourceSlot.bilinear e l x
    have hw : r.posWord.2 = [] := by simp [r, Item5RelativeSourceSlot.posWord]
    change (A ⟨item5TranslateSource u r.posWord.1 :: r.posWord.2.map _,
      2, l, fun k => x k + u⟩).cutoffMass F w = 0
    rw [hw, List.map_nil]
    exact (congrArg (fun legs : Fin 2 → JetLeg =>
      (A ⟨[item5TranslateSource u r.posWord.1], 2, legs, fun k => x k + u⟩).cutoffMass F w)
      heq).trans (hzero _ _ _)
  · exact hodd _ _ _ _ _ he

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The marked inherited carry through the original window, in the
selected-column coordinates. The estimate holds for the same weight
function on the input and output, including any original tag filter. -/
theorem markedCarry_selected_env_of_predecessor (X Y : Item5PrimitivePrefix D)
    (hX : SourceLaw X.initial) (hY : SourceLaw Y.initial)
    (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b ℓ : ℝ) (hκ : 0 ≤ κ) (hb : 0 < b)
    (hℓ₀ : 0 < ℓ) (hℓ : ℓ ≤ 1 / 192)
    (hz : ‖(Y.history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)))
    {cap : ENNReal} :
    let t := infraredScale D.shell (j + 2)
    let s := infraredScale D.shell (j + 1)
    let A := X.addressRemainderChange Y (j + 1)
    let pull := D.item5PositiveAddressTransport.marked X Y (j + 1)
    Env (item5RelativeOccurrenceRow A (pull m) F w κ b s s) cap →
    Env (item5PositiveTrimRow (m := m) D (j + 1) F
      (item5NormalizedCarry A (Y.history (j + 1)).2) pull w κ b t)
      (ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * cap) := by
  intro t s A pull h
  rw [show t = s / 2 from infraredScale_succ D.shell (j + 1)]
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  exact item5PositiveTrimCarryRow_env_of_support D (j + 1) F A pull w κ b s ℓ
    (Y.history (j + 1)).2 hκ hb hs hℓ₀ hℓ hz
    (fun u r i hi => item5RelativeOccurrenceRow_eq_zero_of_not_carrySupport A pull F w
      (fun e es n l x he => X.addressRemainderChange_positive_cutoffMass_eq_zero_of_odd
        Y hX hY (j + 1) e es n l x he F w)
      (fun e l x => X.addressRemainderChange_bilinear_zeroJet_mass_eq_zero Y j F e l x w)
      κ b s s u r i hi) h

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
