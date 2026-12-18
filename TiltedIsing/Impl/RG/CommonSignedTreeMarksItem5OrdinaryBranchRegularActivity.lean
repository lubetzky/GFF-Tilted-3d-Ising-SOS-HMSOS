-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRegularActivity

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import Mathlib.Tactic

/-! # Canonical label activity of the actual regular branch slice -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private def item5OrdinaryReanchor {n : ℕ} (p : Fin (n + 1)) :
    RGAnchoredPositionTuple n ≃ {y : Fin (n + 1) → Pt // y p = 0} where
  toFun x := ⟨fun i => x.val i - x.val p, sub_self _⟩
  invFun y := ⟨fun i => y.val i - y.val 0, sub_self _⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change x.val i - x.val p - (x.val 0 - x.val p) = x.val i
    rw [x.property]
    abel
  right_inv y := by
    apply Subtype.ext
    funext i
    change y.val i - y.val 0 - (y.val p - y.val 0) = y.val i
    rw [y.property]
    abel

private theorem item5OrdinaryReanchor_weightedTsum {n : ℕ} (p : Fin (n + 1))
    (κ s : ℝ) (l : Fin (n + 1) → JetLeg) (B : (Fin (n + 1) → Pt) → ENNReal)
    (hB : ∀ x (v : Pt), B (fun i => x i + v) = B x) :
    (∑' x : {y : Fin (n + 1) → Pt // y p = 0},
      ENNReal.ofReal (s ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) * B x.val) =
    ∑' x : RGAnchoredPositionTuple n,
      ENNReal.ofReal (s ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) * B x.val := by
  rw [← (item5OrdinaryReanchor p).tsum_eq]
  apply tsum_congr
  intro x
  simp only [item5OrdinaryReanchor, Equiv.coe_fn_mk, sub_eq_add_neg, wickSpatialLength_sites_translate, hB]

namespace Item5PrimitivePrefix

/-- For a regular child, its actual Wick pivot yields the canonical
complete-label activity of the corresponding predecessor, including
its optional tag. The field normalizer is the only extra factor. -/
theorem ordinaryPinnedBranchInput_regularSine_activity
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j : ℕ) (hD : D.loc = .sine) (hj : j ≠ 0)
    (F : Item5Cutoff) (κ τ b : ℝ) (hb : 0 < b) (keep : List (Option ℕ) → Prop)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1)) (hc : c i = .regular)
    (hdeg : 2 ≤ (a.words i).length) (p : Fin (a.words i).length) (α : Fin (q + q + n) → JetLeg) :
    let s := infraredScale D.shell j
    let P := if i < k then Y else X
    let K := if i = k then X.addressRemainderChange Y j else P.addressRemainder j
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let A (u : Item5OrdinaryRow) := (K u.slot).cutoffMass F w
    let H : Hist j := fun u => X.history u.val
    let N := ‖(1 + KernelChart.z H)⁻¹ ^ ((a.words i).length / 2)‖
    let l := α ∘ (a.words i).get
    let W (y : {y : Fin (a.words i).length → JetLeg × Pt // (y p).2 = 0}) :=
      (if Prod.fst ∘ y.val = l then ordinaryPinnedBranchInput X Y j F κ τ keep a mask c k i α y.val
        else 0).toReal
    Item5OrdinaryRow.mass A κ b s s < ⊤ →
      Summable W ∧ (∑' y, W y) = N * (if mask i l then
        Item5OrdinaryRow.regularActivitySlice A κ s _ l else 0) := by
  intro s P K w A H N l W hmass
  obtain ⟨hW, he⟩ := X.ordinaryPinnedBranchInput_regularSine_summable Y j hD hj
    F κ τ b hb keep a mask c k i hc hdeg p α hmass
  refine ⟨hW, he.trans ?_⟩
  have hrec (d : ℕ) (f : Fin d → JetLeg) (x : Fin d → Pt) (v : Pt) :
      (K ⟨[], d, f, fun i => x i + v⟩).cutoffMass F w =
        (K ⟨[], d, f, x⟩).cutoffMass F w := by
    by_cases hi : i = k
    · simpa only [K, hi, ite_true] using X.addressRemainderChange_ordinary_recenter Y j F τ keep f x v
    · simpa only [K, hi, ite_false] using P.addressRemainder_ordinary_recenter j F τ keep f x v
  have hslice (d : ℕ) (hd : 2 ≤ d) (f : Fin d → JetLeg) (p : Fin d) :
      (∑' x : {y : Fin d → Pt // y p = 0},
        ENNReal.ofReal (s ^ jetWordOrder f * Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) *
          (K ⟨[], d, f, x.val⟩).cutoffMass F w).toReal =
        Item5OrdinaryRow.regularActivitySlice A κ s d f := by
    obtain ⟨v, rfl⟩ : ∃ v, d = (v + 1) + 1 := ⟨d - 2, by omega⟩
    exact congrArg ENNReal.toReal (item5OrdinaryReanchor_weightedTsum p κ s f
      (fun x => (K ⟨[], _, f, x⟩).cutoffMass F w) (hrec _ f))
  change N * (if mask i l then
      ∑' x : {y : Fin (a.words i).length → Pt // y p = 0},
        ENNReal.ofReal (s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) *
          (K ⟨[], _, l, x.val⟩).cutoffMass F w else 0).toReal =
    N * (if mask i l then Item5OrdinaryRow.regularActivitySlice A κ s _ l else 0)
  by_cases h : mask i l
  · rw [if_pos h, if_pos h, hslice _ hdeg l p]
  · rw [if_neg h, if_neg h, ENNReal.toReal_zero]

end Item5PrimitivePrefix
end TiltedIsing.Impl.RG.Packet3
