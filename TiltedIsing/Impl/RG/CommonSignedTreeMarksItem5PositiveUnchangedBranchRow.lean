-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchFibre

/-! # The signed probe of a complete untouched branch column -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedBranchLabel

open Item5BranchPlacementLabel (parent parentPermutation parentProbe_eq)
open Item5PrimitivePrefix (fieldRowsIx translateFieldRowsFiber)
open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart} {r m : ℕ}

/-- The original row is the restored unmarked probe with its one
exterior averaging factorial. The original cutoff tests the entire
recursive child tuple at this probe. -/
theorem originalColumn_row_eq (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (v : Item5UntouchedBranchLabel d.family m 0)
    (i : (v.children X j d).Ix) (u : Pt) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b s t : ℝ) :
    let a := parent d v.geometry
    let p := v.geometry.probeSlot
    item5RelativeOccurrenceRow (X.unchangedWickAddresses j false) (X.unchangedWickTransport j m)
      F w κ b s t u (v.originalColumn X j d i) =
    (d.external.factorial : ENNReal)⁻¹ * X.untouchedBranchProbe j (p.translateSources u)
      (translateFieldRowsFiber X j u p (X.translateRemainder u j) ⟨v.fieldAddress d, i⟩)
      F w (a.weight κ b s t u) := by
  intro a p
  have hr := X.relativeUnchangedBranchRow_eq_probe j m a u F w κ b s t
    (parentPermutation d v.geometry) p (parentProbe_eq (D := D) d v.geometry) ⟨v.fieldAddress d, i⟩
  have hd : (a.atAnchor 0).degree = d.external := Nat.sub_add_cancel d.nonconstant
  have hf := congrArg (fun n : ℕ => (n.factorial : ENNReal)⁻¹) hd
  have join {g h x y : ENNReal} (hr : y = g * x) (hf : g = h) : y = h * x :=
    hr.trans (congrArg (· * x) hf)
  unfold originalColumn
  with_reducible exact join hr hf

/-- Enlarge the complete-label gate only after taking the mass of the
actual signed probe. The recursive cutoff and the same joined weight
are still used inside the column. -/
theorem originalColumn_row_le_child (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (v : Item5UntouchedBranchLabel d.family m 0)
    (i : (v.children X j d).Ix) (u : Pt) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b s t : ℝ) :
    let p := v.geometry.probeSlot
    let a := v.fieldAddress d
    let a' : Item5UnmarkedFieldAddress p.degree (p.translateSources u).word :=
      ⟨a.1, Item5CenteredUnmarkedAddress.translateWord u a.2⟩
    let moved := a.2.translateChildAddresses (D := D) u (fun k : Fin (j + 1) => X.history k.val)
      (X.source j) a.1.datum.mask (X.paired j).value (fun k => p.legs (Fin.cast a.1.external_eq k))
      (fun k => p.positions (Fin.cast a.1.external_eq k)) (X.translateRemainder u j) i
    let W := (parent d v.geometry).weight κ b s t u
    item5RelativeOccurrenceRow (X.unchangedWickAddresses j false) (X.unchangedWickTransport j m)
      F w κ b s t u (v.originalColumn X j d i) ≤
    (d.external.factorial : ENNReal)⁻¹ *
      trimOccurrenceMass (X.untouchedChildren j (p.translateSources u) a') F w W moved := by
  intro p a a' moved W
  have hr := v.originalColumn_row_eq X j d i u F w κ b s t
  have h := X.untouchedBranchProbe_translate_le_child j p u a i F w W
  have join {f x y z : ENNReal} (hr : z = f * x) (hh : x ≤ y) : z ≤ f * y :=
    hr.trans_le (mul_le_mul_right hh f)
  with_reducible exact join hr h

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedBranchLabel
