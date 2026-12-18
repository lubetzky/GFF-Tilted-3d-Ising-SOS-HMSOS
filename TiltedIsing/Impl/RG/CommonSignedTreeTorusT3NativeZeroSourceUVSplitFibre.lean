-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVLengthSplit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVLifted
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitSum
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortOrder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitSum
import Mathlib.Tactic

/-! # Signed short and long rows on a source-free ultraviolet fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

noncomputable section

/-- Split the root-pinned fibre at the strict length cutoff. A short
history uses a selected-line or residual image change at the unique
short lift. The long torus history and all long planar lifts retain
their unmixed determinants and opposite signs. The identity is before
the sum over the original histories and the connected orders. -/
theorem vacuumPinnedHistory_lengthSplit_hasSum
    {Γ : Type*} [AddCommGroup Γ] {k q : ℕ}
    (tree : Finset (ForestPair (Fin (k+1)))) (htree : tree ∈ wickSpanningTrees)
    (b w : Fin q → Fin (k+1)) (history : ContractionHistory q tree.toList.length)
    (hc : ContractionHistoryCompatible tree.toList b w history)
    (sign : ℂ) (amp : Fin (k+1) → ℂ) (C : Matrix (Fin q) (Fin q) ℂ)
    (image : Fin q → Fin q → Γ → ℂ) (root : Fin (k+1)) (t : Γ)
    (hAbs : ∀ a d, Summable (fun γ => ‖image a d γ‖))
    (hImage : ∀ a d, HasSum (image a d) (C a d)) :
    let U := {u : Fin (k+1) → Γ // u root = t}
    let J := Fin (k+1) ⊕ Fin tree.toList.length ⊕
      ((Fin (q-tree.toList.length) × Fin (q-tree.toList.length)) × {γ : Γ // γ ≠ 0})
    let torus := outerBBFProduct tree b w history sign amp C
    let principal (u : U) := outerBBFProduct tree b w history sign amp
      (fun a d => image a d (u.val (b a) - u.val (w d)))
    ∀ (len : U → ℝ) (cutoff : ℝ) (u₀ : U),
      (∀ u, len u < cutoff ↔ u = u₀ ∧ len u₀ < cutoff) →
      let row : ({u : Unit // len u₀ < cutoff} × J) ⊕
          ({u : Unit // ¬ len u₀ < cutoff} ⊕ {u : U // ¬ len u < cutoff}) → ℂ :=
        Sum.elim (fun p => vacuumShortLiftChanges tree b w history sign amp C image u₀.val p.2)
          (Sum.elim (fun _ => torus) (fun u => -principal u.val))
      Summable (fun i => ‖row i‖) ∧ HasSum row (torus - ∑' u, principal u) := by
  intro U J torus principal len cutoff u₀ hshort row
  obtain ⟨_, hp, _⟩ := vacuumLiftedHistory_hasSum_of_pinnedRoot_and_images
    tree htree b w history hc sign amp C image root t hAbs hImage
  obtain ⟨hm, hs⟩ := vacuumShortLiftChanges_hasSum_of_images
    tree htree b w history sign amp C image hAbs hImage u₀.val
  exact splitFibre_hasSum (len u₀ < cutoff) {u | len u < cutoff}
    u₀ hshort torus principal
    (vacuumShortLiftChanges tree b w history sign amp C image u₀.val) hp
    (fun _ => hm) (fun _ => hs)

end

end TiltedIsing.Impl.RG.Packet3
