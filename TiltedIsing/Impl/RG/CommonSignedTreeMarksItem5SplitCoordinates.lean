-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourcePinExchange

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourcePinExchange
import Mathlib.Tactic

/-! # Relative coordinates for the two-source split of an inherited branch -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Translation of a pinned source tuple keeps its directions, labels and
multiplicities, including coincident sources. -/
def item5TranslatePinnedSources (m : ℕ) (u v : Pt) :
    Item5PinnedSources m u ≃ Item5PinnedSources m v where
  toFun e := ⟨fun i => item5SourceAt (anchor (e.val i) + (v - u)) (e.val i).2, by
    rw [item5SourceAt_anchor, e.property, add_sub_cancel]⟩
  invFun e := ⟨fun i => item5SourceAt (anchor (e.val i) + (u - v)) (e.val i).2, by
    rw [item5SourceAt_anchor, e.property, add_sub_cancel]⟩
  left_inv e := by
    apply Subtype.ext
    funext i
    change item5SourceAt (anchor (item5SourceAt (anchor (e.val i) + (v - u)) (e.val i).2) +
      (u - v)) (e.val i).2 = e.val i
    rw [item5SourceAt_anchor, show anchor (e.val i) + (v - u) + (u - v) = anchor (e.val i) by abel,
      item5SourceAt_reconstruct]
  right_inv e := by
    apply Subtype.ext
    funext i
    change item5SourceAt (anchor (item5SourceAt (anchor (e.val i) + (u - v)) (e.val i).2) +
      (v - u)) (e.val i).2 = e.val i
    rw [item5SourceAt_anchor, show anchor (e.val i) + (u - v) + (v - u) = anchor (e.val i) by abel,
      item5SourceAt_reconstruct]

/-- Relative fields and ordered edges of a positive child. -/
abbrev Item5SourcePlacement (n m : ℕ) (u : Pt) :=
  (Fin n → Pt) × Item5PinnedSources m u

/-- Simultaneous translation of the fields and sources of a child. -/
def item5TranslateSourcePlacement (n m : ℕ) (u v : Pt) :
    Item5SourcePlacement n m u ≃ Item5SourcePlacement n m v :=
  Equiv.prodCongr (Equiv.piCongrRight fun _ => Equiv.addRight (v - u))
    (item5TranslatePinnedSources m u v)

/-- At fixed first-source anchor, reindex two positive children by their
own relative positions and the relative line displacement. This bijection
keeps the second child's source free. The two children may have different
degrees and ordered source multiplicities. -/
def item5SplitSourcePlacement {n₁ n₂ m₁ m₂ : ℕ}
    (i : Fin n₁) (k : Fin n₂) (u : Pt) :
    Item5SourcePlacement n₁ m₁ u × ((Fin n₂ → Pt) × (Fin (m₂ + 1) → CoefficientRgEdge)) ≃
      Pt × Item5SourcePlacement n₁ m₁ 0 × Item5SourcePlacement n₂ m₂ 0 where
  toFun p :=
    (p.2.1 k - p.1.1 i, item5TranslateSourcePlacement n₁ m₁ u 0 p.1,
      item5FieldToSourcePin k (p.2.1 k) (⟨p.2.1, rfl⟩, p.2.2))
  invFun p :=
    let a := (item5TranslateSourcePlacement n₁ m₁ u 0).symm p.2.1
    let z := (item5FieldToSourcePin k (a.1 i + p.1)).symm p.2.2
    (a, z.1.val, z.2)
  left_inv p := by
    rcases p with ⟨a, x, e⟩
    have ha : (item5TranslateSourcePlacement n₁ m₁ u 0).symm
        (item5TranslateSourcePlacement n₁ m₁ u 0 a) = a :=
      (item5TranslateSourcePlacement n₁ m₁ u 0).left_inv a
    dsimp only
    rw [ha, show a.1 i + (x k - a.1 i) = x k by abel, Equiv.symm_apply_apply]
  right_inv p := by
    rcases p with ⟨d, a, b⟩
    let x := (item5TranslateSourcePlacement n₁ m₁ u 0).symm a
    let z := (item5FieldToSourcePin k (x.1 i + d)).symm b
    have hz : z.1.val k = x.1 i + d := z.1.property
    change (z.1.val k - x.1 i, item5TranslateSourcePlacement n₁ m₁ u 0 x,
      item5FieldToSourcePin k (z.1.val k) (⟨z.1.val, rfl⟩, z.2)) = (d, a, b)
    apply Prod.ext
    · change z.1.val k - x.1 i = d
      rw [hz, add_sub_cancel_left]
    · apply Prod.ext
      · exact (item5TranslateSourcePlacement n₁ m₁ u 0).right_inv a
      · have hpin (y : Pt) (v : {X : Fin n₂ → Pt // X k = y})
            (f : Fin (m₂ + 1) → CoefficientRgEdge) :
              item5FieldToSourcePin k (v.val k) (⟨v.val, rfl⟩, f) =
                item5FieldToSourcePin k y (v, f) := by
          rcases v with ⟨v, hv⟩
          subst y
          rfl
        exact (hpin _ z.1 z.2).trans ((item5FieldToSourcePin k (x.1 i + d)).apply_symm_apply b)

/-- The second child is evaluated at the source anchor recovered from its
contracted field. This offset is the one used in the envelope exchange. -/
theorem item5SplitSourcePlacement_farAnchor {n₁ n₂ m₁ m₂ : ℕ}
    (i : Fin n₁) (k : Fin n₂) (u d : Pt)
    (a : Item5SourcePlacement n₁ m₁ 0) (b : Item5SourcePlacement n₂ m₂ 0) :
    let absolute := (item5SplitSourcePlacement i k u).symm (d, a, b)
    anchor (absolute.2.2 0) = u + a.1 i + d - b.1 k := by
  intro absolute
  change anchor (item5SourceAt (anchor (b.2.val 0) +
    ((((item5TranslateSourcePlacement n₁ m₁ u 0).symm a).1 i + d) - b.1 k))
    (b.2.val 0).2) = _
  rw [item5SourceAt_anchor, b.2.property, zero_add]
  change a.1 i - (0 - u) + d - b.1 k = _
  abel

end TiltedIsing.Impl.RG.Packet3
