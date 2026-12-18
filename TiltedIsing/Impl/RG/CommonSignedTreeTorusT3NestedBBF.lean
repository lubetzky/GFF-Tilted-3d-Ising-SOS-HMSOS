-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterWinding
import Mathlib.Tactic

/-! # First change on a two-shell contraction with one carried child -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

/-- A connected BBF history with labelled black and white occurrences.
The tree and the admissible deletion order are recorded separately. -/
structure PhysicalT3BBFHistory (t : ℕ) where
  pairs : ℕ
  tree : Finset (ForestPair (Fin t))
  spanning : tree ∈ wickSpanningTrees
  black : Fin pairs → Fin t
  white : Fin pairs → Fin t
  history : ContractionHistory pairs tree.toList.length
  compatible : history ∈ compatibleContractionHistories tree.toList black white

/-- The endpoint, selected-line and residual-column alternatives of the
first-change expansion. A residual column is evaluated with its cofactor. -/
abbrev PhysicalT3BBFHistory.Change {t : ℕ} (H : PhysicalT3BBFHistory t) :=
  Fin t ⊕ Fin H.tree.toList.length ⊕ Fin (H.pairs - H.tree.toList.length)

/-- The signed BBF coefficient at a fixed history. -/
@[expose] noncomputable def PhysicalT3BBFHistory.row {t : ℕ} (H : PhysicalT3BBFHistory t)
    (sign : ℂ) (endpoint : Fin t → ℂ) (C : Matrix (Fin H.pairs) (Fin H.pairs) ℂ) : ℂ :=
  outerBBFProduct H.tree H.black H.white H.history sign endpoint C

/-- Evaluate an endpoint, a selected-line or a grouped residual change
before summing over histories. -/
@[expose] noncomputable def PhysicalT3BBFHistory.changeRow {t : ℕ} (H : PhysicalT3BBFHistory t)
    (sign : ℂ) (endpoint principal : Fin t → ℂ)
    (C C₀ : Matrix (Fin H.pairs) (Fin H.pairs) ℂ) (i : H.Change) : ℂ :=
  outerBBFFirstChange H.tree H.black H.white H.history sign endpoint principal C C₀ i

/-- The specified first-shell child is carried into exactly one ordered
endpoint of a second-shell BBF history. -/
structure PhysicalT3CarriedBBFHistory (t₀ t₁ : ℕ) where
  first : PhysicalT3BBFHistory t₀
  second : PhysicalT3BBFHistory t₁
  carried : Fin t₁

/-- Birth zero changes the carried child with the second-shell factors
still full. Birth one changes the second shell with the carried child
already principal. -/
abbrev PhysicalT3CarriedBBFHistory.Change {t₀ t₁ : ℕ}
    (H : PhysicalT3CarriedBBFHistory t₀ t₁) := H.first.Change ⊕ H.second.Change

/-- The shell at which the distinguished change is born. -/
def PhysicalT3CarriedBBFHistory.birth {t₀ t₁ : ℕ}
    (H : PhysicalT3CarriedBBFHistory t₀ t₁) : H.Change → Fin 2
  | .inl _ => 0
  | .inr _ => 1

/-- Assemble the two contractions with their original signs. The
carried field conversion is a single coefficient of the carried child. -/
@[expose] noncomputable def PhysicalT3CarriedBBFHistory.row
    {t₀ t₁ : ℕ} (H : PhysicalT3CarriedBBFHistory t₀ t₁)
    (sign₀ sign₁ field : ℂ) (endpoint₀ : Fin t₀ → ℂ) (endpoint₁ : Fin t₁ → ℂ)
    (C₀ : Matrix (Fin H.first.pairs) (Fin H.first.pairs) ℂ)
    (C₁ : Matrix (Fin H.second.pairs) (Fin H.second.pairs) ℂ) : ℂ :=
  H.second.row sign₁
    (Function.update endpoint₁ H.carried (field * H.first.row sign₀ endpoint₀ C₀)) C₁

/-- Signed rows of the first-change expansion on a fixed common lift.
At birth zero the second-shell change list is absent. At birth one the
carried child uses all principal factors. -/
@[expose] noncomputable def PhysicalT3CarriedBBFHistory.changeRow
    {t₀ t₁ : ℕ} (H : PhysicalT3CarriedBBFHistory t₀ t₁)
    (sign₀ sign₁ field : ℂ) (full₀ principal₀ : Fin t₀ → ℂ)
    (full₁ principal₁ : Fin t₁ → ℂ)
    (C₀ P₀ : Matrix (Fin H.first.pairs) (Fin H.first.pairs) ℂ)
    (C₁ P₁ : Matrix (Fin H.second.pairs) (Fin H.second.pairs) ℂ) :
    H.Change → ℂ
  | .inl i =>
    H.second.row sign₁
      (Function.update full₁ H.carried (field * H.first.changeRow sign₀ full₀ principal₀ C₀ P₀ i)) C₁
  | .inr i =>
    let carried := field * H.first.row sign₀ principal₀ P₀
    H.second.changeRow sign₁ (Function.update full₁ H.carried carried)
      (Function.update principal₁ H.carried carried) C₁ P₁ i

private theorem updatedRow_eq_mul {t : ℕ} (H : PhysicalT3BBFHistory t)
    (sign : ℂ) (endpoint : Fin t → ℂ) (i : Fin t) (x : ℂ)
    (C : Matrix (Fin H.pairs) (Fin H.pairs) ℂ) :
    H.row sign (Function.update endpoint i x) C =
      H.row sign (Function.update endpoint i 1) C * x := by
  classical
  have hprod (a : ℂ) :
      (∏ v, Function.update endpoint i a v) = a * ∏ v ∈ Finset.univ.erase i, endpoint v := by
    rw [← Finset.mul_prod_erase Finset.univ (Function.update endpoint i a) (Finset.mem_univ i),
      Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro v hv
    exact Function.update_of_ne (Finset.ne_of_mem_erase hv) a endpoint
  simp only [PhysicalT3BBFHistory.row, outerBBFProduct, hprod, one_mul]
  ring

/-- On a fixed two-shell history the nested signed BBF coefficients
telescope over the independent birth indices. Each summand has one
distinguished change, including when both matrices change. -/
theorem PhysicalT3CarriedBBFHistory.sub_row_eq_sum_changeRows
    {t₀ t₁ : ℕ} (H : PhysicalT3CarriedBBFHistory t₀ t₁)
    (sign₀ sign₁ field : ℂ) (full₀ principal₀ : Fin t₀ → ℂ)
    (full₁ principal₁ : Fin t₁ → ℂ)
    (C₀ P₀ : Matrix (Fin H.first.pairs) (Fin H.first.pairs) ℂ)
    (C₁ P₁ : Matrix (Fin H.second.pairs) (Fin H.second.pairs) ℂ) :
    H.row sign₀ sign₁ field full₀ full₁ C₀ C₁ -
      H.row sign₀ sign₁ field principal₀ principal₁ P₀ P₁ =
    ∑ i : H.Change, H.changeRow sign₀ sign₁ field full₀ principal₀ full₁ principal₁ C₀ P₀ C₁ P₁ i := by
  let carry := field * H.first.row sign₀ principal₀ P₀
  let upper := H.second.row sign₁ (Function.update full₁ H.carried 1) C₁
  have hfirst :
      H.first.row sign₀ full₀ C₀ - H.first.row sign₀ principal₀ P₀ =
        ∑ i : H.first.Change, H.first.changeRow sign₀ full₀ principal₀ C₀ P₀ i :=
    outerBBFProduct_sub_eq_sum_firstChanges H.first.tree H.first.spanning H.first.black
      H.first.white H.first.history sign₀ full₀ principal₀ C₀ P₀
  have hsecond :
      H.second.row sign₁ (Function.update full₁ H.carried carry) C₁ -
        H.second.row sign₁ (Function.update principal₁ H.carried carry) P₁ =
      ∑ i : H.second.Change, H.second.changeRow sign₁ (Function.update full₁ H.carried carry)
        (Function.update principal₁ H.carried carry) C₁ P₁ i :=
    outerBBFProduct_sub_eq_sum_firstChanges H.second.tree H.second.spanning H.second.black
      H.second.white H.second.history sign₁ _ _ C₁ P₁
  have hsum₀ :
      (∑ i : H.first.Change, H.changeRow sign₀ sign₁ field full₀ principal₀ full₁ principal₁
        C₀ P₀ C₁ P₁ (.inl i)) =
      upper * (field * (H.first.row sign₀ full₀ C₀ - H.first.row sign₀ principal₀ P₀)) := by
    calc
      _ = ∑ i : H.first.Change, upper * (field * H.first.changeRow sign₀ full₀ principal₀ C₀ P₀ i) :=
        Finset.sum_congr rfl fun i _ => updatedRow_eq_mul H.second sign₁ full₁ H.carried _ C₁
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, ← hfirst]
  have hsum₁ :
      (∑ i : H.second.Change, H.changeRow sign₀ sign₁ field full₀ principal₀ full₁ principal₁
        C₀ P₀ C₁ P₁ (.inr i)) =
      H.second.row sign₁ (Function.update full₁ H.carried carry) C₁ -
        H.second.row sign₁ (Function.update principal₁ H.carried carry) P₁ := hsecond.symm
  rw [Fintype.sum_sum_type, hsum₀, hsum₁]
  unfold PhysicalT3CarriedBBFHistory.row
  rw [updatedRow_eq_mul H.second sign₁ full₁ H.carried (field * H.first.row sign₀ full₀ C₀) C₁,
    updatedRow_eq_mul H.second sign₁ full₁ H.carried carry C₁]
  change upper * (field * H.first.row sign₀ full₀ C₀) -
      H.second.row sign₁ (Function.update principal₁ H.carried carry) P₁ =
    upper * (field * (H.first.row sign₀ full₀ C₀ - H.first.row sign₀ principal₀ P₀)) +
      (upper * carry - H.second.row sign₁ (Function.update principal₁ H.carried carry) P₁)
  dsimp only [carry]
  ring

end TiltedIsing.Impl.RG.Packet3
