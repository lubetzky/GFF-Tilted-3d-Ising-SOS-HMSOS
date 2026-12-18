-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourWalkEncoding
public import TiltedIsing.Impl.Ising.IsingContourPathBudget
import Mathlib.Tactic

/-! # Simple alternating contour paths

The weighted simple-path sum of the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. Both starting colors,
all orders, and the terminal removed-type restriction are retained. The
larger transfer sum permits repetitions; its bound is proved, not assumed.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lozenge
open MatchingCylinder
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The final contour type of a nonempty ordered path. -/
def contourContinuationLast {ι : Type} : (n : ℕ) → ι → ContourContinuation ι n → ι
  | 0, i, _ => i
  | n + 1, _, p => contourContinuationLast n p.1 p.2

/-- The indexed vertices of an ordered continuation tuple. -/
def contourContinuationTuple {ι : Type} : (n : ℕ) → ContourContinuation ι n → (Fin n → ι)
  | 0, _ => Fin.elim0
  | n + 1, p => Fin.cons p.1 (contourContinuationTuple n p.2)

/-- All vertices including the initial type, indexed in their source order. -/
def contourPathVertex {ι : Type} (n : ℕ) (i : ι) (p : ContourContinuation ι n) :
    Fin (n + 1) → ι := Fin.cons i (contourContinuationTuple n p)

/-- Simple alternating paths start at a filling meeting A and end at a
removed type. Alternation is fixed by the starting color and index parity;
no order/reversal identification is imposed (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).
Same-color types are compatible, as required in the two sampled gases. -/
def IsSimpleContourPath {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (s : Finset (Contour L height)) (A : Finset (CubeClass L)) (removed : Set s)
    (n : ℕ) (color : Fin 2) (i : s) (p : ContourContinuation s n) : Prop :=
  n < s.card ∧ (i :: contourContinuationList n p).Nodup ∧
    (i :: contourContinuationList n p).IsChain (fun γ δ : s => Incompatible γ.val δ.val) ∧
    (∃ v ∈ A, filling i.val v = true) ∧ contourContinuationLast n i p ∈ removed ∧
    ∀ j k : Fin (n + 1), j ≠ k →
      (color.val + j.val) % 2 = (color.val + k.val) % 2 →
      ¬ Incompatible (contourPathVertex n i p j).val (contourPathVertex n i p k).val

/-- The path product is exactly the product of the weighted activities on
its continuation vertices when the successive types are incompatible. -/
theorem contourContinuationWeight_eq_activityProduct {L : AddSubgroup Cube}
    {height : CubeClass L → ℝ} (β : ℝ) (s : Finset (Contour L height)) :
    ∀ n (i : s) (p : ContourContinuation s n),
      (i :: contourContinuationList n p).IsChain (fun γ δ : s => Incompatible γ.val δ.val) →
      contourContinuationWeight (contourTransfer β s) n i p =
        ((contourContinuationList n p).map fun γ : s => contourPathActivity β γ.val).prod := by
  intro n
  induction n with
  | zero => intro i p h; rfl
  | succ n ih =>
    intro i p h
    have hc : Incompatible i.val p.1.val ∧
        (p.1 :: contourContinuationList n p.2).IsChain (fun γ δ : s => Incompatible γ.val δ.val) :=
      List.isChain_cons_cons.mp h
    change (if Incompatible i.val p.1.val then contourPathActivity β p.1.val else 0) *
      contourContinuationWeight (contourTransfer β s) n p.1 p.2 = _
    rw [if_pos hc.1, ih p.1 p.2 hc.2]
    rfl

/-- Simple-path level weights, including the source's exponential mass
factor at every vertex, summed over the two starting colors. -/
def simpleContourPathLevel {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (β : ℝ) (s : Finset (Contour L height)) (A : Finset (CubeClass L))
    (removed : Set s) (n : ℕ) : ℝ :=
  filteredContourPathLevel (contourTransfer β s) (fun γ : s => contourPathActivity β γ.val)
    (IsSimpleContourPath s A removed) n

/-- The weighted simple alternating path estimate in the proof of Proposition 6.25 [`prop:ising-contour-kernel`],
conditional only on the filling geometry. -/
theorem isingSimplePathBudget_of_fillingGeometry (K : ℕ)
    (hgeometry : ∀ (n Θ₁ Θ₂ : ℕ+)
      (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)),
      HasFillingRootGeometry (L := contourSectorLattice n Θ₁ Θ₂ M)
        (height := contourSectorHeight n Θ₁ Θ₂ M) K) :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ κβ : ℝ, 0 ≤ κβ ∧ κβ < 1 / 2 ∧
        ∀ (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (s : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
          (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (removed : Set s),
          Summable (simpleContourPathLevel β s A removed) ∧
            (∑' j, simpleContourPathLevel β s A removed j) ≤
              C * (A.card : ℝ) * Real.exp (-c * β) / (1 - κβ) := by
  obtain ⟨b, C, c, hb, hC, hc, h⟩ := isingContourPathBudget_of_fillingGeometry K hgeometry
  refine ⟨b, C, c, hb, hC, hc, ?_⟩
  intro β hβ
  obtain ⟨κ, hκ, hκ', hh⟩ := h β hβ
  refine ⟨κ, hκ, hκ', ?_⟩
  intro n Θ₁ Θ₂ M s A removed
  obtain ⟨hs, hsum⟩ := hh n Θ₁ Θ₂ M s A
  have hw (γ : s) : 0 ≤ contourPathActivity β γ.val := by
    dsimp [contourPathActivity, activity]; positivity
  have hT (γ δ : s) : 0 ≤ contourTransfer β s γ δ := by
    dsimp [contourTransfer]; split_ifs <;> simp [hw δ]
  have hl (j : ℕ) := filteredContourPathLevel_le
    (contourTransfer β s) (fun γ : s => contourPathActivity β γ.val)
    (fun v (γ : s) => filling γ.val v = true) A (IsSimpleContourPath s A removed)
    hT hw (fun _ _ _ _ hp => hp.2.2.2.1) j
  have hs' : Summable (simpleContourPathLevel β s A removed) :=
    hs.of_nonneg_of_le (fun j => (hl j).1) (fun j => (hl j).2)
  exact ⟨hs', (hs'.tsum_le_tsum (fun j => (hl j).2) hs).trans hsum⟩

end
end TiltedIsing.Impl.Ising
end
