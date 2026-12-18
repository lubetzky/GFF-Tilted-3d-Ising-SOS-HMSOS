-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesActualChoices
public import TiltedIsing.Impl.RG.FirstTreesCumulantSupport
import Mathlib.Tactic

/-! # Every balanced original role choice has the physical tree bound

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Endpoint injectivity and support incidence are checked
on the original occurrences, then transported to the canonical retained
black/white carrier. Complete-word evenness is preserved by that transport.
-/

@[expose] public section
open Classical
open scoped BigOperators InnerProductSpace ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann

variable {N : ℕ} (role : Fin N → FirstTreeFieldRole)
variable (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)

/-- The retained black block in the original occurrence carrier. -/
noncomputable def firstTreeRoleBlackSlot (i : Fin (firstTreeRoleCount role .fastBlack)) : Fin N :=
  firstTreeBalancedRoleEnum role h
    (Fin.castAdd (firstTreeRoleCount role .external)
      (Fin.castAdd (firstTreeRoleCount role .fastBlack) i))

/-- The retained white block in the original occurrence carrier. -/
noncomputable def firstTreeRoleWhiteSlot (i : Fin (firstTreeRoleCount role .fastBlack)) : Fin N :=
  firstTreeBalancedRoleEnum role h
    (Fin.castAdd (firstTreeRoleCount role .external)
      (Fin.natAdd (firstTreeRoleCount role .fastBlack) i))

/-- The external block in the original occurrence carrier. -/
noncomputable def firstTreeRoleExternalSlot (i : Fin (firstTreeRoleCount role .external)) : Fin N :=
  firstTreeBalancedRoleEnum role h
    (Fin.natAdd (firstTreeRoleCount role .fastBlack+firstTreeRoleCount role .fastBlack) i)

theorem firstTreeRoleBlackSlot_role (i : Fin (firstTreeRoleCount role .fastBlack)) :
    role (firstTreeRoleBlackSlot role h i) = .fastBlack :=
  firstTreeBalancedRoleEnum_black role h i

theorem firstTreeRoleWhiteSlot_role (i : Fin (firstTreeRoleCount role .fastBlack)) :
    role (firstTreeRoleWhiteSlot role h i) = .fastWhite :=
  firstTreeBalancedRoleEnum_white role h i

theorem firstTreeRoleBlackSlot_injective : Function.Injective (firstTreeRoleBlackSlot role h) :=
by
  intro i j hij
  have he := congrArg Fin.val ((firstTreeBalancedRoleEnum role h).injective hij)
  exact Fin.ext he

theorem firstTreeRoleWhiteSlot_injective : Function.Injective (firstTreeRoleWhiteSlot role h) :=
by
  intro i j hij
  have he := congrArg Fin.val ((firstTreeBalancedRoleEnum role h).injective hij)
  apply Fin.ext
  simpa only [Fin.val_castAdd,Fin.val_natAdd,Nat.add_left_cancel_iff] using he

section Bound
variable {r m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
variable (a : GaussianOccurrenceFamily (Fin (r+1)) N)
variable (b w : Fin N → Fin m) (e : Fin N → GeneratorSpace d)
variable (u v : Fin N → CorrectGramSpace)

/-- Exact cost of the physical representative of one original balanced
choice, retaining its exterior coefficient and its input-node Gram factors. -/
noncomputable def firstTreeRoleExternalCost (U : Finset (Fin (2*d))) : ℝ :=
  firstTreeActualExternalCost
    (firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role h))
    (e ∘ firstTreeRoleExternalSlot role h)
    (u ∘ firstTreeRoleBlackSlot role h) (v ∘ firstTreeRoleWhiteSlot role h) U

/-- Physical support-tree bound for every actual original role choice.
All distinctness conditions concern occurrences within their input and
colour. Positions may coincide between different inputs. -/
theorem firstTreeRoleCoefficient_le_supportProducts {X : Type*}
    (heven : ∀ i, Even (a.words i).length)
    (hgram : ∀ i j, role i = .fastBlack → role j = .fastWhite →
      C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (U : Finset (Fin (2*d)))
    (position : Fin N → X) (support : Fin (r+1) → Finset X)
    (k : X → X → ℝ≥0∞) (hsymm : ∀ x y, k x y = k y x)
    (hb : Set.InjOn (fun i => (a.owner i,position i)) {i | role i = .fastBlack})
    (hw : Set.InjOn (fun i => (a.owner i,position i)) {i | role i = .fastWhite})
    (hpos : ∀ i, position i ∈ support (a.owner i))
    (hC : ∀ i j, role i = .fastBlack → role j = .fastWhite →
      ENNReal.ofReal ‖C (b i) (w j)‖ ≤ k (position i) (position j)) :
    ENNReal.ofReal ‖(monomialBasis d).coord U
      (gaussianCovarianceJointCumulant C (a.insertion (firstTreeRoleVectors role b w e)))‖ ≤
      ENNReal.ofReal (firstTreeRoleExternalCost role h a e u v U) *
      ∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
          (support (firstTreeLabelledParent S j)) (support j.succ) := by
  rw [firstTreeBalancedChoice_cumulant C a role h b w e]
  apply firstTreeExternalCoefficient_le_supportProducts C
    (firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role h))
    (b ∘ firstTreeRoleBlackSlot role h) (w ∘ firstTreeRoleWhiteSlot role h)
    (e ∘ firstTreeRoleExternalSlot role h)
    (u ∘ firstTreeRoleBlackSlot role h) (v ∘ firstTreeRoleWhiteSlot role h) U
    (position ∘ firstTreeRoleBlackSlot role h) (position ∘ firstTreeRoleWhiteSlot role h)
    support k hsymm
  · intro i j hij
    apply firstTreeRoleBlackSlot_injective role h
    exact hb (firstTreeRoleBlackSlot_role role h i) (firstTreeRoleBlackSlot_role role h j) hij
  · intro i j hij
    apply firstTreeRoleWhiteSlot_injective role h
    exact hw (firstTreeRoleWhiteSlot_role role h i) (firstTreeRoleWhiteSlot_role role h j) hij
  · intro i
    exact hpos _
  · intro i
    exact hpos _
  · intro i j
    exact hC _ _ (firstTreeRoleBlackSlot_role role h i) (firstTreeRoleWhiteSlot_role role h j)
  · exact firstTreeOccurrenceRelabel_even a _ heven
  · intro i j
    exact hgram _ _ (firstTreeRoleBlackSlot_role role h i) (firstTreeRoleWhiteSlot_role role h j)

end Bound

end TiltedIsing.Impl.RG
