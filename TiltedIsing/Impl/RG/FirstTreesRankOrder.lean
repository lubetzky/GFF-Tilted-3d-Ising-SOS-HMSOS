-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesLabelledParents
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic

/-! # Topological relabelling without a counting loss

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Sorting graph distance from the root puts every
parent before its children. This is a change of variables in the
support sum for each fixed tree; no sum over ordering permutations
and no additional factorial is introduced.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- Any finite rank function has an enumeration increasing in rank,
with ties broken by the original linear order. -/
theorem firstTreeRank_enumeration {V : Type*} [Fintype V] [LinearOrder V]
    (rank : V → ℕ) (n : ℕ) (hcard : Fintype.card V = n) :
    ∃ e : Fin n ≃ V,
      ∀ i j, rank (e i) < rank (e j) → i < j := by
  let key : V → Lex (ℕ × V) := fun v => toLex (rank v,v)
  have hinj : Function.Injective key := by
    intro v w h
    exact congrArg (fun z => (ofLex z).2) h
  have hkey : ∀ v w, rank v < rank w → key v < key w := by
    intro v w h
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  letI : LinearOrder V := LinearOrder.lift' key hinj
  let e := Fintype.orderIsoFinOfCardEq V hcard
  refine ⟨e.toEquiv,?_⟩
  intro i j hij
  exact e.lt_iff_lt.mp (hkey (e i) (e j) hij)

/-- For a positive rank away from a unique rank-zero root, the sorted
enumeration fixes the root. -/
theorem firstTreeRank_rooted_enumeration (r : ℕ)
    (rank : Fin (r+1) → ℕ) (hzero : rank 0 = 0)
    (hpos : ∀ v, v ≠ 0 → 0 < rank v) :
    ∃ e : Fin (r+1) ≃ Fin (r+1), e 0 = 0 ∧
      ∀ i j, rank (e i) < rank (e j) → i < j := by
  obtain ⟨e,he⟩ := firstTreeRank_enumeration rank (r+1) (Fintype.card_fin _)
  refine ⟨e,?_,he⟩
  by_contra h
  have hlt : rank (e (e.symm 0)) < rank (e 0) := by
    simpa [hzero] using hpos (e 0) h
  exact Fin.not_lt_zero _ (he (e.symm 0) 0 hlt)

/-- Every actual Wick tree can be relabelled with zero fixed and
strictly increasing labels along the direction away from its root.
The rank is the actual tree distance. -/
theorem firstTreeWick_rooted_enumeration {r : ℕ}
    (S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees}) :
    ∃ e : Fin (r+1) ≃ Fin (r+1), e 0 = 0 ∧
      ∀ i : Fin r, e.symm (firstTreeLabelledParent S i) < e.symm i.succ := by
  let G := firstTreeWickGraph S.val
  have hconn : G.Connected := (wickSpanningTrees_isTree S.property).connected
  obtain ⟨e,he0,he⟩ := firstTreeRank_rooted_enumeration r (G.dist 0)
    (by simp) (fun v hv => hconn.pos_dist_of_ne hv.symm)
  refine ⟨e,he0,?_⟩
  intro i
  apply he
  simp only [Equiv.apply_symm_apply]
  have h := (firstTreeLabelledParent_spec S i).2
  change G.dist 0 (firstTreeLabelledParent S i) + 1 = G.dist 0 i.succ at h
  omega

end TiltedIsing.Impl.RG
