-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesQuotientGeometry
public import TiltedIsing.Impl.RG.RenormalizedTreeWickAnchors
import Mathlib.Tactic

/-! # Shortest-edge lifts of anchored torus trees -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical BigOperators

private theorem quotientTree_minimum {X : Type*} (Γ : AddSubgroup (ℤ × ℤ))
    (pos : X → (ℤ × ℤ) ⧸ Γ) (S : Finset X) (root : {v // v ∈ S}) :
    ∃ G : SimpleGraph {v // v ∈ S}, G.IsTree ∧
      torusFirstTreesQuotientTreeLength Γ pos S = torusFirstTreesQuotientTreeCost Γ pos S G := by
  classical
  let costs := {r : ℝ | ∃ G : SimpleGraph {v // v ∈ S}, G.IsTree ∧
    r = torusFirstTreesQuotientTreeCost Γ pos S G}
  have hf : costs.Finite := by
    refine (Set.toFinite {G : SimpleGraph {v // v ∈ S} | G.IsTree}).image
      (torusFirstTreesQuotientTreeCost Γ pos S) |>.subset ?_
    rintro r ⟨G,hG,rfl⟩
    exact ⟨G,hG,rfl⟩
  have hn : costs.Nonempty := ⟨_, SimpleGraph.starGraph root, SimpleGraph.isTree_starGraph root, rfl⟩
  obtain ⟨r,hmin⟩ := hf.exists_minimal hn
  obtain ⟨G,hG,rfl⟩ := hmin.prop
  refine ⟨G,hG,le_antisymm (torusFirstTrees_quotientTreeLength_le_cost Γ pos S G hG) ?_⟩
  apply le_csInf hn
  exact fun w hw => hmin.le hw

private theorem rootedTree_shortestLift {V : Type*} [Fintype V]
    (Γ : AddSubgroup (ℤ × ℤ)) (pos : V → (ℤ × ℤ) ⧸ Γ)
    (G : SimpleGraph V) (hG : G.IsTree) (root : V) (r : ℤ × ℤ)
    (hr : (r : (ℤ × ℤ) ⧸ Γ) = pos root) :
    ∃ f : V → ℤ × ℤ, f root = r ∧
      (∀ v, (f v : (ℤ × ℤ) ⧸ Γ) = pos v) ∧
      ∀ v w, G.Adj v w →
        momentumNorm (((f v-f w).1 : ℝ), ((f v-f w).2 : ℝ)) =
          infraredTorusDistance Γ (pos v-pos w) := by
  classical
  let parent := renormalizedAnchorParent G hG.connected root
  have h (v : {v : V // v ≠ root}) :=
    infraredTorusDistance_attained Γ (pos v.1 - pos (parent v))
  let edge (v : {v : V // v ≠ root}) := (h v).choose
  let lifted := renormalizedGraphAnchorPosition G hG.connected root edge
  let f (v : V) := r + lifted v
  have hproj (v : V) : (lifted v : (ℤ × ℤ) ⧸ Γ) = pos v - pos root := by
    induction hd : G.dist v root using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases hv : v = root
      · subst v
        simp [lifted]
      · have hdec : G.dist (parent ⟨v,hv⟩) root < n := by
          rw [← hd]
          exact renormalizedAnchorParent_decreases G hG.connected root ⟨v,hv⟩
        change ((renormalizedGraphAnchorPosition G hG.connected root edge v : ℤ × ℤ) :
          (ℤ × ℤ) ⧸ Γ) = _
        rw [renormalizedGraphAnchorPosition_child G hG.connected root edge ⟨v,hv⟩,
          QuotientAddGroup.mk_add]
        change (lifted (parent ⟨v,hv⟩) : (ℤ × ℤ) ⧸ Γ) + (edge ⟨v,hv⟩ : (ℤ × ℤ) ⧸ Γ) = _
        rw [ih _ hdec _ rfl, (h ⟨v,hv⟩).choose_spec.1]
        abel
  have hchild (v : {v : V // v ≠ root}) :
      momentumNorm (((f v.1 - f (parent v)).1 : ℝ), ((f v.1 - f (parent v)).2 : ℝ)) =
        infraredTorusDistance Γ (pos v.1 - pos (parent v)) := by
    have heq : f v.1 - f (parent v) = edge v := by
      unfold f lifted
      rw [renormalizedGraphAnchorPosition_child G hG.connected root edge v]
      abel
    rw [heq]
    exact (h v).choose_spec.2.symm
  refine ⟨f, by simp [f,lifted], ?_, ?_⟩
  · intro v
    unfold f
    rw [QuotientAddGroup.mk_add,hr,hproj]
    abel
  · intro v w hvw
    let e : G.edgeSet := ⟨s(v,w), (SimpleGraph.mem_edgeSet G).mpr hvw⟩
    obtain ⟨u,hu⟩ := (renormalizedAnchorParentEdge_bijective G hG root).surjective e
    have hu' : s(u.1,parent u) = s(v,w) := congrArg Subtype.val hu
    rcases Sym2.eq_iff.mp hu' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · simpa only [h₁,h₂] using hchild u
    · have heq : f v - f w = -(f w-f v) := by abel
      have hp : pos v - pos w = -(pos w-pos v) := by abel
      rw [heq, hp, torusFirstTrees_quotientDistance_neg]
      have hh := hchild u
      rw [h₁,h₂] at hh
      simpa only [Prod.fst_neg,Prod.snd_neg,Int.cast_neg,momentumNorm,neg_sq] using hh

/-- The minimizing support tree of a torus monomial lifts from the
distinguished site with exactly its torus edge lengths. Each lift
projects to the original vertex, and the root lift is prescribed
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). This is the geometric part of the single
endpoint lift. -/
theorem witnessEndpoint_minimizingTreeLift {X : Type*} (Γ : AddSubgroup (ℤ × ℤ))
    (pos : X → (ℤ × ℤ) ⧸ Γ) (S : Finset X) (root : {v // v ∈ S}) (r : ℤ × ℤ)
    (hr : (r : (ℤ × ℤ) ⧸ Γ) = pos root.1) :
    ∃ (G : SimpleGraph {v // v ∈ S}) (f : {v // v ∈ S} → ℤ × ℤ), G.IsTree ∧
      torusFirstTreesQuotientTreeLength Γ pos S = torusFirstTreesQuotientTreeCost Γ pos S G ∧
      f root = r ∧ (∀ v, (f v : (ℤ × ℤ) ⧸ Γ) = pos v.1) ∧
      ∀ v w, G.Adj v w →
        momentumNorm (((f v-f w).1 : ℝ), ((f v-f w).2 : ℝ)) =
          infraredTorusDistance Γ (pos v.1-pos w.1) := by
  obtain ⟨G,hG,hmin⟩ := quotientTree_minimum Γ pos S root
  obtain ⟨f,hroot,hproj,hedge⟩ := rootedTree_shortestLift Γ (fun v => pos v.1) G hG root r hr
  exact ⟨G,f,hG,hmin,hroot,hproj,hedge⟩

/-- A monomial on prescribed lattice lifts projects to the original torus
coefficient after compensating the character on each field. The unit
characters preserve the coefficient norm, including at singular twists.
This gives the phase calculation for the lift in the proof of Lemma 5.47 [`lem:one-insertion-rg`]. -/
theorem witnessEndpoint_atom_periodization {I : Type*} [Fintype I]
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : I → AddChar Γ ℂ)
    (hτ : ∀ i γ, ‖τ i γ‖ = 1) (base lift : I → ℤ × ℤ)
    (hproj : ∀ i, (lift i : (ℤ × ℤ) ⧸ Γ) = (base i : (ℤ × ℤ) ⧸ Γ)) (z : ℂ) :
    ∃ a : ℂ, ‖a‖ = ‖z‖ ∧
      (∑' γ : I → Γ, (∏ i, τ i (γ i)) *
        (if (fun i => base i + (γ i : ℤ × ℤ)) = lift then a else 0)) = z := by
  classical
  let shift (i : I) : Γ := ⟨lift i - base i, by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    rw [QuotientAddGroup.mk_sub,hproj i,sub_self]⟩
  let phase := ∏ i, τ i (shift i)
  have hphase : ‖phase‖ = 1 := by simp [phase,norm_prod,hτ]
  have hphase₀ : phase ≠ 0 := by
    intro h
    simp [h] at hphase
  have hshift : (fun i => base i + (shift i : ℤ × ℤ)) = lift := by
    funext i
    change base i + (lift i-base i) = _
    abel
  refine ⟨z/phase, by rw [norm_div,hphase,div_one], ?_⟩
  rw [tsum_eq_single shift]
  · rw [ite_eq_left hshift]
    exact mul_div_cancel₀ _ hphase₀
  · intro γ hγ
    apply mul_eq_zero_of_right
    apply ite_eq_right
    intro h
    apply hγ
    funext i
    apply Subtype.ext
    apply add_left_cancel (a := base i)
    exact (congrFun h i).trans (congrFun hshift i).symm

end TiltedIsing.Impl.Transfer
