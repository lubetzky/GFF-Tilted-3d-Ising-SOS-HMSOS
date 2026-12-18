-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# Partition of a parameter cube into ordering sectors

For the forest formula at source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`], parameters of a fixed unordered
forest range over its unit cube. This module proves the finite sector partition
and its integral identity. A fixed order of edge labels breaks parameter ties,
so that the measurable sectors are exactly disjoint, including their boundaries.
-/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {E : Type*} [Fintype E] [LinearOrder E]

/-- Decreasing parameter order, with increasing edge labels breaking ties. -/
@[expose] def forestSectorLE (h : E → ℝ) (e f : E) : Prop :=
  h f < h e ∨ h f = h e ∧ e ≤ f

omit [Fintype E] in
lemma forestSectorLE_trans (h : E → ℝ) (e f g : E)
    (hef : forestSectorLE h e f) (hfg : forestSectorLE h f g) :
    forestSectorLE h e g := by
  rcases hef with hef | ⟨hef, hef'⟩ <;> rcases hfg with hfg | ⟨hfg, hfg'⟩
  · exact Or.inl (hfg.trans hef)
  · exact Or.inl (hfg ▸ hef)
  · exact Or.inl (hef ▸ hfg)
  · exact Or.inr ⟨hfg.trans hef, hef'.trans hfg'⟩

omit [Fintype E] in
lemma forestSectorLE_total (h : E → ℝ) (e f : E) :
    forestSectorLE h e f ∨ forestSectorLE h f e := by
  rcases lt_trichotomy (h f) (h e) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total e f with hef | hfe
    · exact Or.inl (Or.inr ⟨heq, hef⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hfe⟩)
  · exact Or.inr (Or.inl hgt)

omit [Fintype E] in
lemma forestSectorLE_antisymm (h : E → ℝ) (e f : E)
    (hef : forestSectorLE h e f) (hfe : forestSectorLE h f e) : e = f := by
  rcases hef with hef | ⟨hef, hef'⟩ <;> rcases hfe with hfe | ⟨hfe, hfe'⟩
  · exact False.elim (lt_asymm hef hfe)
  · exact False.elim (ne_of_lt hef hfe.symm)
  · exact False.elim (ne_of_lt hfe hef.symm)
  · exact le_antisymm hef' hfe'

/-- All orderings of the finite parameter carrier, each exactly once. -/
@[expose] noncomputable def forestCubeOrders : Finset (List E) :=
  ((Finset.univ : Finset E).toList.permutations).toFinset

lemma mem_forestCubeOrders_iff (es : List E) :
    es ∈ forestCubeOrders ↔ es.Perm (Finset.univ : Finset E).toList := by
  simp [forestCubeOrders, List.mem_permutations]

/-- The sector of a cube corresponding to an ordered list of its coordinates. -/
@[expose] def forestCubeSector (t : ℝ) (es : List E) : Set (E → ℝ) :=
  Set.Icc (fun _ => 0) (fun _ => t) ∩ {h | es.Pairwise (forestSectorLE h)}

omit [Fintype E] in
lemma measurableSet_forestSectorLE (e f : E) :
    MeasurableSet {h : E → ℝ | forestSectorLE h e f} := by
  unfold forestSectorLE
  apply MeasurableSet.union
  · exact measurableSet_lt (measurable_pi_apply f) (measurable_pi_apply e)
  · exact (measurableSet_eq_fun (measurable_pi_apply f) (measurable_pi_apply e)).inter
      (measurable_const : Measurable (fun _ : E → ℝ => e ≤ f)).setOf

lemma measurableSet_forestSectorPairwise (es : List E) :
    MeasurableSet {h : E → ℝ | es.Pairwise (forestSectorLE h)} := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.pairwise_cons, Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun f => MeasurableSet.iInter fun _ =>
      measurableSet_forestSectorLE e f).inter ih

theorem measurableSet_forestCubeSector (t : ℝ) (es : List E) :
    MeasurableSet (forestCubeSector t es) :=
  measurableSet_Icc.inter (measurableSet_forestSectorPairwise es)

/-- Each parameter point in the cube belongs to an ordered sector. -/
theorem forestCubeSector_cover (t : ℝ) :
    (⋃ es ∈ (forestCubeOrders : Finset (List E)), forestCubeSector t es) =
      Set.Icc (fun _ => (0 : ℝ)) (fun _ => t) := by
  ext h
  constructor
  · intro hh
    obtain ⟨es, hes⟩ := Set.mem_iUnion.mp hh
    obtain ⟨_, hes⟩ := Set.mem_iUnion.mp hes
    exact hes.1
  · intro hh
    let : Std.Total (forestSectorLE h) := ⟨forestSectorLE_total h⟩
    let : IsTrans E (forestSectorLE h) := ⟨forestSectorLE_trans h⟩
    let es := ((Finset.univ : Finset E).toList).insertionSort (forestSectorLE h)
    apply Set.mem_iUnion.mpr
    refine ⟨es, Set.mem_iUnion.mpr ⟨?_, hh, ?_⟩⟩
    · exact (mem_forestCubeOrders_iff es).mpr (List.perm_insertionSort _ _)
    · exact List.pairwise_insertionSort _ _

/-- Distinct ordering sectors are disjoint, even at ties. -/
theorem forestCubeSector_pairwiseDisjoint (t : ℝ) :
    Set.PairwiseDisjoint ((forestCubeOrders : Finset (List E)) : Set (List E))
      (forestCubeSector t) := by
  intro es hes fs hfs hne
  apply Set.disjoint_left.mpr
  intro h he hf
  have hp := ((mem_forestCubeOrders_iff es).mp hes).trans
    ((mem_forestCubeOrders_iff fs).mp hfs).symm
  exact hne (hp.eq_of_pairwise (fun e f _ _ => forestSectorLE_antisymm h e f) he.2 hf.2)

/-- The cube integral is the sum of its ordered-sector integrals. This holds for
any Bochner-integrable integrand, and in particular for the forest derivatives. -/
theorem integral_cube_eq_sum_forestSectors {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] (t : ℝ) (f : (E → ℝ) → B)
    (hf : IntegrableOn f (Set.Icc (fun _ => 0) (fun _ => t))) :
    (∫ h in Set.Icc (fun _ => (0 : ℝ)) (fun _ => t), f h) =
      ∑ es ∈ (forestCubeOrders : Finset (List E)), ∫ h in forestCubeSector t es, f h := by
  rw [← forestCubeSector_cover t]
  apply integral_biUnion_finset
  · intro es _
    exact measurableSet_forestCubeSector t es
  · exact forestCubeSector_pairwiseDisjoint t
  · intro es _
    exact hf.mono_set Set.inter_subset_left

end TiltedIsing.Impl.RG
