-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetStatement
public import TiltedIsing.Impl.Sos.MixedEnvelopesGasComponents
import TiltedIsing.Impl.Interface.InterfacePositiveBudgetParent

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Regrouping the positive interface histories -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
local notation "Face" => QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)

/-- The actual expanded footprint of an isolated base component, on the physical quotient
(§3.3.6 [`sec:interface-perturbed-projected-history`]). Its finiteness follows by inclusion in the finite reference interface. -/
def interfacePerturbedExpandedPattern (G : Atom) : Finset Face :=
  (show (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      interfaceExpandedFootprint G.history G.component).Finite from
    ((interfaceQuotientFaces_finite_area n Θ₁ Θ₂ φ.2.choose φ.1 φ.2.choose_spec).1.subset
      (Set.image_mono (interfaceExpandedFootprint_subset_reference G.history G.component)))).toFinset

theorem interfacePerturbedExpandedPattern_contains_old (G : Atom) :
    interfaceBudgetComponentProjectedFootprint G ⊆
      (interfacePerturbedExpandedPattern G : Set Face) := by
  rw [interfacePerturbedExpandedPattern, Set.Finite.coe_toFinset]
  exact Set.image_mono (interfaceExpandedFootprint_old_subset G.history G.component)

/-- First regroup the actual isolated base components by overlap of their expanded footprints
(Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). Each resulting component retains the full collection of base states. -/
def interfacePerturbedExpandedComponents (S : Finset Atom) : Finset (Finset Atom) :=
  mixedComponents interfacePerturbedExpandedPattern S

/-- The second regrouping (§4 [`sec:model-grassmann`]), by overlap after a witness enlargement is fixed.
The result retains each expanded component and its base states. -/
def interfacePerturbedRegroupedComponents (S : Finset Atom)
    (enlarge : Finset Atom → Finset Face) : Finset (Finset (Finset Atom)) :=
  mixedComponents enlarge (interfacePerturbedExpandedComponents S)

/-- Flattening the two overlap regroupings recovers the original base collection. -/
theorem interfacePerturbedRegroupedComponents_flatten (S : Finset Atom)
    (enlarge : Finset Atom → Finset Face) :
    ((interfacePerturbedRegroupedComponents S enlarge).biUnion id).biUnion id = S := by
  unfold interfacePerturbedRegroupedComponents interfacePerturbedExpandedComponents
  rw [mixedComponents_union, mixedComponents_union]

/-- All old footprints of a final group are contained in its enlarged pattern. This is the
support inclusion needed before applying the positive budget at `W = P`. -/
theorem interfacePerturbedRegrouped_oldFootprint_subset_of_enlargement
    (enlarge : Finset Atom → Finset Face)
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (C : Finset (Finset Atom)) (G : Atom) (hG : G ∈ C.biUnion id) :
    interfaceBudgetComponentProjectedFootprint G ⊆ (mixedFamilyPattern enlarge C : Set Face) := by
  obtain ⟨B, hB, hGB⟩ := Finset.mem_biUnion.mp hG
  intro q hq
  have hqG := interfacePerturbedExpandedPattern_contains_old G hq
  have hqB : q ∈ mixedFamilyPattern interfacePerturbedExpandedPattern B :=
    Finset.mem_biUnion.mpr ⟨G, hGB, hqG⟩
  exact Finset.mem_biUnion.mpr ⟨B, hB, hcover B hqB⟩

/-- Within one final group, recomputing the first overlap partition from its base atoms recovers
the expanded components. This identifies the subgroup data without knowing its ambient history. -/
theorem interfacePerturbedRegroupedComponents_recover
    (S : Finset Atom) (enlarge : Finset Atom → Finset Face)
    (C : Finset (Finset Atom)) (hC : C ∈ interfacePerturbedRegroupedComponents S enlarge) :
    interfacePerturbedExpandedComponents (C.biUnion id) = C := by
  let Q := interfacePerturbedExpandedPattern (φ := φ) (hφ := hφ)
  have hpart := mixedComponents_isOverlapPartition Q S
  have hsub : C ⊆ mixedComponents Q S := by
    rw [interfacePerturbedRegroupedComponents] at hC
    obtain ⟨K, rfl⟩ := (mem_mixedComponents enlarge _ C).mp hC
    exact mixedComponent_subset enlarge _ K
  exact (overlapPartition_unique Q (C.biUnion id) C
    ⟨rfl, fun B hB => hpart.2.1 B (hsub hB),
      fun B hB B' hB' hne => hpart.2.2 (hsub hB) (hsub hB') hne⟩).symm

/-- Keeping any subfamily of complete geometric groups and rebuilding
both overlap partitions returns exactly that subfamily. This is the
deletion step on group states, before comparing their contact weights
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfacePerturbedRegroupedComponents_restrict
    (S : Finset Atom) (enlarge : Finset Atom → Finset Face)
    (keep : Finset (Finset (Finset Atom)))
    (hkeep : keep ⊆ interfacePerturbedRegroupedComponents S enlarge) :
    interfacePerturbedRegroupedComponents ((keep.biUnion id).biUnion id) enlarge = keep := by
  let Q := interfacePerturbedExpandedPattern (φ := φ) (hφ := hφ)
  let base := mixedComponents Q S
  have hsub : keep.biUnion id ⊆ base := by
    intro B hB
    obtain ⟨G, hG, hBG⟩ := Finset.mem_biUnion.mp hB
    have hG' : G ∈ mixedComponents enlarge base := hkeep hG
    obtain ⟨K, rfl⟩ := (mem_mixedComponents enlarge base G).mp hG'
    exact mixedComponent_subset enlarge base K hBG
  have hbase : mixedComponents Q ((keep.biUnion id).biUnion id) = keep.biUnion id := by
    have hpart := mixedComponents_isOverlapPartition Q S
    exact (overlapPartition_unique Q _ _
      ⟨rfl, fun B hB => hpart.2.1 B (hsub hB),
        fun B hB B' hB' hne => hpart.2.2 (hsub hB) (hsub hB') hne⟩).symm
  unfold interfacePerturbedRegroupedComponents interfacePerturbedExpandedComponents
  change mixedComponents enlarge (mixedComponents Q _) = keep
  rw [hbase]
  have hpart := mixedComponents_isOverlapPartition enlarge base
  exact (overlapPartition_unique enlarge _ _
    ⟨rfl, fun G hG => hpart.2.1 G (hkeep hG),
      fun G hG G' hG' hne => hpart.2.2 (hkeep hG) (hkeep hG') hne⟩).symm

/-- Whole-group deletion stays in the original compatible base window,
and its regrouped observation is exactly the retained group family. -/
theorem interfacePerturbedRegroupedCompatible_restrict
    (W : Finset Face) (S : InterfaceCompatibleComponentCollection (φ := φ) (hφ := hφ) W)
    (enlarge : Finset Atom → Finset Face)
    (keep : Finset (Finset (Finset Atom)))
    (hkeep : keep ⊆ interfacePerturbedRegroupedComponents S.1 enlarge) :
    ∃ S' : InterfaceCompatibleComponentCollection (φ := φ) (hφ := hφ) W,
      S'.1 = (keep.biUnion id).biUnion id ∧
      interfacePerturbedRegroupedComponents S'.1 enlarge = keep := by
  have hsub : (keep.biUnion id).biUnion id ⊆ S.1 := by
    rw [← interfacePerturbedRegroupedComponents_flatten S.1 enlarge]
    intro g hg
    obtain ⟨B, hB, hgB⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨G, hG, hBG⟩ := Finset.mem_biUnion.mp hB
    exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_biUnion.mpr ⟨G, hkeep hG, hBG⟩, hgB⟩
  refine ⟨⟨_, ?_⟩, rfl, interfacePerturbedRegroupedComponents_restrict S.1 enlarge keep hkeep⟩
  exact ⟨fun g hg => S.2.1 g (hsub hg),
    fun g hg j hj hne => S.2.2 g (hsub hg) j (hsub hj) hne⟩

/-- The geometric groups with a prescribed final pattern, given the witness enlargement of each
expanded component. A group's states retain the first-stage partition of its base components. -/
abbrev InterfacePerturbedGeometricGroupsAtPattern (enlarge : Finset Atom → Finset Face)
    (P : Finset Face) (select : Finset (Finset Atom) → Prop) :=
  {C : Finset (Finset Atom) //
    (∃ S : InterfaceCompatibleComponentCollection (φ := φ) (hφ := hφ)
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ),
      C ∈ interfacePerturbedRegroupedComponents S.1 enlarge) ∧
    mixedFamilyPattern enlarge C = P ∧ select C}

/-- For a fixed witness enlargement, forgetting the regrouping gives a weight-preserving
injection into the old-footprint window budget. -/
theorem interfacePerturbedActualRegroupedHistorySum_le_of_enlargement
    (enlarge : Finset Atom → Finset Face)
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (P : Finset Face) (select : Finset (Finset Atom) → Prop) (t : ℝ) :
    (∑' C : InterfacePerturbedGeometricGroupsAtPattern enlarge P select,
      interfaceCompatibleComponentCollectionWeight t (C.1.biUnion id)) ≤
      (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1 P := by
  let flatten (C : InterfacePerturbedGeometricGroupsAtPattern enlarge P select) :
      InterfaceCompatibleComponentCollection (φ := φ) (hφ := hφ) P := by
    refine ⟨C.1.biUnion id, ?_, ?_⟩
    · intro G hG q hq
      rw [← C.2.2.1]
      exact interfacePerturbedRegrouped_oldFootprint_subset_of_enlargement enlarge hcover
        C.1 G hG hq
    · obtain ⟨S, hC⟩ := C.2.1
      have hsub : C.1.biUnion id ⊆ S.1 := by
        intro G hG
        rw [← interfacePerturbedRegroupedComponents_flatten S.1 enlarge]
        obtain ⟨B, hB, hGB⟩ := Finset.mem_biUnion.mp hG
        exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_biUnion.mpr ⟨C.1, hC, hB⟩, hGB⟩
      exact fun G hG H hH hne => S.2.2 G (hsub hG) H (hsub hH) hne
  have hinj : Function.Injective flatten := by
    intro C C' h
    obtain ⟨S, hC⟩ := C.2.1
    obtain ⟨S', hC'⟩ := C'.2.1
    apply Subtype.ext
    rw [← interfacePerturbedRegroupedComponents_recover S.1 enlarge C.1 hC,
      ← interfacePerturbedRegroupedComponents_recover S'.1 enlarge C'.1 hC']
    exact congrArg interfacePerturbedExpandedComponents (congrArg Subtype.val h)
  exact ENNReal.tsum_comp_le_tsum_of_injective hinj
    (fun S => interfaceCompatibleComponentCollectionWeight t S.1)

/-- The regrouped positive sum satisfies the absolute rate of the budget theorem. The
selection predicate can fix the thin classification at the original inverse temperature while
the Boltzmann weights are summed at the shifted inverse temperature. -/
theorem interfacePerturbedThinRegrouping_le_of_enlargement
   
    (enlarge : Finset Atom → Finset Face)
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B) :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t ≥ t₀, ∀ (P : Finset Face)
      (select : Finset (Finset Atom) → Prop), (P : Set Face) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 →
      (∑' C : InterfacePerturbedGeometricGroupsAtPattern enlarge P select,
        interfaceCompatibleComponentCollectionWeight t (C.1.biUnion id)) ≤
        ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t * P.card)) := by
  obtain ⟨C, t₀, hC, hbudget⟩ := interfacePositiveBudget_prop
  exact ⟨C, t₀, hC, fun t ht P select hP =>
    (interfacePerturbedActualRegroupedHistorySum_le_of_enlargement enlarge hcover P select t).trans
      ((hbudget t ht n Θ₁ Θ₂ φ hφ).1 P hP)⟩

end

end TiltedIsing.Impl.Interface
