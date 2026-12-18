-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryBlockRemainder
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRowLength
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLowCostSize
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorMarkCover

/-! # Complete rows and the uncovered part of a marked group -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S" => U.sectorEquiv s
local notation "G" => auxiliaryLiftFirstNormalizedGasData U s
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S)
local notation "Face" => U.family.Plaquette (some s)

/-- The exact uncovered part of the raw configuration is paid by
the short incidences, the projected additions and the marks. -/
theorem auxiliaryLiftFirstGas_remainder_le_of_rowReadout
    (hS : AuxiliarySectorVerticalActive S) (t : ℝ) (g : (G t).Config) (L : ℕ)
    (J : AuxiliaryLiftFirstLongSlots U s t g L → StraightRow)
    (f : ∀ i, Fin (J i).length ↪ ↥Ref) (V : Finset Face)
    (hr : ∀ i, AuxiliaryLiftFirstRowReadsSlot U s t g L i (J i) (f i))
    (hV : (V : Set Face) = ⋃ i, Set.range (fun j => (f i j).val)) :
    (((G t).pattern g \ V).card : ℝ) ≤
      max (38 * (L : ℝ) + 3) (2 * (C₀ : ℝ)) * auxiliaryLiftFirstGasCost U s g := by
  let I := AuxiliaryLiftFirstLongSlots U s t g L
  let covered (B : (G t).Comp) :=
    {q | ∃ d j, L ≤ (auxiliaryLiftFirstRetainedSlot B.val d j).ncard ∧
      q ∈ auxiliaryLiftFirstRetainedSlot B.val d j}
  let rem (B : (G t).Comp) := (auxiliaryLiftFirstExpandedFaces B.val).filter (· ∉ covered B)
  let code := auxiliaryOldIncidenceContact U s
  let extra : (G t).Obj → Finset Face := fun o => match o with
    | .inl B => (rem B).image code
    | .inr _ => (G t).foot o
  have hcovered (B : (G t).Comp) (hB : Sum.inl B ∈ g.support)
      (q : CylOrientedFace (auxiliaryPeriodMap S)) (hq : q ∈ covered B) : code q ∈ V := by
    obtain ⟨d, j, hlong, hj⟩ := hq
    let i : I := ⟨⟨B, Finset.mem_preimage.mpr hB⟩, d, ⟨j, hlong⟩⟩
    have him : code q ∈ code '' auxiliaryLiftFirstRetainedSlot B.val d j :=
      Set.mem_image_of_mem _ hj
    have hv := (hr i).2.1
    change code '' auxiliaryLiftFirstRetainedSlot B.val d j =
      Set.range (fun k => (f i k).val) at hv
    have hn : code q ∈ ⋃ i, Set.range (fun k => (f i k).val) :=
      Set.mem_iUnion.mpr ⟨i, hv ▸ him⟩
    rwa [← Finset.mem_coe, hV]
  have hrem : (G t).pattern g \ V ⊆ g.support.biUnion extra := by
    intro q hq
    obtain ⟨hraw, hn⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨B | x, hB, hq⟩ := Finset.mem_biUnion.mp hraw
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_biUnion.mpr ⟨.inl B, hB, Finset.mem_image_of_mem code
        (Finset.mem_filter.mpr ⟨hr, fun h => hn (hcovered B hB r h)⟩)⟩
    · exact Finset.mem_biUnion.mpr ⟨.inr x, hB, hq⟩
  let C := max (38 * (L : ℝ) + 3) (2 * (C₀ : ℝ))
  have hC : 0 ≤ C := (by positivity : (0 : ℝ) ≤ 38 * (L : ℝ) + 3).trans (le_max_left _ _)
  have hbound (o : (G t).Obj) :
      ((extra o).card : ℝ) ≤ C * auxiliaryLiftFirstGasObjectCost U s o := by
    rcases o with B | ⟨m | x, d⟩
    · have h₁ : ((((auxiliaryLiftFirstExpandedFaces B.val : Set (CylOrientedFace (auxiliaryPeriodMap S))) \
          covered B).ncard : ℕ) : ℝ) ≤ (38 * (L : ℝ) + 3) * B.val.history.excess :=
        auxiliaryLiftFirst_expanded_shortRemainder B.val hS L
      have hset : (rem B : Set _) = (auxiliaryLiftFirstExpandedFaces B.val : Set _) \ covered B := by
        ext q
        exact Finset.mem_filter
      have h₂ := (Nat.cast_le.mpr (Finset.card_image_le (s := rem B) (f := code)) : (_ : ℝ) ≤ _)
      rw [← hset, Set.ncard_coe_finset] at h₁
      exact (h₂.trans h₁).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        ((by norm_num : (0 : ℝ) ≤ 1).trans (auxiliaryLiftFirstNormalizedBlock_one_le_excess hS B)))
    · have hb : ((auxiliaryNormalizedMarkFootprint U s (.inl m)).card : ℝ) ≤
          2 * (C₀ : ℝ) * U.family.mass (some s) m.1 := by
        exact_mod_cast auxiliaryNormalizedMarkFootprint_card_le U s (.inl m)
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
    · have hb : ((auxiliaryNormalizedMarkFootprint U s (.inr x)).card : ℝ) ≤
          2 * (C₀ : ℝ) * U.family.mass (some s) x := by
        exact_mod_cast auxiliaryNormalizedMarkFootprint_card_le U s (.inr x)
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  have hpos (o : (G t).Obj) : 0 ≤ auxiliaryLiftFirstGasObjectCost U s o := by
    rcases o with B | ⟨m | x, d⟩
    · exact (by norm_num : (0 : ℝ) ≤ 1).trans (auxiliaryLiftFirstNormalizedBlock_one_le_excess hS B)
    · exact Nat.cast_nonneg _
    · exact Nat.cast_nonneg _
  calc
    _ ≤ ∑ o ∈ g.support, ((extra o).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hrem).trans Finset.card_biUnion_le
    _ ≤ C * auxiliaryLiftFirstGasCost U s g := by
      unfold auxiliaryLiftFirstGasCost
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro o ho
      have hmult : (1 : ℝ) ≤ g o := by
        exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ho)
      exact (hbound o).trans (mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmult (hpos o)) hC)

-- Statement (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- On the actual valid marked configuration, retain all complete long rows
-- with their original owner multiplicities. Their length has the fixed
-- multiplicity bound. The exact uncovered part of the raw marked pattern
-- has at most the indicated multiple of total labelled cost.
theorem auxiliaryLiftFirstGas_retainedRowCover_remainderBound
    (hS : AuxiliarySectorVerticalActive S) (t : ℝ) (g : (G t).Config) (hg : (G t).Valid g)
    (L : ℕ) (hL : 2 ≤ L) :
    let I := AuxiliaryLiftFirstLongSlots U s t g L
    ∃ (hI : Fintype I) (J : I → StraightRow) (f : ∀ i, Fin (J i).length ↪ ↥Ref)
      (V : Finset Face),
      (∀ i, AuxiliaryLiftFirstRowReadsSlot U s t g L i (J i) (f i)) ∧
      (V : Set Face) = ⋃ i, Set.range (fun j => (f i j).val) ∧
      V ⊆ (G t).pattern g ∧
      @Finset.sum _ _ _ hI.elems (fun i => (J i).length) ≤ 75 * ((G t).pattern g).card ∧
      (((G t).pattern g \ V).card : ℝ) ≤
        max (38 * (L : ℝ) + 3) (2 * (C₀ : ℝ)) * auxiliaryLiftFirstGasCost U s g := by
  intro I
  obtain ⟨hI, J, f, hr, hsub, hlength⟩ :=
    auxiliaryLiftFirstGas_retainedRowCover_lengthBound U s t g hg L hL
  let _ : Fintype I := hI
  let A (i : I) := Finset.univ.image (fun j => (f i j).val)
  let V := Finset.univ.biUnion A
  have hV : (V : Set Face) = ⋃ i, Set.range (fun j => (f i j).val) := by
    ext q
    constructor
    · intro hq
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact Set.mem_iUnion.mpr ⟨i, j, rfl⟩
    · intro hq
      obtain ⟨i, j, rfl⟩ := Set.mem_iUnion.mp hq
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  refine ⟨hI, J, f, V, hr, hV, ?_, hlength, ?_⟩
  · intro q hq
    have hv : q ∈ (V : Set Face) := hq
    obtain ⟨i, j, rfl⟩ := Set.mem_iUnion.mp (hV ▸ hv)
    exact hsub i j
  exact auxiliaryLiftFirstGas_remainder_le_of_rowReadout U s hS t g L J f V hr hV

end
end TiltedIsing.Impl.RG
