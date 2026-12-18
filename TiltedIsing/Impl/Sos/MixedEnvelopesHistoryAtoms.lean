-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesAtomEquiv

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance historyAtomsTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance historyAtomsAtomEq {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} : DecidableEq (SosEnlargedBaseAtom φ hφ) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Every history obeys the full reference-face window restriction. -/
theorem sosHistory_allowed_univ (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosRestrictedHistoryAllowed φ hφ Set.univ h :=
  (sosExpansionHistoryFootprint_subset_iff h Set.univ).mp (Set.subset_univ _)

/-- Full-window histories and their proved positive-grouping domain. -/
def sosHistory_univEquiv : twoStepHistory n Θ₁ Θ₂ φ hφ ≃
    {h : twoStepHistory n Θ₁ Θ₂ φ hφ // sosRestrictedHistoryAllowed φ hφ Set.univ h} where
  toFun h := ⟨h, sosHistory_allowed_univ h⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- The actual source history is equivalent to its independent set of canonical isolated
base atoms (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
def sosHistory_baseAtomEquiv : twoStepHistory n Θ₁ Θ₂ φ hφ ≃
    {F : Finset (SosEnlargedBaseAtom φ hφ) // EnlargedGas.Compatible sosBaseAtomFootprint F} :=
  sosHistory_univEquiv.trans ((sosPositiveGrouping_equiv Set.univ).trans sosGrouping_atomEquiv)

/-- An atom occurs in the actual decomposition exactly when it is the isolated state of one
source overlap component. -/
theorem sosHistory_baseAtomEquiv_mem (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (a : SosEnlargedBaseAtom φ hφ) :
    a ∈ (sosHistory_baseAtomEquiv h).1 ↔
      ∃ C : (historyOverlapGraph h).ConnectedComponent, sosEnlargedComponentAtom h C = a := by
  let p := sosGrouping_decompose Set.univ (sosHistory_univEquiv h)
  have hs := sosGrouping_atomSet_historySet p
  rw [sosGrouping_decompose_historySet] at hs
  constructor
  · intro ha
    have hm : a.1 ∈ Set.range (fun C : (historyOverlapGraph h).ConnectedComponent =>
        (sosGrouping_componentHistory h C).1) := hs ▸ ⟨a, ha, rfl⟩
    obtain ⟨C, hC⟩ := hm
    exact ⟨C, Subtype.ext hC⟩
  · rintro ⟨C, rfl⟩
    have hm : (sosEnlargedComponentAtom h C).1 ∈ Subtype.val '' (sosGrouping_atomSet p : Set (SosEnlargedBaseAtom φ hφ)) :=
      hs.symm ▸ ⟨C, rfl⟩
    obtain ⟨a, ha, he⟩ := hm
    exact (Subtype.ext he : a = sosEnlargedComponentAtom h C) ▸ ha

/-- Distinct source components cannot have the same isolated atom. -/
theorem sosEnlargedComponentAtom_injective (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    Function.Injective (sosEnlargedComponentAtom h) := by
  intro C D he
  apply sosGrouping_componentFootprint_injective h
  have hh := congrArg (fun a : SosEnlargedBaseAtom φ hφ => sosExpansionHistoryFootprint a.1) he
  simpa only [sosEnlargedComponentAtom, sosGrouping_singleComponent_footprint] using hh

/-- Source component labels are exactly the actual atom labels in the independent family. -/
def sosHistory_baseAtomIndexEquiv (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (historyOverlapGraph h).ConnectedComponent ≃ (sosHistory_baseAtomEquiv h).1 :=
  Equiv.ofBijective (fun C => ⟨sosEnlargedComponentAtom h C,
    (sosHistory_baseAtomEquiv_mem h _).mpr ⟨C, rfl⟩⟩)
    ⟨fun _ _ he => sosEnlargedComponentAtom_injective h (congrArg Subtype.val he), by
      intro a
      obtain ⟨C, hC⟩ := (sosHistory_baseAtomEquiv_mem h a.1).mp a.2
      exact ⟨C, Subtype.ext hC⟩⟩

/-- Exact original Boltzmann weight after relabelling by canonical source atoms. -/
theorem sosHistory_baseAtomEquiv_weight (β : ℝ) (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    ENNReal.ofReal (Real.exp (-β * h.excess)) =
      ∏ a ∈ (sosHistory_baseAtomEquiv h).1, ENNReal.ofReal (Real.exp (-β * a.1.excess)) := by
  rw [sosGrouping_historyWeight_eq_isolatedComponents]
  let e := sosHistory_baseAtomIndexEquiv h
  let w : SosEnlargedBaseAtom φ hφ → ENNReal := fun a => ENNReal.ofReal (Real.exp (-β * a.1.excess))
  calc
    _ = ∏ C : (historyOverlapGraph h).ConnectedComponent, w (e C).1 := by
      apply Finset.prod_congr rfl
      intro C _
      rfl
    _ = ∏ a : (sosHistory_baseAtomEquiv h).1, w a.1 :=
      e.prod_comp (fun a : (sosHistory_baseAtomEquiv h).1 => w a.1)
    _ = _ := Finset.prod_coe_sort (sosHistory_baseAtomEquiv h).1 w

/-- The selected-pattern overlap graph is preserved exactly, including all its components. -/
def sosHistory_baseAtomGraphIso {β : ℝ} (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosEnlargedOverlapGraph S h ≃g
      (EnlargedGas.overlapGraph (sosBaseAtomPattern S)).induce
        ((sosHistory_baseAtomEquiv h).1 : Set (SosEnlargedBaseAtom φ hφ)) where
  toEquiv := sosHistory_baseAtomIndexEquiv h
  map_rel_iff' := by
    intro C D
    change (sosEnlargedComponentAtom h C ≠ sosEnlargedComponentAtom h D ∧
      ¬ Disjoint (sosBaseAtomPattern S (sosEnlargedComponentAtom h C))
        (sosBaseAtomPattern S (sosEnlargedComponentAtom h D))) ↔
      (C ≠ D ∧ (sosEnlargedComponentPattern S h C ∩ sosEnlargedComponentPattern S h D).Nonempty)
    have hi : sosEnlargedComponentAtom h C = sosEnlargedComponentAtom h D ↔ C = D :=
      (sosEnlargedComponentAtom_injective h).eq_iff
    apply and_congr (not_congr hi)
    rw [sosEnlargedComponentAtom_pattern, sosEnlargedComponentAtom_pattern,
      Finset.not_disjoint_iff_nonempty_inter]

/-- The actual union pattern is unchanged under the atom equivalence. -/
theorem sosHistory_baseAtomEquiv_union {β : ℝ} (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (EnlargedGas.mixedFamilyPattern (sosBaseAtomPattern S) (sosHistory_baseAtomEquiv h).1 : Set _) =
      sosEnlargedHistoryUnion S h := by
  ext q
  simp only [EnlargedGas.mixedFamilyPattern, Finset.mem_coe, Finset.mem_biUnion,
    sosEnlargedHistoryUnion, Set.mem_iUnion]
  constructor
  · rintro ⟨a, ha, hq⟩
    obtain ⟨C, rfl⟩ := (sosHistory_baseAtomEquiv_mem h a).mp ha
    exact ⟨C, (sosEnlargedComponentAtom_pattern S h C) ▸ hq⟩
  · rintro ⟨C, hq⟩
    exact ⟨sosEnlargedComponentAtom h C, (sosHistory_baseAtomEquiv_mem h _).mpr ⟨C, rfl⟩,
      (sosEnlargedComponentAtom_pattern S h C).symm ▸ hq⟩

end
end TiltedIsing.Impl.Sos
end
