-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryAbsoluteBudget
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryNormalizedConfig
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryMarkEligibility

/-! # Finite multiplicities of revised normalized auxiliary gas objects -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector) (t : ℝ)

local notation "S₀" => U.sectorEquiv s
local notation "G" => auxiliaryLiftFirstNormalizedGasData U s t
local notation "Mark" => Sigma (GasData.Mk (auxiliaryLiftFirstNormalizedGasData U s t))

/-- Marks that use only blocks in the specified compatible collection. -/
abbrev AuxiliaryLiftFirstNormalizedMarkOn (F : Finset (AuxiliaryLiftFirstNormalizedBlock S₀)) :=
  {m : Mark // (G).req m.1 m.2 ⊆ F}

/-- Each compatible block collection and each multiplicity function of its
attached marks gives a valid normalized configuration. -/
def auxiliaryLiftFirstGasValidConfig (F : AuxiliaryLiftFirstCompatibleBlocks S₀)
    (c : AuxiliaryLiftFirstNormalizedMarkOn U s t F.val →₀ ℕ) :
    {c : (G).Config // (G).Valid c} := by
  let d : Mark →₀ ℕ := c.extendDomain
  refine ⟨(auxiliaryGasBlocksCounts F.val).sumElim d, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro B
    exact auxiliaryGasBlocksCounts_le_one F.val B
  · intro A B ha hb hne
    have hm (D : AuxiliaryLiftFirstNormalizedBlock S₀) (hd : auxiliaryGasBlocksCounts F.val D ≠ 0) : D ∈ F.val := by
      rw [← auxiliaryGasBlocksCounts_support F.val]
      exact Finsupp.mem_support_iff.mpr hd
    exact F.2 (hm A ha) (hm B hb) hne
  · intro m hm B hB
    have hF : (G).req m.1 m.2 ⊆ F.val :=
      Finsupp.support_extendDomain_subset c (Finsupp.mem_support_iff.mpr hm)
    change auxiliaryGasBlocksCounts F.val B ≠ 0
    apply Finsupp.mem_support_iff.mp
    rw [auxiliaryGasBlocksCounts_support]
    exact hF hB

/-- A valid normalized configuration has a uniquely specified compatible block set. -/
def auxiliaryLiftFirstGasValidConfig_blocks (c : {c : (G).Config // (G).Valid c}) :
    AuxiliaryLiftFirstCompatibleBlocks S₀ := by
  let a := Finsupp.comapDomain Sum.inl c.val Sum.inl_injective.injOn
  refine ⟨a.support, ?_⟩
  intro A ha B hb hAB
  have ha' : a A ≠ 0 := Finsupp.mem_support_iff.mp ha
  have hb' : a B ≠ 0 := Finsupp.mem_support_iff.mp hb
  exact c.2.2.1 A B ha' hb' hAB

/-- A valid normalized configuration only uses marks available over its block set. -/
def auxiliaryLiftFirstGasValidConfig_marks (c : {c : (G).Config // (G).Valid c}) :
    AuxiliaryLiftFirstNormalizedMarkOn U s t (auxiliaryLiftFirstGasValidConfig_blocks U s t c).val →₀ ℕ :=
  (Finsupp.comapDomain Sum.inr c.val Sum.inr_injective.injOn).subtypeDomain
    (fun m => (G).req m.1 m.2 ⊆ (auxiliaryLiftFirstGasValidConfig_blocks U s t c).val)

/-- Extracting and assembling the two parts of a valid gas configuration are inverse. -/
def auxiliaryLiftFirstGasValidConfigEquiv :
    (Σ F : AuxiliaryLiftFirstCompatibleBlocks S₀, AuxiliaryLiftFirstNormalizedMarkOn U s t F.val →₀ ℕ) ≃
      {c : (G).Config // (G).Valid c} where
  toFun p := auxiliaryLiftFirstGasValidConfig U s t p.1 p.2
  invFun c := ⟨auxiliaryLiftFirstGasValidConfig_blocks U s t c, auxiliaryLiftFirstGasValidConfig_marks U s t c⟩
  left_inv := by
    rintro ⟨F, a⟩
    have hF : auxiliaryLiftFirstGasValidConfig_blocks U s t (auxiliaryLiftFirstGasValidConfig U s t F a) = F := by
      apply Subtype.ext
      change (Finsupp.comapDomain Sum.inl ((auxiliaryGasBlocksCounts F.val).sumElim
          (a.extendDomain : Mark →₀ ℕ)) Sum.inl_injective.injOn).support = F.val
      rw [Finsupp.comapDomain_inl_sumElim, auxiliaryGasBlocksCounts_support]
    apply Sigma.ext hF
    have same_marks (D : AuxiliaryLiftFirstCompatibleBlocks S₀) (hd : D = F)
        (b : AuxiliaryLiftFirstNormalizedMarkOn U s t D.val →₀ ℕ)
        (hb : (b.extendDomain : Mark →₀ ℕ) = a.extendDomain) : HEq b a := by
      subst D
      apply heq_of_eq
      have h' := congrArg (Finsupp.subtypeDomain (fun m => (G).req m.1 m.2 ⊆ F.val)) hb
      simpa only [Finsupp.subtypeDomain_extendDomain] using h'
    refine same_marks _ hF _ ?_
    unfold auxiliaryLiftFirstGasValidConfig_marks
    change ((Finsupp.comapDomain Sum.inr ((auxiliaryGasBlocksCounts F.val).sumElim
        (a.extendDomain : Mark →₀ ℕ)) Sum.inr_injective.injOn).subtypeDomain
        (fun m => (G).req m.1 m.2 ⊆
          (auxiliaryLiftFirstGasValidConfig_blocks U s t (auxiliaryLiftFirstGasValidConfig U s t F a)).val)).extendDomain =
      a.extendDomain
    rw [Finsupp.comapDomain_inr_sumElim, hF, Finsupp.subtypeDomain_extendDomain]
  right_inv := by
    intro c
    apply Subtype.ext
    have hA : auxiliaryGasBlocksCounts (auxiliaryLiftFirstGasValidConfig_blocks U s t c).val =
        Finsupp.comapDomain Sum.inl c.val Sum.inl_injective.injOn := by
      ext B
      unfold auxiliaryGasBlocksCounts
      rw [Finsupp.onFinset_apply]
      split
      · rename_i h
        have hmem : B ∈ (Finsupp.comapDomain Sum.inl c.val Sum.inl_injective.injOn).support := h
        have hne := Finsupp.mem_support_iff.mp hmem
        have hle : Finsupp.comapDomain Sum.inl c.val Sum.inl_injective.injOn B ≤ 1 := c.2.1 B
        omega
      · rename_i h
        have hmem : B ∉ (Finsupp.comapDomain Sum.inl c.val Sum.inl_injective.injOn).support := h
        exact (Finsupp.notMem_support_iff.mp hmem).symm
    have hB : (auxiliaryLiftFirstGasValidConfig_marks U s t c).extendDomain =
        Finsupp.comapDomain Sum.inr c.val Sum.inr_injective.injOn := by
      apply Finsupp.extendDomain_subtypeDomain
      intro m hm B hB
      have hm' : Finsupp.comapDomain Sum.inr c.val Sum.inr_injective.injOn m ≠ 0 :=
        Finsupp.mem_support_iff.mp hm
      exact Finsupp.mem_support_iff.mpr (c.2.2.2 m hm' B hB)
    change (auxiliaryGasBlocksCounts (auxiliaryLiftFirstGasValidConfig_blocks U s t c).val).sumElim
        (auxiliaryLiftFirstGasValidConfig_marks U s t c).extendDomain = c.val
    rw [hA, hB]
    exact Finsupp.comapDomain_sumElim_comapDomain c.val

/-- Every required block of a raw interaction mark meets its mark footprint. -/
def AuxiliaryLiftFirstActualMarkEligible (X : AuxiliaryInterfaceHistory S₀)
    (hS : AuxiliarySectorVerticalActive S₀) : AuxiliaryLiftFirstHistoryMark U s X hS → Prop
  | .inl _ => True
  | .inr (J, x) => ∀ B ∈ J.val, ¬ Disjoint (auxiliaryLiftFirstNormalizedBlockFootprint U s B)
      (auxiliaryNormalizedMarkFootprint U s (.inr x))

/-- A raw mark failing an attachment test contributes zero. -/
theorem auxiliaryLiftFirstActualMarkWeight_eq_zero_of_ineligible
    (X : AuxiliaryInterfaceHistory S₀) (hS : AuxiliarySectorVerticalActive S₀)
    (m : AuxiliaryLiftFirstHistoryMark U s X hS)
    (hm : ¬ AuxiliaryLiftFirstActualMarkEligible U s X hS m) :
    m.elim (auxiliaryReferenceMarkWeight U s t) (auxiliaryLiftFirstInteractionWeight U s t) = 0 := by
  rcases m with r | ⟨J, x⟩
  · exact (hm trivial).elim
  · obtain ⟨B, hB, hd⟩ : ∃ B ∈ J.val, Disjoint (auxiliaryLiftFirstNormalizedBlockFootprint U s B)
        (auxiliaryNormalizedMarkFootprint U s (.inr x)) := by
      unfold AuxiliaryLiftFirstActualMarkEligible at hm
      push_neg at hm
      exact hm
    exact auxiliaryLiftFirstNormalizedInteractionWeight_eq_zero_of_disjoint U s hS t J.val x B hB hd

/-- The surviving raw marks are exactly the decorations available over
the actual normalized block set. -/
def auxiliaryLiftFirstEligibleMarkEquiv
    (X : AuxiliaryInterfaceHistory S₀) (hS : AuxiliarySectorVerticalActive S₀) :
    {m : AuxiliaryLiftFirstHistoryMark U s X hS // AuxiliaryLiftFirstActualMarkEligible U s X hS m} ≃
      AuxiliaryLiftFirstNormalizedMarkOn U s t (auxiliaryLiftFirstNormalizedBlocks hS X) where
  toFun m := by
    rcases m with ⟨r | ⟨J, x⟩, h⟩
    · exact ⟨⟨.inl r, PUnit.unit⟩, Finset.empty_subset _⟩
    · have hJ := Finset.mem_erase.mp J.property
      exact ⟨⟨.inr x, ⟨J.val, Finset.nonempty_iff_ne_empty.mpr hJ.1, h⟩⟩,
        Finset.mem_powerset.mp hJ.2⟩
  invFun m := by
    rcases m with ⟨⟨r | x, J⟩, h⟩
    · exact ⟨.inl r, trivial⟩
    · exact ⟨.inr (⟨J.val, Finset.mem_erase.mpr
        ⟨Finset.nonempty_iff_ne_empty.mp J.2.1, Finset.mem_powerset.mpr h⟩⟩, x), J.2.2⟩
  left_inv := by rintro ⟨r | ⟨J, x⟩, h⟩ <;> rfl
  right_inv := by
    rintro ⟨⟨r | x, J⟩, h⟩
    · cases J
      rfl
    · rfl

theorem auxiliaryLiftFirstEligibleMarkEquiv_weight
    (X : AuxiliaryInterfaceHistory S₀) (hS : AuxiliarySectorVerticalActive S₀)
    (m : {m : AuxiliaryLiftFirstHistoryMark U s X hS // AuxiliaryLiftFirstActualMarkEligible U s X hS m}) :
    let n := auxiliaryLiftFirstEligibleMarkEquiv U s t X hS m
    (G).mw n.val.1 n.val.2 =
      m.val.elim (auxiliaryReferenceMarkWeight U s t) (auxiliaryLiftFirstInteractionWeight U s t) := by
  rcases m with ⟨r | ⟨J, x⟩, h⟩ <;> rfl

end
end TiltedIsing.Impl.Interface
