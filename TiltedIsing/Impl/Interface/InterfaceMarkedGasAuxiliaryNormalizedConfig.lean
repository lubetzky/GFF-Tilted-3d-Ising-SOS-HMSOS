-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryNormalizedGas

/-! # Finite multiplicities of normalized auxiliary gas objects -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector) (t : ℝ)

local notation "S₀" => U.sectorEquiv s
local notation "G" => auxiliaryNormalizedGasData U s t
local notation "Mark" => Sigma (GasData.Mk (auxiliaryNormalizedGasData U s t))

/-- A finite set represented by unit multiplicities. -/
def auxiliaryGasBlocksCounts {A : Type} (F : Finset A) : A →₀ ℕ :=
  Finsupp.onFinset F (fun B => if B ∈ F then 1 else 0) (fun B h => by
    by_contra hb
    exact h (ite_eq_right hb))

theorem auxiliaryGasBlocksCounts_support {A : Type} (F : Finset A) :
    (auxiliaryGasBlocksCounts F).support = F := by
  ext B
  by_cases hB : B ∈ F <;>
    simp [auxiliaryGasBlocksCounts, Finsupp.mem_support_iff, Finsupp.onFinset_apply, hB]

/-- A set indicator has multiplicity at most one. -/
theorem auxiliaryGasBlocksCounts_le_one {A : Type} (F : Finset A) (a : A) :
    auxiliaryGasBlocksCounts F a ≤ 1 := by
  rw [auxiliaryGasBlocksCounts, Finsupp.onFinset_apply]
  split <;> omega

/-- Each compatible block collection and each multiplicity function of its
attached marks gives a valid normalized configuration. -/
def auxiliaryGasValidConfig (F : AuxiliaryCompatibleBlocks S₀)
    (c : AuxiliaryNormalizedMarkOn U s t F.val →₀ ℕ) :
    {c : (G).Config // (G).Valid c} := by
  let d : Mark →₀ ℕ := c.extendDomain
  refine ⟨(auxiliaryGasBlocksCounts F.val).sumElim d, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro B
    exact auxiliaryGasBlocksCounts_le_one F.val B
  · intro A B ha hb hne
    have hm (D : AuxiliaryNormalizedBlock S₀) (hd : auxiliaryGasBlocksCounts F.val D ≠ 0) : D ∈ F.val := by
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
def auxiliaryGasValidConfig_blocks (c : {c : (G).Config // (G).Valid c}) :
    AuxiliaryCompatibleBlocks S₀ := by
  let a := Finsupp.comapDomain Sum.inl c.val Sum.inl_injective.injOn
  refine ⟨a.support, ?_⟩
  intro A ha B hb hAB
  have ha' : a A ≠ 0 := Finsupp.mem_support_iff.mp ha
  have hb' : a B ≠ 0 := Finsupp.mem_support_iff.mp hb
  exact c.2.2.1 A B ha' hb' hAB

/-- A valid normalized configuration only uses marks available over its block set. -/
def auxiliaryGasValidConfig_marks (c : {c : (G).Config // (G).Valid c}) :
    AuxiliaryNormalizedMarkOn U s t (auxiliaryGasValidConfig_blocks U s t c).val →₀ ℕ :=
  (Finsupp.comapDomain Sum.inr c.val Sum.inr_injective.injOn).subtypeDomain
    (fun m => (G).req m.1 m.2 ⊆ (auxiliaryGasValidConfig_blocks U s t c).val)

/-- Extracting and assembling the two parts of a valid gas configuration are inverse. -/
def auxiliaryGasValidConfigEquiv :
    (Σ F : AuxiliaryCompatibleBlocks S₀, AuxiliaryNormalizedMarkOn U s t F.val →₀ ℕ) ≃
      {c : (G).Config // (G).Valid c} where
  toFun p := auxiliaryGasValidConfig U s t p.1 p.2
  invFun c := ⟨auxiliaryGasValidConfig_blocks U s t c, auxiliaryGasValidConfig_marks U s t c⟩
  left_inv := by
    rintro ⟨F, a⟩
    have hF : auxiliaryGasValidConfig_blocks U s t (auxiliaryGasValidConfig U s t F a) = F := by
      apply Subtype.ext
      change (Finsupp.comapDomain Sum.inl ((auxiliaryGasBlocksCounts F.val).sumElim
          (a.extendDomain : Mark →₀ ℕ)) Sum.inl_injective.injOn).support = F.val
      rw [Finsupp.comapDomain_inl_sumElim, auxiliaryGasBlocksCounts_support]
    apply Sigma.ext hF
    have same_marks (D : AuxiliaryCompatibleBlocks S₀) (hd : D = F)
        (b : AuxiliaryNormalizedMarkOn U s t D.val →₀ ℕ)
        (hb : (b.extendDomain : Mark →₀ ℕ) = a.extendDomain) : HEq b a := by
      subst D
      apply heq_of_eq
      have h' := congrArg (Finsupp.subtypeDomain (fun m => (G).req m.1 m.2 ⊆ F.val)) hb
      simpa only [Finsupp.subtypeDomain_extendDomain] using h'
    refine same_marks _ hF _ ?_
    unfold auxiliaryGasValidConfig_marks
    change ((Finsupp.comapDomain Sum.inr ((auxiliaryGasBlocksCounts F.val).sumElim
        (a.extendDomain : Mark →₀ ℕ)) Sum.inr_injective.injOn).subtypeDomain
        (fun m => (G).req m.1 m.2 ⊆
          (auxiliaryGasValidConfig_blocks U s t (auxiliaryGasValidConfig U s t F a)).val)).extendDomain =
      a.extendDomain
    rw [Finsupp.comapDomain_inr_sumElim, hF, Finsupp.subtypeDomain_extendDomain]
  right_inv := by
    intro c
    apply Subtype.ext
    have hA : auxiliaryGasBlocksCounts (auxiliaryGasValidConfig_blocks U s t c).val =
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
    have hB : (auxiliaryGasValidConfig_marks U s t c).extendDomain =
        Finsupp.comapDomain Sum.inr c.val Sum.inr_injective.injOn := by
      apply Finsupp.extendDomain_subtypeDomain
      intro m hm B hB
      have hm' : Finsupp.comapDomain Sum.inr c.val Sum.inr_injective.injOn m ≠ 0 :=
        Finsupp.mem_support_iff.mp hm
      exact Finsupp.mem_support_iff.mpr (c.2.2.2 m hm' B hB)
    change (auxiliaryGasBlocksCounts (auxiliaryGasValidConfig_blocks U s t c).val).sumElim
        (auxiliaryGasValidConfig_marks U s t c).extendDomain = c.val
    rw [hA, hB]
    exact Finsupp.comapDomain_sumElim_comapDomain c.val

end
end TiltedIsing.Impl.Interface
