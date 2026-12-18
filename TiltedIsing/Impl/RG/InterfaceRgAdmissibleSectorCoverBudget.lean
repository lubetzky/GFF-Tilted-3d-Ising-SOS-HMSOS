-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorMarkCover
public import TiltedIsing.Impl.Interface.InterfaceHistoryBudget
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBlockCover

/-! # Singleton additions in an actual auxiliary marked gas term -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "G" => auxiliaryNormalizedGasData U s 0
local notation "Face" => U.family.Plaquette (some s)
local notation "S₀" => U.sectorEquiv s

private theorem auxiliaryGas_remainder_le_of_block
    (g : (G).Config) (old : (G).Comp → Finset Face) (c : ℝ) (hc : 0 ≤ c)
    (hsub : ∀ B, old B ⊆ (G).foot (Sum.inl B))
    (hE : ∀ B : (G).Comp, 0 ≤ B.val.history.excess)
    (hrem : ∀ B, ((((G).foot (Sum.inl B)) \ old B).card : ℝ) ≤ c * B.val.history.excess) :
  let K := g.support.filter fun o => match o with
    | .inl _ => True
    | .inr _ => False
  let J := g.support.filter fun o => match o with
    | .inl _ => False
    | .inr _ => True
  let oldAt : (G).Obj → Finset Face := Sum.elim old (fun _ => ∅)
  let V := g.support.biUnion oldAt
  let E := ∑ o ∈ K, (g o : ℝ) * auxiliaryGasObjectCost U s o
  let M := ∑ o ∈ J, (g o : ℝ) * auxiliaryGasObjectCost U s o
  V ⊆ (G).pattern g ∧ ((((G).pattern g) \ V).card : ℝ) ≤ c * E + 2 * (C₀ : ℝ) * M := by
  intro K J oldAt V E M
  have hV : V ⊆ (G).pattern g := by
    intro q hq
    obtain ⟨o, ho, hqo⟩ := Finset.mem_biUnion.mp hq
    apply Finset.mem_biUnion.mpr
    refine ⟨o, ho, ?_⟩
    rcases o with B | x
    · exact hsub B hqo
    · exact (Finset.notMem_empty _ hqo).elim
  refine ⟨hV, ?_⟩
  let excess := K.biUnion (fun o => (G).foot o \ oldAt o)
  let marks := J.biUnion (G).foot
  have hcov : (G).pattern g \ V ⊆ excess ∪ marks := by
    intro q hq
    obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨o, ho, hqo⟩ := Finset.mem_biUnion.mp hp
    rcases o with B | x
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Sum.inl B,
        Finset.mem_filter.mpr ⟨ho, trivial⟩, Finset.mem_sdiff.mpr ⟨hqo,
          fun h => hn (Finset.mem_biUnion.mpr ⟨Sum.inl B, ho, h⟩)⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨Sum.inr x, Finset.mem_filter.mpr ⟨ho, trivial⟩, hqo⟩)
  have he : (excess.card : ℝ) ≤ c * E := by
    calc
      _ ≤ ∑ o ∈ K, ((((G).foot o \ oldAt o).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ c * E := by
        change _ ≤ c * ∑ o ∈ K, (g o : ℝ) * auxiliaryGasObjectCost U s o
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        rintro (B | x) ho
        · have hm : (1 : ℝ) ≤ g (Sum.inl B) := by
            exact_mod_cast Nat.pos_of_ne_zero
              (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp ho).1)
          have hn := hE B
          change ((((G).foot (.inl B) \ old B).card : ℕ) : ℝ) ≤
            c * ((g (Sum.inl B) : ℝ) * B.val.history.excess)
          exact (hrem B).trans (mul_le_mul_of_nonneg_left
            (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hm hn) hc)
        · exact ((Finset.mem_filter.mp ho).2 : False).elim
  have hm : (marks.card : ℝ) ≤ 2 * (C₀ : ℝ) * M :=
    auxiliaryGas_markUnion_card_le U s g
  have hsize : (((G).pattern g \ V).card : ℝ) ≤ (excess.card : ℝ) + marks.card := by
    exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  linarith

/-- The singleton additions in an actual marked gas term are the history
expansion and the mark carriers outside the old footprint. Their distinct
contact faces cost at most (3E+2C_0M), with mass counted with multiplicity
(Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGas_additionUnion_card_le
    (hS : AuxiliarySectorVerticalActive S₀) (g : (G).Config) :
    ∃ old : (G).Comp → Finset Face,
      (∀ B, ∃ W : Finset (CylOrientedFace (auxiliaryPeriodMap S₀)),
        (W : Set _) = (⋃ A : AuxiliaryHistoryBaseComponent B.val,
          cylOrientedFace (auxiliaryPeriodMap S₀) '' (cylInterfaceBaseFootprintComponents
            B.val.history.lower B.val.history.verticalDefects A).1) ∧
        old B = auxiliaryWindowContactFaces U s W ∧ old B ⊆ (G).foot (Sum.inl B)) ∧
      let K := g.support.filter fun o => match o with
        | .inl _ => True
        | .inr _ => False
      let J := g.support.filter fun o => match o with
        | .inl _ => False
        | .inr _ => True
      let oldAt : (G).Obj → Finset Face := Sum.elim old (fun _ => ∅)
      let V := g.support.biUnion oldAt
      let E := ∑ o ∈ K, (g o : ℝ) * auxiliaryGasObjectCost U s o
      let M := ∑ o ∈ J, (g o : ℝ) * auxiliaryGasObjectCost U s o
      V ⊆ (G).pattern g ∧ ((((G).pattern g) \ V).card : ℝ) ≤ 3 * E + 2 * (C₀ : ℝ) * M := by
  choose I W hW hcover hI hlen hsub hcount hcontact hs using
    auxiliaryNormalizedBlock_incidenceAndAdditionBudget U s 0 hS
  let old (B : (G).Comp) := auxiliaryWindowContactFaces U s (W B)
  have hold (B : (G).Comp) : old B ⊆ (G).foot (Sum.inl B) :=
    Finset.image_subset_image (hsub B)
  refine ⟨old, fun B => ⟨W B, hW B, rfl, hold B⟩, ?_⟩
  refine auxiliaryGas_remainder_le_of_block U s g old 3 (by norm_num) hold ?_ hcontact
  intro B
  have h := hI B
  linarith [Nat.cast_nonneg (α := ℝ) (I B).card]

/-- The actual gas term's retained long old incidences leave a remainder
bounded by `(38L+3) E + 2C₀ M`. For the source's low-cost branch the
same remainder is bounded by the corresponding (L/B_I) estimate
(Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGas_shortIncidenceRemainder
    (hS : AuxiliarySectorVerticalActive S₀) (g : (G).Config) (L : ℕ) (β : ℝ) :
    ∃ retained : (G).Comp → Finset Face,
      (∀ B, ∃ (I : Finset (Σ d : AuxiliaryOldOwner B.val, AuxiliaryOldOwnerSlot B.val d))
          (W : Finset (CylOrientedFace (auxiliaryPeriodMap S₀))),
        let slice := fun a : Σ d : AuxiliaryOldOwner B.val, AuxiliaryOldOwnerSlot B.val d =>
          W.filter (fun q => q ∈ auxiliaryOldOwnerFaces B.val a.1 ∧
            auxiliaryOldOwnerSlot B.val a.1 q = a.2)
        (W : Set _) = (⋃ A : AuxiliaryHistoryBaseComponent B.val,
          cylOrientedFace (auxiliaryPeriodMap S₀) '' (cylInterfaceBaseFootprintComponents
            B.val.history.lower B.val.history.verticalDefects A).1) ∧
        W = I.biUnion slice ∧
        retained B = auxiliaryWindowContactFaces U s ((I.filter fun a => L ≤ (slice a).card).biUnion slice) ∧
        (∑ a ∈ I, (slice a).card) ≤ 75 * (auxiliaryNormalizedBlockFootprint U s B).card ∧
        (∀ d : AuxiliaryOldOwner B.val, ∀ q ∈ auxiliaryOldOwnerFaces B.val d,
          ⟨d, auxiliaryOldOwnerSlot B.val d q⟩ ∈ I)) ∧
      let K := g.support.filter fun o => match o with
        | .inl _ => True
        | .inr _ => False
      let J := g.support.filter fun o => match o with
        | .inl _ => False
        | .inr _ => True
      let oldAt : (G).Obj → Finset Face := Sum.elim retained (fun _ => ∅)
      let V := g.support.biUnion oldAt
      let E := ∑ o ∈ K, (g o : ℝ) * auxiliaryGasObjectCost U s o
      let M := ∑ o ∈ J, (g o : ℝ) * auxiliaryGasObjectCost U s o
      V ⊆ (G).pattern g ∧ ((((G).pattern g) \ V).card : ℝ) ≤ (38 * (L : ℝ) + 3) * E + 2 * (C₀ : ℝ) * M ∧
        (0 < β → interfaceHistoryBudget β * auxiliaryGasCost U s g < ((G).pattern g).card →
          (((G).pattern g \ V).card : ℝ) ≤
            max (38 * (L : ℝ) + 3) (2 * (C₀ : ℝ)) *
              (((G).pattern g).card : ℝ) / interfaceHistoryBudget β) := by
  choose I W hW hcover hI hlen hsub hrem hs using
    fun B => auxiliaryNormalizedBlock_shortIncidenceRemainder U s hS B L
  let retained (B : (G).Comp) :=
    let slice := fun a : Σ d : AuxiliaryOldOwner B.val, AuxiliaryOldOwnerSlot B.val d =>
      (W B).filter (fun q => q ∈ auxiliaryOldOwnerFaces B.val a.1 ∧
        auxiliaryOldOwnerSlot B.val a.1 q = a.2)
    auxiliaryWindowContactFaces U s (((I B).filter fun a => L ≤ (slice a).card).biUnion slice)
  have hE (B : (G).Comp) : 0 ≤ B.val.history.excess := by
    have h := hI B
    linarith [Nat.cast_nonneg (α := ℝ) (I B).card]
  refine ⟨retained, fun B => ⟨I B, W B, hW B, hcover B, rfl, hlen B, hs B⟩, ?_⟩
  intro K J oldAt V E M
  obtain ⟨hV, hc⟩ := auxiliaryGas_remainder_le_of_block U s g retained
    (38 * L + 3) (by positivity) hsub hE hrem
  refine ⟨hV, hc, ?_⟩
  intro hβ hlow
  have hcost : E + M = auxiliaryGasCost U s g := by
    unfold auxiliaryGasCost
    change (∑ o ∈ K, _) + (∑ o ∈ J, _) = _
    have hJ : J = g.support.filter (fun o => ¬ (match o with
        | .inl _ => True
        | .inr _ => False)) := by
      ext o
      rcases o with B | x <;> simp [J]
    rw [hJ]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have he : 0 ≤ E := by
    apply Finset.sum_nonneg
    rintro (B | x) ho
    · exact mul_nonneg (Nat.cast_nonneg _) (hE B)
    · exact ((Finset.mem_filter.mp ho).2 : False).elim
  have hm : 0 ≤ M := by
    apply Finset.sum_nonneg
    rintro (B | ⟨x, a⟩) ho
    · exact ((Finset.mem_filter.mp ho).2 : False).elim
    · cases x <;> exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let C := max (38 * (L : ℝ) + 3) (2 * (C₀ : ℝ))
  have hC : 0 ≤ C := (by positivity : 0 ≤ (38 : ℝ) * L + 3).trans (le_max_left _ _)
  have hB := interfaceHistoryBudget_pos hβ
  have hlow' : auxiliaryGasCost U s g ≤ (((G).pattern g).card : ℝ) / interfaceHistoryBudget β := by
    apply (le_div_iff₀ hB).mpr
    simpa only [mul_comm] using hlow.le
  calc
    _ ≤ (38 * (L : ℝ) + 3) * E + 2 * (C₀ : ℝ) * M := hc
    _ ≤ C * E + C * M := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hm)
    _ = C * auxiliaryGasCost U s g := by rw [← mul_add, hcost]
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hlow' hC

end
end TiltedIsing.Impl.RG
