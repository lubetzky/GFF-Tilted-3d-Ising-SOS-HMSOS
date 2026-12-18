-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityKernel

/-! # Deletion for a countable marked hard-core gas

This is the probability bridge needed when the polymers retain full spin-change marks.
Unlike the finite support gas, the polymer carrier may be countable. -/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open scoped BigOperators Classical

/-- Finite compatible families of marked polymers. Compatibility is imposed only between
distinct marks, so the formulation permits the usual hard-core relation. -/
def MarkedGasFamily {α : Type*} (compatible : α → α → Prop) :=
  {F : Finset α // (F : Set α).Pairwise compatible}

/-- Product activity of a finite family of full marked defects. -/
noncomputable def markedGasFamilyWeight {α : Type*}
    (compatible : α → α → Prop) (activity : α → ENNReal)
    (F : MarkedGasFamily compatible) : ENNReal :=
  ∏ a ∈ F.1, activity a

/-- The countable hard-core partition function over finite compatible marked families. -/
noncomputable def markedGasPartition {α : Type*} (compatible : α → α → Prop)
    (activity : α → ENNReal) : ENNReal :=
  ∑' F : MarkedGasFamily compatible, markedGasFamilyWeight compatible activity F

/-- The normalized marked hard-core law when its partition function is finite. -/
noncomputable def markedHardCoreGasPMF {α : Type*} (compatible : α → α → Prop)
    (activity : α → ENNReal)
    (hpos : markedGasPartition compatible activity ≠ 0)
    (htop : markedGasPartition compatible activity ≠ ⊤) :
    PMF (MarkedGasFamily compatible) := by
  classical
  exact PMF.normalize (markedGasFamilyWeight compatible activity) hpos htop

/-- A specified finite compatible collection occurs with probability no greater than the
product of its activities. The proof deletes those marked polymers from each family containing
them; deletion is injective on that event and factors the weight exactly. -/
theorem markedHardCoreGas_occurrence_le_product {α : Type*}
    (compatible : α → α → Prop) (activity : α → ENNReal)
    (J : Finset α)
    (hpos : markedGasPartition compatible activity ≠ 0)
    (htop : markedGasPartition compatible activity ≠ ⊤) :
    (∑' F : {F : MarkedGasFamily compatible // J ⊆ F.1},
      markedHardCoreGasPMF compatible activity hpos htop F.1) ≤
      ∏ a ∈ J, activity a := by
  classical
  let Gas := MarkedGasFamily compatible
  let hit : Gas → Prop := fun F => J ⊆ F.1
  let outside : {F : Gas // hit F} → Gas := fun F =>
    ⟨F.1.1 \ J, by
      intro a ha b hb hab
      exact F.1.2 (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 hab⟩
  have hweight (F : {F : Gas // hit F}) :
      markedGasFamilyWeight compatible activity F.1 =
        (∏ a ∈ J, activity a) *
          markedGasFamilyWeight compatible activity (outside F) := by
    let hsubset := F.2
    unfold markedGasFamilyWeight
    rw [show F.1.1 = J ∪ (F.1.1 \ J) by
      ext a
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro ha
        by_cases h : a ∈ J
        · exact Or.inl h
        · exact Or.inr ⟨ha, h⟩
      · rintro (ha | ⟨ha, _⟩)
        · exact hsubset ha
        · exact ha]
    rw [Finset.prod_union]
    apply Finset.disjoint_left.mpr
    intro a ha hmem
    exact (Finset.mem_sdiff.mp hmem).2 ha
  have houtside_inj : Function.Injective outside := by
    intro F G hFG
    apply Subtype.ext
    apply Subtype.ext
    have hF : F.1.1 = J ∪ F.1.1 \ J := by
      ext a
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro ha
        by_cases h : a ∈ J
        · exact Or.inl h
        · exact Or.inr ⟨ha, h⟩
      · rintro (ha | ⟨ha, _⟩)
        · exact F.2 ha
        · exact ha
    have hG : G.1.1 = J ∪ G.1.1 \ J := by
      ext a
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro ha
        by_cases h : a ∈ J
        · exact Or.inl h
        · exact Or.inr ⟨ha, h⟩
      · rintro (ha | ⟨ha, _⟩)
        · exact G.2 ha
        · exact ha
    have hdiff : F.1.1 \ J = G.1.1 \ J := by
      have hproj := congrArg Subtype.val hFG
      dsimp [outside] at hproj
      exact hproj
    calc
      F.1.1 = J ∪ (F.1.1 \ J) := hF
      _ = J ∪ (G.1.1 \ J) := congrArg (fun S : Finset α => J ∪ S) hdiff
      _ = G.1.1 := hG.symm
  have hsum_event :
      (∑' F : {F : Gas // hit F}, markedGasFamilyWeight compatible activity F.1) ≤
        (∏ a ∈ J, activity a) * markedGasPartition compatible activity := by
    calc
      _ = ∑' F : {F : Gas // hit F},
          (∏ a ∈ J, activity a) *
            markedGasFamilyWeight compatible activity (outside F) := by
        apply tsum_congr
        intro F
        exact hweight F
      _ = (∏ a ∈ J, activity a) *
          ∑' F : {F : Gas // hit F}, markedGasFamilyWeight compatible activity (outside F) := by
        rw [ENNReal.tsum_mul_left]
      _ ≤ (∏ a ∈ J, activity a) *
          ∑' G : Gas, markedGasFamilyWeight compatible activity G := by
        exact mul_le_mul_of_nonneg_left
          (ENNReal.tsum_comp_le_tsum_of_injective houtside_inj
            (markedGasFamilyWeight compatible activity)) bot_le
      _ = _ := rfl
  have hprob (F : Gas) :
      markedHardCoreGasPMF compatible activity hpos htop F =
        markedGasFamilyWeight compatible activity F *
          (markedGasPartition compatible activity)⁻¹ := by
    change (PMF.normalize (markedGasFamilyWeight compatible activity)
      (by simpa [markedGasPartition] using hpos)
      (by simpa [markedGasPartition] using htop)) F = _
    rw [PMF.normalize_apply]
    rfl
  calc
    _ = ∑' F : {F : Gas // hit F},
        markedGasFamilyWeight compatible activity F.1 *
          (markedGasPartition compatible activity)⁻¹ := by
      apply tsum_congr
      intro F
      rw [hprob]
    _ = (∑' F : {F : Gas // hit F}, markedGasFamilyWeight compatible activity F.1) *
        (markedGasPartition compatible activity)⁻¹ := ENNReal.tsum_mul_right
    _ ≤ ((∏ a ∈ J, activity a) *
        markedGasPartition compatible activity) *
          (markedGasPartition compatible activity)⁻¹ :=
        mul_le_mul_of_nonneg_right hsum_event bot_le
    _ ≤ ∏ a ∈ J, activity a := by
      calc
        _ = (∏ a ∈ J, activity a) *
            (markedGasPartition compatible activity *
              (markedGasPartition compatible activity)⁻¹) := by rw [mul_assoc]
        _ ≤ (∏ a ∈ J, (activity a : ENNReal)) * 1 :=
          mul_le_mul_of_nonneg_left (ENNReal.mul_inv_le_one _) bot_le
        _ = _ := mul_one _

/-- A weight-preserving equivalence reindexes the normalized marked law and any
observable of its atoms. This is the measure-level step used when a local reference
replacement gives a bijection of finite compatible families. -/
theorem normalizedMarkedLaw_map_eq_of_equiv {α β γ : Type*}
    (wα : α → ENNReal) (wβ : β → ENNReal)
    (e : α ≃ β) (observeα : α → γ) (observeβ : β → γ)
    (hweight : ∀ a, wα a = wβ (e a))
    (hobserve : ∀ a, observeα a = observeβ (e a))
    (hαpos : (∑' a, wα a) ≠ 0) (hαtop : (∑' a, wα a) ≠ ⊤)
    (hβpos : (∑' b, wβ b) ≠ 0) (hβtop : (∑' b, wβ b) ≠ ⊤) :
    (PMF.normalize wα hαpos hαtop).map observeα =
      (PMF.normalize wβ hβpos hβtop).map observeβ := by
  classical
  have hZ : (∑' a, wα a) = ∑' b, wβ b := by
    calc
      ∑' a, wα a = ∑' a, wβ (e a) := tsum_congr hweight
      _ = ∑' b, wβ b := e.tsum_eq wβ
  apply PMF.ext
  intro c
  rw [PMF.map_apply, PMF.map_apply]
  rw [show (PMF.normalize wα hαpos hαtop) = fun a =>
      wα a * (∑' a, wα a)⁻¹ from rfl]
  rw [show (PMF.normalize wβ hβpos hβtop) = fun b =>
      wβ b * (∑' b, wβ b)⁻¹ from rfl]
  rw [← hZ]
  calc
    (∑' a, if c = observeα a then wα a * (∑' x, wα x)⁻¹ else 0) =
        ∑' a, if c = observeβ (e a) then wβ (e a) * (∑' x, wα x)⁻¹ else 0 := by
          apply tsum_congr
          intro a
          rw [hobserve a, hweight a]
    _ = ∑' b, if c = observeβ b then wβ b * (∑' x, wα x)⁻¹ else 0 := by
          simpa using (e.tsum_eq (fun b : β =>
            if c = observeβ b then wβ b * (∑' x : α, wα x)⁻¹ else 0))

/-!
## Normalized marked-law reindexing helper

Lean statement, verbatim:

```lean
theorem normalizedMarkedLaw_map_eq_of_equiv {α β γ : Type*}
    (wα : α → ENNReal) (wβ : β → ENNReal)
    (e : α ≃ β) (observeα : α → γ) (observeβ : β → γ)
    (hweight : ∀ a, wα a = wβ (e a))
    (hobserve : ∀ a, observeα a = observeβ (e a))
    (hαpos : (∑' a, wα a) ≠ 0) (hαtop : (∑' a, wα a) ≠ ⊤)
    (hβpos : (∑' b, wβ b) ≠ 0) (hβtop : (∑' b, wβ b) ≠ ⊤) :
    (PMF.normalize wα hαpos hαtop).map observeα =
      (PMF.normalize wβ hβpos hβtop).map observeβ
```

* Left and right finite marked-family spaces, weights, and the reindexing bijection:
  `α`, `β`, `wα`, `wβ`, and `e`.
* Equality of each atom's weight: `hweight`.
* Equality of the observed local defect datum after reindexing: `hobserve`.
* Positivity and finiteness needed to normalize both laws: `hαpos`, `hαtop`, `hβpos`,
  and `hβtop`.
* Equality of the normalized observable laws: the conclusion.

This helper proves the measure-level normalization step by reindexing the partition sum and
the observable sum. It does not itself construct the HMSOS or planar lift bijections.

## Generic marked-gas deletion bridge

Lean statement, verbatim:

```lean
theorem markedHardCoreGas_occurrence_le_product {α : Type*}
    (compatible : α → α → Prop) (activity : α → ENNReal)
    (J : Finset α)
    (hpos : markedGasPartition compatible activity ≠ 0)
    (htop : markedGasPartition compatible activity ≠ ⊤) :
    (∑' F : {F : MarkedGasFamily compatible // J ⊆ F.1},
      markedHardCoreGasPMF compatible activity hpos htop F.1) ≤
      ∏ a ∈ J, activity a
```

* Mark type and hard-core relation: `α` and `compatible`.
* Activity of each full marked defect: `activity`.
* Fixed compatible collection whose joint occurrence is bounded: `J`.
* Nonzero finite normalizer needed for the PMF: `hpos` and `htop`.
* Occurrence probability and product activity bound: the conclusion.

This proves the generic deletion step for a countable marked hard-core gas. The bridge
from the HMSOS truncated state law to this marked-family law is not part of this module.
-/

end TiltedIsing.Impl.Hmsos

end
