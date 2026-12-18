-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasInterface
import Mathlib.Tactic

/-! # Families of expanded components and the positive history budget

See the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`] (the history sum `∑_{𝒳: Q_r ⊂ W} e^{-(t-δ_t)E(𝒳)}` is bounded by
`e^{ε^I_{t-δ_t}|W|}` by the a priori bound of `prop:interface-perturbed-expanded-footprints`).

This file proves the combinatorial transfer between the components of the corrected gas
(`InterfaceGasComp`: single blocks of the expanded overlap partition) and the compatible collections of base
components of the positive budget: a family of pairwise expanded-disjoint blocks has the blocks as its own
expanded overlap partition (`interfacePerturbedExpandedComponents_biUnion`), the union of the blocks is a
compatible collection with footprint in the window, the map is injective, and the weights agree.  Hence the
sum over good families of `∏ e^{-t'E(B)}` is at most the positive budget coefficient
(`interfaceGasFamilies_weightSum_le`), which is the hypothesis `hcomp` of `GasData.absWeight_tsum_le` at
`e_B = δ E(B)`, `t' = t - δ`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical ENNReal symmDiff
open scoped InterfaceDiscreteMeasurable
noncomputable section

section Partition

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- **A family of blocks that are their own expanded components and have pairwise disjoint expanded patterns
is the expanded overlap partition of its union.** -/
theorem interfacePerturbedExpandedComponents_biUnion
    (𝒳 : Finset (Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)))
    (hself : ∀ B ∈ 𝒳, interfacePerturbedExpandedComponents B = {B})
    (hdisj : ∀ B ∈ 𝒳, ∀ B' ∈ 𝒳, B ≠ B' →
      Disjoint (mixedFamilyPattern interfacePerturbedExpandedPattern B)
        (mixedFamilyPattern interfacePerturbedExpandedPattern B')) :
    interfacePerturbedExpandedComponents (𝒳.biUnion id) = 𝒳 := by
  let Q := interfacePerturbedExpandedPattern (φ := φ) (hφ := hφ)
  unfold interfacePerturbedExpandedComponents
  refine (overlapPartition_unique Q (𝒳.biUnion id) 𝒳 ⟨rfl, ?_, ?_⟩).symm
  · intro B hB
    have h1 := mixedComponents_isOverlapPartition Q B
    have h2 : B ∈ mixedComponents Q B := by
      have := hself B hB
      unfold interfacePerturbedExpandedComponents at this
      rw [this]; exact Finset.mem_singleton_self B
    exact h1.2.1 B h2
  · intro B hB B' hB' hne D hD E hE
    have hd := hdisj B hB B' hB' hne
    have hQ : Disjoint (Q D) (Q E) :=
      Finset.disjoint_of_subset_left (Finset.subset_biUnion_of_mem Q hD)
        (Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem Q hE) hd)
    refine ⟨?_, hQ⟩
    rintro rfl
    obtain ⟨q, hq⟩ := interfacePerturbedExpandedPattern_nonempty D
    exact Finset.disjoint_left.mp hQ hq hq

end Partition

section Budget

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- The union of the atoms of a family of gas components. -/
def interfaceGasUnion (𝒳 : Finset (InterfaceGasComp M)) : Finset (InterfaceAtomOf M) :=
  𝒳.biUnion fun B => B.1

theorem interfaceGasUnion_eq (𝒳 : Finset (InterfaceGasComp M)) :
    interfaceGasUnion M 𝒳 = (𝒳.image Subtype.val).biUnion id := by
  ext a; simp [interfaceGasUnion]

/-- Expanded-disjoint gas components. -/
def InterfaceGasCompatible (𝒳 : Finset (InterfaceGasComp M)) : Prop :=
  ∀ B ∈ 𝒳, ∀ B' ∈ 𝒳, B ≠ B' →
    Disjoint (interfaceExpandedComponentPattern M B.1) (interfaceExpandedComponentPattern M B'.1)

theorem interfaceGasUnion_expandedComponents (𝒳 : Finset (InterfaceGasComp M))
    (h : InterfaceGasCompatible M 𝒳) :
    interfacePerturbedExpandedComponents (interfaceGasUnion M 𝒳) = 𝒳.image Subtype.val := by
  rw [interfaceGasUnion_eq]
  refine interfacePerturbedExpandedComponents_biUnion _ ?_ ?_
  · intro B hB
    obtain ⟨B', _, rfl⟩ := Finset.mem_image.mp hB
    exact B'.2.2.2
  · intro B hB B' hB' hne
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hB'
    exact h C hC C' hC' (fun e => hne (by rw [e]))

theorem interfaceGasUnion_injOn : Set.InjOn (interfaceGasUnion M)
    {𝒳 : Finset (InterfaceGasComp M) | InterfaceGasCompatible M 𝒳} := by
  intro 𝒳 h𝒳 𝒴 h𝒴 heq
  have h1 := interfaceGasUnion_expandedComponents M 𝒳 h𝒳
  have h2 := interfaceGasUnion_expandedComponents M 𝒴 h𝒴
  rw [heq] at h1
  have himg : 𝒳.image Subtype.val = 𝒴.image Subtype.val := h1.symm.trans h2
  exact Finset.image_injective Subtype.val_injective himg

/-- The energy of the union is the sum of the excesses of the components. -/
theorem interfaceGasUnion_energy (𝒳 : Finset (InterfaceGasComp M)) (h : InterfaceGasCompatible M 𝒳) :
    ∑ G ∈ interfaceGasUnion M 𝒳, interfaceProposedGroupEnergy G =
      ∑ B ∈ 𝒳, interfaceExpandedComponentExcess M B.1 := by
  unfold interfaceGasUnion interfaceExpandedComponentExcess
  rw [Finset.sum_biUnion]
  intro B hB B' hB' hne
  rw [Function.onFun, Finset.disjoint_left]
  intro a ha ha'
  have hd := h B hB B' hB' hne
  obtain ⟨q, hq⟩ := interfacePerturbedExpandedPattern_nonempty a
  have hq1 : q ∈ interfaceExpandedComponentPattern M B.1 :=
    Finset.mem_biUnion.mpr ⟨a, ha, hq⟩
  have hq2 : q ∈ interfaceExpandedComponentPattern M B'.1 :=
    Finset.mem_biUnion.mpr ⟨a, ha', hq⟩
  exact Finset.disjoint_left.mp hd hq1 hq2

/-- **The positive history budget bounds the sum over families of gas components** (the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]):
the sum over families of pairwise expanded-disjoint gas components with footprint in `W` of
`∏ e^{-t' E(B)}` is at most the coefficient `F^I_{t'}(W ∩ reference)` of the positive budget; with
`t' = t - δ` and `e_B = δ E(B)` this is the hypothesis `hcomp` of `GasData.absWeight_tsum_le`. -/
theorem interfaceGasFamilies_weightSum_le (β t t' : ℝ) (W : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
    ∑' 𝒳 : {𝒳 : Finset (InterfaceGasComp M) //
        (interfaceMarkedGasData U hn M β t).GoodFamily (fun q => q ∈ W) 𝒳},
      ∏ B ∈ 𝒳.1, ENNReal.ofReal (Real.exp (-t' * interfaceExpandedComponentExcess M B.1)) ≤
    (interfacePositiveBudgetComponentCoefficients (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) t').1
      (W.filter fun q => q ∈ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1) := by
  classical
  let W' := W.filter fun q => q ∈ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1
  have hcompat : ∀ 𝒳 : {𝒳 : Finset (InterfaceGasComp M) //
      (interfaceMarkedGasData U hn M β t).GoodFamily (fun q => q ∈ W) 𝒳},
      InterfaceGasCompatible M 𝒳.1 := fun 𝒳 => 𝒳.2.2
  let flatten : {𝒳 : Finset (InterfaceGasComp M) //
      (interfaceMarkedGasData U hn M β t).GoodFamily (fun q => q ∈ W) 𝒳} →
      InterfaceCompatibleComponentCollection (φ := interfaceReferenceSurface M)
        (hφ := sosPhysicalImageReference_monotone M) W' := fun 𝒳 =>
    ⟨interfaceGasUnion M 𝒳.1, by
      refine ⟨?_, ?_⟩
      · intro G hG q hq
        obtain ⟨B, hB, hGB⟩ := Finset.mem_biUnion.mp hG
        have h1 := interfacePerturbedExpandedPattern_contains_old G hq
        have h2 : q ∈ interfaceExpandedComponentPattern M B.1 :=
          Finset.mem_biUnion.mpr ⟨G, hGB, Finset.mem_coe.mp h1⟩
        have h3 : q ∈ interfaceWitnessEnlargement U β M B.1 :=
          interfaceWitnessEnlargement_cover U β M B.1 h2
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨𝒳.2.1 B hB q h3, interfaceWitnessEnlargement_subset_reference U β M B.1 q h3⟩)
      · intro G hG H hH hne
        obtain ⟨B, hB, hGB⟩ := Finset.mem_biUnion.mp hG
        obtain ⟨B', hB', hHB'⟩ := Finset.mem_biUnion.mp hH
        by_cases hBB : B = B'
        · subst hBB
          exact B.2.2.1 G hGB H hHB' hne
        · have hd := hcompat 𝒳 B hB B' hB' hBB
          have hG1 := interfacePerturbedExpandedPattern_contains_old G
          have hH1 := interfacePerturbedExpandedPattern_contains_old H
          rw [Set.disjoint_left]
          intro q hqG hqH
          have h1 : q ∈ interfaceExpandedComponentPattern M B.1 :=
            Finset.mem_biUnion.mpr ⟨G, hGB, Finset.mem_coe.mp (hG1 hqG)⟩
          have h2 : q ∈ interfaceExpandedComponentPattern M B'.1 :=
            Finset.mem_biUnion.mpr ⟨H, hHB', Finset.mem_coe.mp (hH1 hqH)⟩
          exact Finset.disjoint_left.mp hd h1 h2⟩
  have hinj : Function.Injective flatten := by
    intro 𝒳 𝒴 h
    apply Subtype.ext
    exact interfaceGasUnion_injOn M (hcompat 𝒳) (hcompat 𝒴) (congrArg Subtype.val h)
  have hweight : ∀ 𝒳 : {𝒳 : Finset (InterfaceGasComp M) //
      (interfaceMarkedGasData U hn M β t).GoodFamily (fun q => q ∈ W) 𝒳},
      ∏ B ∈ 𝒳.1, ENNReal.ofReal (Real.exp (-t' * interfaceExpandedComponentExcess M B.1)) =
        interfaceCompatibleComponentCollectionWeight t' (flatten 𝒳).1 := by
    intro 𝒳
    unfold interfaceCompatibleComponentCollectionWeight
    show _ = ENNReal.ofReal (Real.exp (-t' * ∑ G ∈ interfaceGasUnion M 𝒳.1,
      interfaceProposedGroupEnergy G))
    rw [interfaceGasUnion_energy M 𝒳.1 (hcompat 𝒳), Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  calc _ = ∑' 𝒳 : {𝒳 : Finset (InterfaceGasComp M) //
          (interfaceMarkedGasData U hn M β t).GoodFamily (fun q => q ∈ W) 𝒳},
        interfaceCompatibleComponentCollectionWeight t' (flatten 𝒳).1 := tsum_congr hweight
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hinj
        (fun S => interfaceCompatibleComponentCollectionWeight t' S.1)

end Budget

end
end TiltedIsing.Impl.Interface

/-!
## Statement

* Source: the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`].
* `interfacePerturbedExpandedComponents_biUnion`: for a finite family `𝒳` of blocks, each its own expanded
  component and pairwise expanded-disjoint, `interfacePerturbedExpandedComponents (⋃ 𝒳) = 𝒳`.  PROVEN, no
  premise beyond the two displayed (both discharged for the gas components).
* `interfaceGasUnion_injOn`, `interfaceGasUnion_energy`: the union of the atoms of a compatible family of gas
  components determines the family and has the summed energy.  PROVEN.
* `interfaceGasFamilies_weightSum_le U hn M β t t' W`: the sum over good families (pairwise expanded-disjoint
  gas components with footprint in `W`, geometry at `β`) of `∏ e^{-t' E(B)}` is at most the positive-budget
  coefficient `(interfacePositiveBudgetComponentCoefficients t').1 (W ∩ reference faces)`.  PROVEN, no
  premise.  Combined with `interfacePositiveBudget_prop` (rate `C e^{-t'/64}`, `t' ≥ t₀`) it is the hypothesis
  `hcomp` of `GasData.absWeight_tsum_le`.
-/
