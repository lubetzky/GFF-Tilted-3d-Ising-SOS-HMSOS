-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryFatPresentation
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryMarkedRates
import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionLiftRegrouping

/-! # The actual fat envelope is supported on six-class patterns -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S" => U.sectorEquiv s
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S)
local notation "Face" => U.family.Plaquette (some s)

-- Statement (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). A nonzero fat envelope is the
-- sum over exact final groups. Its pattern exceeds the doubled budget,
-- and every root has the stated six-class remainder and exception bounds.
theorem auxiliaryLiftFirstFatEnvelope_sixClass
    (hS : AuxiliarySectorVerticalActive S) (t β : ℝ) (hβ : 1 < β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (P : Finset Face)
    (hP : auxiliaryLiftFirstEnlargedSplitEnvelope U s false t β L hL R hR P ≠ 0) :
    let W := (P.subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s)
    interfaceHistoryBudget β < (W.card : ℝ) ∧
    ∀ root ∈ periodicPatternSupport (S).n (S).Θ₁ (S).Θ₂ W,
      ∃ p : PeriodicSixUnionPresentation (S).n (S).Θ₁ (S).Θ₂ R
        (β ^ (-(1 / 10 : ℝ)) +
          max (38 * (L : ℝ) + 3) (2 * (C₀ : ℝ)) / interfaceHistoryBudget β)
        (interfaceAuxiliaryExceptionalConstant * R ^ 2 / L) W.card root,
        p.tiles = periodicTilePattern (S).n (S).Θ₁ (S).Θ₂ W := by
  intro W
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  let Atom := {g : G.Config // IsGroup G.ov g}
  let base (g : Atom) := G.pattern g.val
  let Q := auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR
  let window (g : Atom) := Q g.val
  let val : Atom ↪ G.Config := Function.Embedding.subtype _
  let term (B : SummandFiber base window P) : ℝ≥0∞ :=
    if decide (β ^ (-(1 / 10 : ℝ)) * (P.card : ℝ) ≤
      auxiliaryLiftFirstHighCostMass U s t β (B.val.map val)) = false then
      ENNReal.ofReal |∏ g ∈ B.val, G.weight g.val| else 0
  change (∑' B, term B) ≠ 0 at hP
  obtain ⟨B, hB⟩ : ∃ B, term B ≠ 0 := by
    by_contra! hz
    exact hP (ENNReal.tsum_eq_zero.mpr hz)
  let F := B.val.map val
  have hF : ValidFamily G.ov F :=
    ((auxiliaryLiftFirstBaseFamilyEquiv U s hS t).symm ⟨B.val, B.property.1.2.1⟩).property
  have hpattern : mixedFamilyPattern Q F = P := by
    rw [← B.property.2]
    change (B.val.map val).biUnion Q = B.val.biUnion window
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, hq⟩
      exact ⟨g, hg, hq⟩
    · rintro ⟨g, hg, hq⟩
      exact ⟨val g, ⟨g, hg, rfl⟩, hq⟩
  have hblockAtom : mixedComponents window B.val = {B.val} := by
    symm
    apply Sos.EnlargedGas.overlapPartition_unique
    refine ⟨by simp, ?_, ?_⟩
    · intro C hC
      obtain rfl := Finset.mem_singleton.mp hC
      exact ⟨B.property.1.1, B.property.1.2.2⟩
    · intro C hC D hD hne
      exact (hne ((Finset.mem_singleton.mp hC).trans (Finset.mem_singleton.mp hD).symm)).elim
  have hblock : mixedComponents Q F = {F} := by
    unfold F
    rw [interfacePerturbedMixedComponents_map_of_overlap val window Q B.val
      (fun _ _ _ _ => Iff.rfl), hblockAtom, Finset.map_singleton]
    rfl
  unfold term at hB
  split_ifs at hB with hfat <;> try contradiction
  have hcut : auxiliaryLiftFirstHighCostMass U s t β F <
      β ^ (-(1 / 10 : ℝ)) * (mixedFamilyPattern Q F).card := by
    rw [hpattern]
    exact lt_of_not_ge (of_decide_eq_false hfat)
  have hw : G.absWeight (familyConfig F) ≠ 0 := by
    rw [GasData.absWeight, familyConfig_prod G.ov G.weight
      (fun _ _ hs => GasData.weight_add hs) G.weight_zero F hF]
    rw [show F = B.val.map val from rfl, Finset.prod_map]
    exact hB
  obtain ⟨hsize, hclasses⟩ := auxiliaryLiftFirstGasFatFamily_sixClass_with_constant
    U s hS β hβ L hL R hR t F hF hblock hcut hw
  rw [hpattern] at hsize hclasses
  exact ⟨hsize, fun root hr => by
    obtain ⟨p, htiles, _⟩ := hclasses root hr
    exact ⟨p, htiles⟩⟩

end
end TiltedIsing.Impl.RG
