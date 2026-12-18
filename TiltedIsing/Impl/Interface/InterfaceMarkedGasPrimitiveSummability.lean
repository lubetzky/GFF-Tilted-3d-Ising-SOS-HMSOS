-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasPrimitiveSplit
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAbsBudget
import Mathlib.Tactic

/-! # Summability for the interface marked gas

The finite reference patch contains every component and mark footprint. The all-sector
budget therefore gives global summability of the signed gas weights.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
  (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- Every gas-object footprint is contained in the finite reference patch. -/
theorem interfaceMarkedGas_foot_subset_patch (β t : ℝ)
    (o : (interfaceMarkedGasData U hn M β t).Obj) :
    (interfaceMarkedGasData U hn M β t).foot o ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M) := by
  intro q hq
  have hq' : q ∈ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    rcases o with B | m
    · exact interfaceWitnessEnlargement_subset_reference U β M B.1 q hq
    · exact interfaceMarkFaces_subset_reference U hn M m.1 hq
  have : q ∈ (↑(interfacePositiveBudgetReferencePatch n Θ₁ Θ₂
      (interfaceReferenceSurface M)) : Set (InterfaceFaceOf n Θ₁ Θ₂)) := by
    rw [interfacePositiveBudgetReferencePatch_coe]
    exact hq'
  exact this

/-- The corrected gas has absolutely summable signed weights at sufficiently large temperature. -/
theorem interfaceMarkedGas_summable :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ β : ℝ,
      Summable (interfaceMarkedGasData U hn M β t).weight := by
  obtain ⟨Cb, t₀, hCb, hbudget⟩ := interfaceMarkedGas_absBudget U
  refine ⟨t₀, ?_⟩
  intro t ht β
  let G := interfaceMarkedGasData U hn M β t
  let W := interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)
  have hW : ∀ c : G.Config, ∀ o ∈ c.support, ∀ q ∈ G.foot o, q ∈ W := by
    intro c o ho q hq
    exact interfaceMarkedGas_foot_subset_patch U hn M β t o hq
  have hb := hbudget t ht β hn M W
  change (∑' c : G.Config, (if (∀ o ∈ c.support, ∀ q ∈ G.foot o, q ∈ W) then
    G.absWeight c else 0)) ≤ _ at hb
  have hb' : (∑' c : G.Config, G.absWeight c) ≤
      ENNReal.ofReal (Real.exp ((5 * (U.normC * Real.exp (-U.normc * t)) +
        interfacePositiveBudgetRate Cb (t - U.normC * Real.exp (-U.normc * t))) * (W.card : ℝ))) := by
    calc
      _ = ∑' c : G.Config, (if (∀ o ∈ c.support, ∀ q ∈ G.foot o, q ∈ W) then
          G.absWeight c else 0) := tsum_congr fun c => (if_pos (hW c)).symm
      _ ≤ _ := hb
  have hf : ∑' c : G.Config, ENNReal.ofReal |G.weight c| ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    simpa [G, GasData.absWeight] using hb'
  have hs := ENNReal.summable_toReal hf
  have ha : Summable (fun c : G.Config => |G.weight c|) := by
    simpa using hs
  exact ha.of_abs

/-- The allowed marks of every compatible component family are absolutely summable. -/
theorem interfaceMarkedGas_allowed_summable (β t : ℝ) (ht : U.threshold ≤ t)
    (ht4 : 4 * (C₀ : ℝ) * Real.log 3 ≤ t)
    (𝒳 : Finset (InterfaceGasComp M))
    (hc : (interfaceMarkedGasData U hn M β t).CompatFamily 𝒳) :
    Summable (fun m : Σ x, (interfaceMarkedGasData U hn M β t).Mk x =>
      |(interfaceMarkedGasData U hn M β t).allowedWeight 𝒳 m|) := by
  let G := interfaceMarkedGasData U hn M β t
  let W := interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)
  have hg : G.GoodFamily (fun q => q ∈ W) 𝒳 := by
    refine ⟨?_, hc⟩
    intro B hB q hq
    exact interfaceMarkedGas_foot_subset_patch U hn M β t (Sum.inl B) hq
  have hs := (interfaceMarkedGas_hmark U hn M β t ht ht4 W 𝒳 hg).1
  apply hs.congr
  intro m
  have hm : ∀ q ∈ G.lf m.1, q ∈ W := by
    intro q hq
    exact interfaceMarkedGas_foot_subset_patch U hn M β t (Sum.inr m) hq
  change (if G.MarksIn (fun q => q ∈ W) 𝒳 m then |G.mw m.1 m.2| else 0) =
    |G.allowedWeight 𝒳 m|
  have he : G.MarksIn (fun q => q ∈ W) 𝒳 m ↔ G.AllowedMark 𝒳 m :=
    ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩
  by_cases h : G.AllowedMark 𝒳 m
  · simp [he.mpr h, GasData.allowedWeight, h]
  · have hn' : ¬ G.MarksIn (fun q => q ∈ W) 𝒳 m := fun h' => h (he.mp h')
    rw [if_neg hn']
    have hz : G.allowedWeight 𝒳 m = 0 := by simp [GasData.allowedWeight, h]
    rw [hz, abs_zero]

/-- A Möbius mark vanishes when one of its components changes no carrier plaquette. -/
theorem interfaceCompMobius_eq_zero_of_disjoint (x : InterfaceContactLabelOf U hn M)
    (V : Finset (InterfaceGasComp M)) (B : InterfaceGasComp M) (hB : B ∈ V)
    (hdisj : Disjoint (interfaceCompChange U hn M B)
      (U.family.carrier (interfacePhysicalContactWorld U hn M.1) x)) :
    interfaceCompMobius U hn M x V = 0 := by
  apply interfacePerturbedMobiusCoefficient_eq_zero_of_irrelevant _ V B hB
  intro T hT
  exact interfaceCompContact_insert_of_disjoint U hn M x B T hdisj

/-- Summing the marks gives the exponential at each compatible component family. -/
theorem interfaceMarkedGas_sum_exp :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ β : ℝ,
      let G := interfaceMarkedGasData U hn M β t
      Summable (fun 𝒳 : {𝒳 : Finset G.Comp // G.CompatFamily 𝒳} =>
        (∏ B ∈ 𝒳.1, G.cw B) * Real.exp (∑' m, G.allowedWeight 𝒳.1 m)) ∧
      ∑' c : G.Config, G.weight c =
        ∑' 𝒳 : {𝒳 : Finset G.Comp // G.CompatFamily 𝒳},
          (∏ B ∈ 𝒳.1, G.cw B) * Real.exp (∑' m, G.allowedWeight 𝒳.1 m) := by
  obtain ⟨t₀, hs⟩ := interfaceMarkedGas_summable U hn M
  refine ⟨max t₀ (max U.threshold (4 * (C₀ : ℝ) * Real.log 3)), ?_⟩
  intro t ht β
  apply GasData.weight_tsum_eq_exp _ (hs t (le_trans (le_max_left _ _) ht) β)
  intro 𝒳 hc
  exact interfaceMarkedGas_allowed_summable U hn M β t
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht)) 𝒳 hc

end
end TiltedIsing.Impl.Interface
