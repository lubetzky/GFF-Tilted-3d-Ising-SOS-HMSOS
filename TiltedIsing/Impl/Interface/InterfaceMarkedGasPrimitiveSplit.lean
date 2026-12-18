-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasSignedExp
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasBudget
import Mathlib.Tactic

/-! # The gas partition function as a sum over component families of an exponential

See the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]: summing first over the multisets of marks at a fixed
family `𝒳` of expanded components, the signed gas weight sums to `∏_{B ∈ 𝒳} e^{-t E(B)}` times the exponential
of the total weight of the marks that `𝒳` allows (the reference marks and the interaction marks all of whose
required components lie in `𝒳`).

This module is abstract: it works for an arbitrary `GasData` whose signed weights are absolutely summable and
whose allowed-mark weights are absolutely summable for every compatible family.  The interface instance is in
`InterfaceMarkedGasPrimitiveIdentity.lean`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface.MarkedGas

open scoped Classical ENNReal
noncomputable section

namespace GasData

variable {Face : Type} (G : GasData Face)

/-- A mark is allowed by a family `𝒳` of components when all components it requires lie in `𝒳`. -/
def AllowedMark (𝒳 : Finset G.Comp) (m : Σ x : G.Lab, G.Mk x) : Prop :=
  ∀ B ∈ G.req m.1 m.2, B ∈ 𝒳

/-- The weight of a mark if allowed by `𝒳`, else `0`. -/
def allowedWeight (𝒳 : Finset G.Comp) (m : Σ x : G.Lab, G.Mk x) : ℝ :=
  if G.AllowedMark 𝒳 m then G.mw m.1 m.2 else 0

/-- Pairwise compatible families of components. -/
def CompatFamily (𝒳 : Finset G.Comp) : Prop := ∀ B ∈ 𝒳, ∀ B' ∈ 𝒳, B ≠ B' → G.compat B B'

/-- **Splitting the gas partition function**: if the signed weights are summable and the allowed-mark weights
are absolutely summable for every compatible family, then the partition function is the sum over compatible
families `𝒳` of `(∏_{B ∈ 𝒳} cw B) * exp (∑ allowed mark weights)`, and the latter family is summable. -/
theorem weight_tsum_eq_exp (hsum : Summable G.weight)
    (hmark : ∀ 𝒳 : Finset G.Comp, G.CompatFamily 𝒳 →
      Summable (fun m : Σ x : G.Lab, G.Mk x => |G.allowedWeight 𝒳 m|)) :
    Summable (fun 𝒳 : {𝒳 : Finset G.Comp // G.CompatFamily 𝒳} =>
        (∏ B ∈ 𝒳.1, G.cw B) * Real.exp (∑' m, G.allowedWeight 𝒳.1 m)) ∧
      ∑' c : G.Config, G.weight c =
        ∑' 𝒳 : {𝒳 : Finset G.Comp // G.CompatFamily 𝒳},
          (∏ B ∈ 𝒳.1, G.cw B) * Real.exp (∑' m, G.allowedWeight 𝒳.1 m) := by
  classical
  -- the inner sum at a fixed component part
  let f : (G.Comp →₀ ℕ) × ((Σ x : G.Lab, G.Mk x) →₀ ℕ) → ℝ := fun p => G.weight (G.configSplit.symm p)
  have hf : Summable f := (Equiv.summable_iff G.configSplit.symm).mpr hsum
  let I : (G.Comp →₀ ℕ) → ℝ := fun a => ∑' S, f (a, S)
  have hZ : ∑' c : G.Config, G.weight c = ∑' a, I a := by
    rw [← (G.configSplit).symm.tsum_eq]
    exact hf.tsum_prod' (fun a => hf.prod_factor a)
  have hIsum : Summable I := hf.prod
  -- evaluation of the inner sum
  have hI : ∀ a : G.Comp →₀ ℕ, I a =
      if (∀ B, a B ≤ 1) ∧ G.CompatFamily a.support then
        (∏ B ∈ a.support, G.cw B) * Real.exp (∑' m, G.allowedWeight a.support m)
      else 0 := by
    intro a
    by_cases hV : (∀ B, a B ≤ 1) ∧ G.CompatFamily a.support
    · rw [if_pos hV]
      obtain ⟨ha1, hcompat⟩ := hV
      have hcw : ∀ B ∈ a.support, G.cw B ^ a B = G.cw B := by
        intro B hB
        have : a B = 1 := le_antisymm (ha1 B) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hB))
        rw [this, pow_one]
      have hterm : ∀ S : (Σ x : G.Lab, G.Mk x) →₀ ℕ, f (a, S) =
          (∏ B ∈ a.support, G.cw B) *
            S.prod (fun m l => (G.allowedWeight a.support m) ^ l / (l.factorial : ℝ)) := by
        intro S
        show G.weight (a.sumElim S) = _
        by_cases hS : ∀ m ∈ S.support, G.AllowedMark a.support m
        · have hvalid : G.Valid (a.sumElim S) := by
            refine ⟨?_, ?_, ?_⟩
            · intro B
              simpa [Finsupp.sumElim_inl] using ha1 B
            · intro B B' hB hB' hne
              simp only [Finsupp.sumElim_inl] at hB hB'
              exact hcompat B (Finsupp.mem_support_iff.mpr hB) B' (Finsupp.mem_support_iff.mpr hB') hne
            · intro m hm B hB
              simp only [Finsupp.sumElim_inr] at hm
              have := hS m (Finsupp.mem_support_iff.mpr hm) B hB
              simpa [Finsupp.sumElim_inl] using Finsupp.mem_support_iff.mp this
          simp only [GasData.weight, if_pos hvalid]
          rw [Finsupp.prod_sumElim]
          congr 1
          · exact Finset.prod_congr rfl fun B hB => hcw B hB
          · refine Finset.prod_congr rfl fun m hm => ?_
            have : G.allowedWeight a.support m = G.mw m.1 m.2 := by
              simp only [GasData.allowedWeight, if_pos (hS m hm)]
            simp only [Function.comp_apply, GasData.objWeight, this]
        · push Not at hS
          obtain ⟨m0, hm0, hm0n⟩ := hS
          have hnv : ¬ G.Valid (a.sumElim S) := by
            intro hv
            obtain ⟨-, -, h3⟩ := hv
            apply hm0n
            intro B hB
            have := h3 m0 (by simpa [Finsupp.sumElim_inr] using Finsupp.mem_support_iff.mp hm0) B hB
            simpa [Finsupp.sumElim_inl] using this
          have hz : S.prod (fun m l => (G.allowedWeight a.support m) ^ l / (l.factorial : ℝ)) = 0 := by
            refine Finset.prod_eq_zero hm0 ?_
            have hAw : G.allowedWeight a.support m0 = 0 := by
              simp only [GasData.allowedWeight, if_neg hm0n]
            have hpos : S m0 ≠ 0 := Finsupp.mem_support_iff.mp hm0
            simp [hAw, zero_pow hpos]
          simp [GasData.weight, hnv, hz]
      show ∑' S, f (a, S) = _
      rw [tsum_congr hterm, tsum_mul_left]
      congr 1
      have hmk := hmark a.support hcompat
      have := (tsum_config_eq_exp (G.allowedWeight a.support) hmk).2
      exact this
    · rw [if_neg hV]
      refine (tsum_congr fun S => ?_).trans tsum_zero
      show G.weight (a.sumElim S) = 0
      have hnv : ¬ G.Valid (a.sumElim S) := by
        intro hv
        apply hV
        obtain ⟨h1, h2, -⟩ := hv
        refine ⟨fun B => by simpa [Finsupp.sumElim_inl] using h1 B, ?_⟩
        intro B hB B' hB' hne
        exact h2 B B' (by simpa [Finsupp.sumElim_inl] using Finsupp.mem_support_iff.mp hB)
          (by simpa [Finsupp.sumElim_inl] using Finsupp.mem_support_iff.mp hB') hne
      simp [GasData.weight, hnv]
  -- reindex the component part by finite families
  let g : Finset G.Comp → ℝ := fun 𝒳 => I (G.compInd 𝒳)
  have hg : ∀ 𝒳 : Finset G.Comp, g 𝒳 = if G.CompatFamily 𝒳 then
      (∏ B ∈ 𝒳, G.cw B) * Real.exp (∑' m, G.allowedWeight 𝒳 m) else 0 := by
    intro 𝒳
    simp only [g]
    rw [hI, G.compInd_support]
    have h1 : ∀ B, G.compInd 𝒳 B ≤ 1 := fun B => by
      rw [GasData.compInd_apply]; split_ifs <;> simp
    by_cases hc : G.CompatFamily 𝒳
    · simp [hc, h1]
    · simp [hc]
  have hgsum : Summable g := hIsum.comp_injective G.compInd_injective
  have hZ' : ∑' a, I a = ∑' 𝒳 : Finset G.Comp, g 𝒳 := by
    refine ((G.compInd_injective).tsum_eq (f := I) ?_).symm
    intro a ha
    have hVa : (∀ B, a B ≤ 1) ∧ G.CompatFamily a.support := by
      by_contra hn
      apply ha
      rw [hI, if_neg hn]
    refine ⟨a.support, ?_⟩
    ext B
    rw [GasData.compInd_apply]
    by_cases hB : B ∈ a.support
    · rw [if_pos hB]
      exact (le_antisymm (hVa.1 B) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hB))).symm
    · rw [if_neg hB]
      exact (Finsupp.notMem_support_iff.mp hB).symm
  have hsub : ∑' 𝒳 : Finset G.Comp, g 𝒳 = ∑' 𝒳 : {𝒳 : Finset G.Comp // G.CompatFamily 𝒳},
      (∏ B ∈ 𝒳.1, G.cw B) * Real.exp (∑' m, G.allowedWeight 𝒳.1 m) := by
    have h0 := tsum_subtype ({𝒳 : Finset G.Comp | G.CompatFamily 𝒳})
      (fun 𝒳 : Finset G.Comp => (∏ B ∈ 𝒳, G.cw B) * Real.exp (∑' m, G.allowedWeight 𝒳 m))
    refine Eq.trans ?_ h0.symm
    refine tsum_congr fun 𝒳 => ?_
    rw [hg 𝒳]
    simp [Set.indicator_apply]
  refine ⟨?_, hZ.trans (hZ'.trans hsub)⟩
  have hsub2 : Summable (fun 𝒳 : {𝒳 : Finset G.Comp // G.CompatFamily 𝒳} => g 𝒳.1) :=
    hgsum.subtype _
  refine hsub2.congr fun 𝒳 => ?_
  rw [hg 𝒳.1, if_pos 𝒳.2]

end GasData

end
end TiltedIsing.Impl.Interface.MarkedGas

/-!
## Statement

* Source: the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].
* `GasData.weight_tsum_eq_exp G hsum hmark`: for a gas datum `G` with summable signed configuration weights
  (`hsum`) and, for every pairwise compatible family `𝒳` of components, absolutely summable weights of the marks
  allowed by `𝒳` (`hmark`), `∑'_c weight c = ∑'_{𝒳 compatible} (∏_{B ∈ 𝒳} cw B) * exp (∑' allowed mark weights)`
  and the right-hand family is summable.  No other premise; both premises are discharged at the interface in
  `InterfaceMarkedGasPrimitiveIdentity.lean` (by `interfaceMarkedGas_absBudget` and `interfaceMarkedGas_hmark`).
  PROVEN (abstract).
-/
