-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAbstract
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasExp
import Mathlib.Tactic

/-! # The a priori absolute budget of the marked gas, abstractly

The proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`] and eq. (4.15) [`eq:interface-perturbed-all-sector-absolute-budget`]: "For every finite set `W` of reference plaquettes the sum of the
absolute weights with all component and mark footprints in `W` is
bounded by `exp[(δ_t + ε^I_{t-δ_t})|W|]`".

The proof of the source is in two parts, and so is the formal statement.  At a fixed compatible family
`𝒳` of components, the sum of the absolute weights of all multisets of marks with footprint in `W` and
required components in `𝒳` is the exponential of the sum of the absolute weights of the individual marks
(`tsum_config_le_exp`), and the latter is at most `ρ + ∑_{B ∈ 𝒳} e_B` (the anchored contact bound, the
hypothesis `hmark`: this is where the contact norm, the Möbius bound and the anchoring of the marks on the
changed faces enter at the interface).  The remaining sum over compatible families `𝒳` of
`∏_{B ∈ 𝒳} |cw B| e^{e_B}` is the positive budget at the shifted temperature (the hypothesis `hcomp`).
The conclusion is `exp (ρ + σ)`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface.MarkedGas

open scoped Classical ENNReal
noncomputable section

namespace GasData

variable {Face : Type} (G : GasData Face)

/-- Splitting a configuration into its component part and its mark part. -/
def configSplit : G.Config ≃ (G.Comp →₀ ℕ) × ((Σ x : G.Lab, G.Mk x) →₀ ℕ) where
  toFun c := (c.comapDomain Sum.inl Sum.inl_injective.injOn,
    c.comapDomain Sum.inr Sum.inr_injective.injOn)
  invFun p := p.1.sumElim p.2
  left_inv c := by
    ext o
    rcases o with B | m <;> simp [Finsupp.sumElim_apply]
  right_inv p := Prod.ext (Finsupp.comapDomain_inl_sumElim _ _) (Finsupp.comapDomain_inr_sumElim _ _)

/-- The component indicator `𝒳 ↦ 1_𝒳`. -/
def compInd (𝒳 : Finset G.Comp) : G.Comp →₀ ℕ := ∑ B ∈ 𝒳, Finsupp.single B 1

theorem compInd_apply (𝒳 : Finset G.Comp) (B : G.Comp) : G.compInd 𝒳 B = if B ∈ 𝒳 then 1 else 0 := by
  simp [compInd, Finsupp.finset_sum_apply, Finsupp.single_apply]

theorem compInd_support (𝒳 : Finset G.Comp) : (G.compInd 𝒳).support = 𝒳 := by
  ext B
  simp [Finsupp.mem_support_iff, compInd_apply]

theorem compInd_injective : Function.Injective G.compInd := by
  intro 𝒳 𝒴 h
  rw [← G.compInd_support 𝒳, ← G.compInd_support 𝒴, h]

/-- The marks whose footprint lies in `W` and whose required components lie in `𝒳`. -/
def MarksIn (W : Face → Prop) (𝒳 : Finset G.Comp) (m : Σ x : G.Lab, G.Mk x) : Prop :=
  (∀ f ∈ G.lf m.1, W f) ∧ ∀ B ∈ G.req m.1 m.2, B ∈ 𝒳

/-- Component families with footprints in `W` and pairwise compatible. -/
def GoodFamily (W : Face → Prop) (𝒳 : Finset G.Comp) : Prop :=
  (∀ B ∈ 𝒳, ∀ f ∈ G.cf B, W f) ∧ ∀ B ∈ 𝒳, ∀ B' ∈ 𝒳, B ≠ B' → G.compat B B'

/-- **The a priori absolute budget** (the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]; eq. (4.15) [`eq:interface-perturbed-all-sector-absolute-budget`]), in abstract form.  Hypotheses:
`hmark`: for every good family `𝒳`, the sum of the absolute weights of the marks with footprint in `W` and
required components in `𝒳` is finite and at most `ρ + ∑_{B ∈ 𝒳} e_B` (with `e_B ≥ 0`); `hcomp`: the sum
over good families of `∏ |cw B| e^{e_B}` is at most `exp σ`.  Conclusion: the sum of the absolute weights
of all configurations with footprint in `W` is at most `exp (ρ + σ)`. -/
theorem absWeight_tsum_le (W : Face → Prop) (ρ σ : ℝ) (e : G.Comp → ℝ) (he : ∀ B, 0 ≤ e B)
    (hmark : ∀ 𝒳 : Finset G.Comp, G.GoodFamily W 𝒳 →
      Summable (fun m : Σ x : G.Lab, G.Mk x =>
        if G.MarksIn W 𝒳 m then |G.mw m.1 m.2| else 0) ∧
      ∑' m : Σ x : G.Lab, G.Mk x, (if G.MarksIn W 𝒳 m then |G.mw m.1 m.2| else 0) ≤
        ρ + ∑ B ∈ 𝒳, e B)
    (hcomp : ∑' 𝒳 : {𝒳 : Finset G.Comp // G.GoodFamily W 𝒳},
      ∏ B ∈ 𝒳.1, (ENNReal.ofReal |G.cw B| * ENNReal.ofReal (Real.exp (e B))) ≤
        ENNReal.ofReal (Real.exp σ)) :
    ∑' c : G.Config, (if (∀ o ∈ c.support, ∀ f ∈ G.foot o, W f) then G.absWeight c else 0) ≤
      ENNReal.ofReal (Real.exp (ρ + σ)) := by
  -- Step 1: split configurations
  rw [← (G.configSplit).symm.tsum_eq, ENNReal.tsum_prod' (f := fun p =>
    (if (∀ o ∈ (G.configSplit.symm p).support, ∀ f ∈ G.foot o, W f) then
      G.absWeight (G.configSplit.symm p) else 0))]
  -- the mark-part weight at a fixed component part
  let amark : (G.Comp →₀ ℕ) → (Σ x : G.Lab, G.Mk x) → ℝ := fun a m =>
    if G.MarksIn W a.support m then |G.mw m.1 m.2| else 0
  let Kc : (G.Comp →₀ ℕ) → ℝ≥0∞ := fun a =>
    if (∀ B, a B ≤ 1) ∧ G.GoodFamily W a.support then ∏ B ∈ a.support, ENNReal.ofReal |G.cw B| else 0
  -- Step 2: the termwise bound
  have hterm : ∀ (a : G.Comp →₀ ℕ) (S : (Σ x : G.Lab, G.Mk x) →₀ ℕ),
      (if (∀ o ∈ (G.configSplit.symm (a, S)).support, ∀ f ∈ G.foot o, W f) then
        G.absWeight (G.configSplit.symm (a, S)) else 0) ≤
        Kc a * ∏ m ∈ S.support, ENNReal.ofReal (amark a m ^ S m / ((S m).factorial : ℝ)) := by
    intro a S
    by_cases hc : (∀ o ∈ (G.configSplit.symm (a, S)).support, ∀ f ∈ G.foot o, W f) ∧
        G.Valid (G.configSplit.symm (a, S))
    · obtain ⟨hW, hV⟩ := hc
      rw [if_pos hW]
      -- unpack
      have hcfg : G.configSplit.symm (a, S) = a.sumElim S := rfl
      rw [hcfg] at hV hW ⊢
      obtain ⟨h1, h2, h3⟩ := hV
      have ha1 : ∀ B, a B ≤ 1 := fun B => h1 B
      have hgood : G.GoodFamily W a.support := by
        refine ⟨?_, ?_⟩
        · intro B hB f hf
          exact hW (Sum.inl B) (by simpa [Finsupp.mem_support_iff] using hB) f hf
        · intro B hB B' hB' hne
          exact h2 B B' (show a B ≠ 0 from Finsupp.mem_support_iff.mp hB)
            (show a B' ≠ 0 from Finsupp.mem_support_iff.mp hB') hne
      have hKc : Kc a = ∏ B ∈ a.support, ENNReal.ofReal |G.cw B| := by
        simp only [Kc]; rw [if_pos ⟨ha1, hgood⟩]
      have hmarks : ∀ m ∈ S.support, G.MarksIn W a.support m := by
        intro m hm
        refine ⟨fun f hf => hW (Sum.inr m) (by simpa [Finsupp.mem_support_iff] using hm) f hf, ?_⟩
        intro B hB
        exact Finsupp.mem_support_iff.mpr (h3 m (show S m ≠ 0 from Finsupp.mem_support_iff.mp hm) B hB)
      have hweight : G.weight (a.sumElim S) =
          (∏ B ∈ a.support, G.cw B ^ a B) *
            ∏ m ∈ S.support, G.mw m.1 m.2 ^ S m / ((S m).factorial : ℝ) := by
        simp only [GasData.weight, if_pos (show G.Valid (a.sumElim S) from ⟨h1, h2, h3⟩)]
        rw [Finsupp.prod_sumElim]
        rfl
      have hcw : ∀ B ∈ a.support, G.cw B ^ a B = G.cw B := by
        intro B hB
        have : a B = 1 := le_antisymm (ha1 B) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hB))
        rw [this, pow_one]
      unfold GasData.absWeight
      rw [hweight, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), hKc]
      refine mul_le_mul' ?_ ?_
      · refine le_of_eq ?_
        rw [Finset.abs_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)]
        exact Finset.prod_congr rfl fun B hB => by rw [hcw B hB]
      · refine le_of_eq ?_
        rw [Finset.abs_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)]
        refine Finset.prod_congr rfl fun m hm => ?_
        have : amark a m = |G.mw m.1 m.2| := by simp only [amark, if_pos (hmarks m hm)]
        rw [this, abs_div, abs_pow, Nat.abs_cast]
    · have : (if (∀ o ∈ (G.configSplit.symm (a, S)).support, ∀ f ∈ G.foot o, W f) then
          G.absWeight (G.configSplit.symm (a, S)) else 0) = 0 := by
        by_cases hW : ∀ o ∈ (G.configSplit.symm (a, S)).support, ∀ f ∈ G.foot o, W f
        · have hV : ¬ G.Valid (G.configSplit.symm (a, S)) := fun hV => hc ⟨hW, hV⟩
          simp [hW, GasData.absWeight, GasData.weight, hV]
        · rw [if_neg hW]
      rw [this]; exact bot_le
  -- Step 3: sum over the mark part
  have hmarksum : ∀ a : G.Comp →₀ ℕ, Kc a ≠ 0 →
      ∑' S : (Σ x : G.Lab, G.Mk x) →₀ ℕ,
        ∏ m ∈ S.support, ENNReal.ofReal (amark a m ^ S m / ((S m).factorial : ℝ)) ≤
        ENNReal.ofReal (Real.exp (ρ + ∑ B ∈ a.support, e B)) := by
    intro a hKa
    have hgood : G.GoodFamily W a.support := by
      by_contra hn
      apply hKa
      simp only [Kc]
      rw [if_neg]
      intro h; exact hn h.2
    obtain ⟨hs, hle⟩ := hmark a.support hgood
    have ha0 : ∀ m, 0 ≤ amark a m := fun m => by
      simp only [amark]; split_ifs <;> simp
    refine (tsum_config_le_exp (amark a) ha0 hs).trans ?_
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle)
  -- Step 4: sum over the component part
  calc ∑' a : G.Comp →₀ ℕ, ∑' S : (Σ x : G.Lab, G.Mk x) →₀ ℕ,
        (if (∀ o ∈ (G.configSplit.symm (a, S)).support, ∀ f ∈ G.foot o, W f) then
          G.absWeight (G.configSplit.symm (a, S)) else 0)
      ≤ ∑' a : G.Comp →₀ ℕ, Kc a * ENNReal.ofReal (Real.exp (ρ + ∑ B ∈ a.support, e B)) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        calc ∑' S : (Σ x : G.Lab, G.Mk x) →₀ ℕ,
              (if (∀ o ∈ (G.configSplit.symm (a, S)).support, ∀ f ∈ G.foot o, W f) then
                G.absWeight (G.configSplit.symm (a, S)) else 0)
            ≤ ∑' S : (Σ x : G.Lab, G.Mk x) →₀ ℕ, Kc a *
                ∏ m ∈ S.support, ENNReal.ofReal (amark a m ^ S m / ((S m).factorial : ℝ)) :=
              ENNReal.tsum_le_tsum (hterm a)
          _ = Kc a * ∑' S : (Σ x : G.Lab, G.Mk x) →₀ ℕ,
                ∏ m ∈ S.support, ENNReal.ofReal (amark a m ^ S m / ((S m).factorial : ℝ)) :=
              ENNReal.tsum_mul_left
          _ ≤ Kc a * ENNReal.ofReal (Real.exp (ρ + ∑ B ∈ a.support, e B)) := by
              by_cases hK : Kc a = 0
              · simp [hK]
              · exact mul_le_mul' le_rfl (hmarksum a hK)
    _ = ∑' 𝒳 : Finset G.Comp, Kc (G.compInd 𝒳) *
          ENNReal.ofReal (Real.exp (ρ + ∑ B ∈ 𝒳, e B)) := by
        refine ((G.compInd_injective).tsum_eq (f := fun a : G.Comp →₀ ℕ =>
          Kc a * ENNReal.ofReal (Real.exp (ρ + ∑ B ∈ a.support, e B))) ?_).symm.trans ?_
        · intro a ha
          have hKa : Kc a ≠ 0 := fun h => ha (by simp [h])
          have h1 : ∀ B, a B ≤ 1 := by
            by_contra hn
            apply hKa; simp only [Kc]; rw [if_neg]; intro h; exact hn h.1
          refine ⟨a.support, ?_⟩
          ext B
          rw [compInd_apply]
          by_cases hB : B ∈ a.support
          · rw [if_pos hB]
            exact (le_antisymm (h1 B) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hB))).symm
          · rw [if_neg hB]
            exact (Finsupp.notMem_support_iff.mp hB).symm
        · refine tsum_congr fun 𝒳 => ?_
          simp only [compInd_support]
    _ ≤ ENNReal.ofReal (Real.exp ρ) * ENNReal.ofReal (Real.exp σ) := by
        -- reduce to good families
        have hK : ∀ 𝒳 : Finset G.Comp, Kc (G.compInd 𝒳) =
            if G.GoodFamily W 𝒳 then ∏ B ∈ 𝒳, ENNReal.ofReal |G.cw B| else 0 := by
          intro 𝒳
          simp only [Kc, compInd_support]
          have h1 : ∀ B, G.compInd 𝒳 B ≤ 1 := fun B => by
            rw [compInd_apply]; split_ifs <;> simp
          by_cases hg : G.GoodFamily W 𝒳
          · simp [hg, h1]
          · simp [hg]
        have hsplit : ∀ 𝒳 : Finset G.Comp, Kc (G.compInd 𝒳) *
            ENNReal.ofReal (Real.exp (ρ + ∑ B ∈ 𝒳, e B)) =
            ENNReal.ofReal (Real.exp ρ) *
              (if G.GoodFamily W 𝒳 then
                ∏ B ∈ 𝒳, (ENNReal.ofReal |G.cw B| * ENNReal.ofReal (Real.exp (e B))) else 0) := by
          intro 𝒳
          rw [hK]
          by_cases hg : G.GoodFamily W 𝒳
          · simp only [hg, if_true]
            rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_sum,
              ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), Finset.prod_mul_distrib]
            ring
          · simp [hg]
        simp_rw [hsplit]
        rw [ENNReal.tsum_mul_left]
        refine mul_le_mul' le_rfl ?_
        have hsub : ∑' 𝒳 : Finset G.Comp, (if G.GoodFamily W 𝒳 then
            ∏ B ∈ 𝒳, (ENNReal.ofReal |G.cw B| * ENNReal.ofReal (Real.exp (e B))) else 0) =
            ∑' 𝒳 : {𝒳 : Finset G.Comp // G.GoodFamily W 𝒳},
              ∏ B ∈ 𝒳.1, (ENNReal.ofReal |G.cw B| * ENNReal.ofReal (Real.exp (e B))) := by
          have h0 := tsum_subtype ({𝒳 : Finset G.Comp | G.GoodFamily W 𝒳})
            (fun 𝒳 : Finset G.Comp =>
              ∏ B ∈ 𝒳, (ENNReal.ofReal |G.cw B| * ENNReal.ofReal (Real.exp (e B))))
          refine Eq.trans ?_ h0.symm
          refine tsum_congr fun 𝒳 => ?_
          simp [Set.indicator_apply]
        rw [hsub]
        exact hcomp
    _ = ENNReal.ofReal (Real.exp (ρ + σ)) := by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

end GasData

end
end TiltedIsing.Impl.Interface.MarkedGas

/-!
## Statement

* Source: the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]; eq. (4.15) [`eq:interface-perturbed-all-sector-absolute-budget`].
* `GasData.absWeight_tsum_le G W ρ σ e he hmark hcomp`: the sum of `|weight|` over all configurations whose
  objects have footprint inside `W` is at most `exp (ρ + σ)`.  Premises: `hmark` (anchored mark bound at a
  fixed component family, discharged at the interface from the contact norm, the Möbius bound and the anchoring
  in `InterfaceMarkedGasInterface.lean`) and `hcomp` (positive history budget at the shifted temperature).
  PROVEN as an abstract theorem under these premises.
-/
