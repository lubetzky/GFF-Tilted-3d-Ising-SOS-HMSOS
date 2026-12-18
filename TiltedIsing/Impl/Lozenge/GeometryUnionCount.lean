-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPatternTranslate

/-!
# Combining support and matching budgets

§3.1.2 [`sec:fattening`] multiplies the rooted support-code count by the fixed-support
matching-fiber count. The budgets are checked on the decoded supports themselves.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- Decode the seven actual triangle supports from a rooted code, §3.1.2 [`sec:fattening`]. -/
def sixUnionCodeSupports {n : ℕ+} {M K : ℕ} (code : supportAnimalCodeFamily n M K)
    (i : Fin 7) : Finset HexVertex := (code.2.2 i).val

/-- Support codes with the source candidate and remainder budgets,
§3.1.2 [`sec:fattening`]. These restrictions only reduce the support count. -/
def SixUnionBudgetedSupportCodes (n : ℕ+) (M K s : ℕ) (δ : ℝ) :=
  {code : supportAnimalCodeFamily n M K //
    (∑ i : Fin 6, blackVertexCount (sixUnionCodeSupports code i.castSucc)) ≤ 6 * s ∧
    (blackVertexCount (sixUnionCodeSupports code 6) : ℝ) ≤ δ * s}

noncomputable instance sixUnionBudgetedSupportCodesFintype
    (n : ℕ+) (M K s : ℕ) (δ : ℝ) :
    Fintype (SixUnionBudgetedSupportCodes n M K s δ) := by
  classical
  unfold SixUnionBudgetedSupportCodes supportAnimalCodeFamily
  infer_instance

/-- Rooted support data, six orientation choices, and the actual union matching
fiber on those decoded supports, §3.1.2 [`sec:fattening`]. -/
def SixUnionCombinedCodes (n : ℕ+) (M K s : ℕ) (δ κ : ℝ) :=
  Σ code : SixUnionBudgetedSupportCodes n M K s δ,
    Σ o : Fin 6 → Fin 3,
      SixUnionPatternFiber (fun i => sixUnionCodeSupports code.val i.castSucc)
        (sixUnionCodeSupports code.val 6) o ⌊κ * s⌋₊

noncomputable instance sixUnionCombinedCodesFintype
    (n : ℕ+) (M K s : ℕ) (δ κ : ℝ) :
    Fintype (SixUnionCombinedCodes n M K s δ κ) := by
  classical
  unfold SixUnionCombinedCodes
  infer_instance

/-- The support and matching counts multiply, including the 3⁶ orientation choices,
§3.1.2 [`sec:fattening`]. The result counts actual unions in each decoded support fiber. -/
theorem sixUnionCombinedCodes_card_le (n : ℕ+) (M K s : ℕ) {δ κ : ℝ}
    (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (hκone : κ ≤ 1) :
    (Nat.card (SixUnionCombinedCodes n M K s δ κ) : ℝ) ≤
      (Nat.card (supportAnimalCodeFamily n M K) : ℝ) * 729 *
        Real.exp (10 * (δ + sixUnionEntropy κ) * (s : ℝ)) := by
  classical
  have hf (code : SixUnionBudgetedSupportCodes n M K s δ) (o : Fin 6 → Fin 3) :
      (Nat.card (SixUnionPatternFiber (fun i => sixUnionCodeSupports code.val i.castSucc)
        (sixUnionCodeSupports code.val 6) o ⌊κ * s⌋₊) : ℝ) ≤
      Real.exp (10 * (δ + sixUnionEntropy κ) * (s : ℝ)) := by
    have hc := Nat.card_le_card_of_injective _ (sixUnionPatternFiberCode_injective
      (fun i => sixUnionCodeSupports code.val i.castSucc)
      (sixUnionCodeSupports code.val 6) o ⌊κ * s⌋₊)
    have hcR : (Nat.card (SixUnionPatternFiber (fun i => sixUnionCodeSupports code.val i.castSucc)
        (sixUnionCodeSupports code.val 6) o ⌊κ * s⌋₊) : ℝ) ≤
        Nat.card (SixUnionFixedSupportMatchings (fun i => sixUnionCodeSupports code.val i.castSucc)
          (sixUnionCodeSupports code.val 6) o ⌊κ * s⌋₊) := by exact_mod_cast hc
    have hbin := sixUnionFixedSupportMatchings_card_le
      (fun i => sixUnionCodeSupports code.val i.castSucc)
      (sixUnionCodeSupports code.val 6) o s ⌊κ * s⌋₊ code.property.1
    have hcut : κ / 6 * ((6 * s : ℕ) : ℝ) = κ * s := by push_cast; ring
    have hbinR : (Nat.card (SixUnionFixedSupportMatchings
        (fun i => sixUnionCodeSupports code.val i.castSucc)
        (sixUnionCodeSupports code.val 6) o ⌊κ * s⌋₊) : ℝ) ≤
        (3 : ℝ) ^ blackVertexCount (sixUnionCodeSupports code.val 6) *
          TiltedIsing.Impl.binomialSum (κ / 6) (6 * s) := by
      unfold TiltedIsing.Impl.binomialSum
      rw [hcut]
      exact_mod_cast hbin
    exact hcR.trans (hbinR.trans
      (sixUnion_matchingBudget_bound s _ hδ hκ hκone code.property.2))
  have hsupport := Nat.card_le_card_of_injective
    (fun code : SixUnionBudgetedSupportCodes n M K s δ => code.val) Subtype.val_injective
  have hsupportR : (Nat.card (SixUnionBudgetedSupportCodes n M K s δ) : ℝ) ≤
      Nat.card (supportAnimalCodeFamily n M K) := by exact_mod_cast hsupport
  calc
    _ = ∑ code : SixUnionBudgetedSupportCodes n M K s δ,
        ∑ o : Fin 6 → Fin 3,
          (Nat.card (SixUnionPatternFiber (fun i => sixUnionCodeSupports code.val i.castSucc)
            (sixUnionCodeSupports code.val 6) o ⌊κ * s⌋₊) : ℝ) := by
      simp only [SixUnionCombinedCodes, Nat.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _code : SixUnionBudgetedSupportCodes n M K s δ,
        ∑ _o : Fin 6 → Fin 3, Real.exp (10 * (δ + sixUnionEntropy κ) * (s : ℝ)) := by
      exact Finset.sum_le_sum fun code _ => Finset.sum_le_sum fun o _ => hf code o
    _ = (Nat.card (SixUnionBudgetedSupportCodes n M K s δ) : ℝ) * 729 *
        Real.exp (10 * (δ + sixUnionEntropy κ) * (s : ℝ)) := by
      simp [Nat.card_eq_fintype_card, mul_assoc]
    _ ≤ _ := by gcongr

end TiltedIsing.Impl.Lozenge
