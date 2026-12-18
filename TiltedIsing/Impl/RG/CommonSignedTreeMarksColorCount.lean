-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalIndex
public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import Mathlib.Tactic

/-! # Counting canonical field and vacuum selections at fixed complete degrees -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped Classical BigOperators

/-- The retained counts are recoverable from the subsets. They carry no
additional multiplicity when the complete degrees are held fixed. -/
theorem correctionSelectionData_injective {r : ℕ} (f : Fin r → ℕ) :
    Function.Injective (fun d : Σ e, JetKernelOneStepSelections f e =>
      fun i => (d.2 i).val) := by
  rintro ⟨e, S⟩ ⟨e', S'⟩ h
  have hd : e = e' := funext fun i =>
    (S i).property.symm.trans ((congrArg Finset.card (congrFun h i)).trans (S' i).property)
  subst e'
  exact congrArg (Sigma.mk e) (funext fun i => Subtype.ext (congrFun h i))

/-- Counting a field sector at fixed degrees costs at most two Boolean
choices per complete occurrence, one for retention and one for color. -/
theorem correctionFieldColor_card_le {r : ℕ} (d : Fin r → ℕ)
    (I : Type*) [Fintype I] (u : I → JetKernelOneStepColorDatum r)
    (hu : Function.Injective u) (hd : ∀ i, (u i).degree = d) :
    Fintype.card I ≤ ∏ i, 4 ^ (d i + 2) := by
  let S (i : I) : (j : Fin r) → Finset (Fin (d j + 2)) :=
    (hd i) ▸ (fun j => ((u i).selection j).val)
  let C (i : I) : (j : Fin r) → Fin (d j + 2) → Bool :=
    (hd i) ▸ (u i).color
  have H (v v' : JetKernelOneStepColorDatum r) (hv : v.degree = d) (hv' : v'.degree = d)
      (hS : (hv ▸ (fun j => (v.selection j).val) : (j : Fin r) → Finset (Fin (d j+2))) =
        (hv' ▸ (fun j => (v'.selection j).val)))
      (hC : (hv ▸ v.color : (j : Fin r) → Fin (d j+2) → Bool) = (hv' ▸ v'.color)) :
      v = v' := by
    rcases v with ⟨hr, D, e, A, color, hbalance, hn, he⟩
    rcases v' with ⟨hr', D', e', A', color', hbalance', hn', he'⟩
    cases hv
    cases hv'
    dsimp only at hS hC
    have h := @correctionSelectionData_injective r _ ⟨e, A⟩ ⟨e', A'⟩ hS
    have he' : e = e' := congrArg Sigma.fst h
    subst e'
    have hA : A = A' := funext fun j => Subtype.ext (congrFun hS j)
    subst A'
    subst color'
    rfl
  have hi : Function.Injective (fun i => (S i, C i)) :=
    fun i j h => hu (H _ _ (hd i) (hd j) (congrArg Prod.fst h) (congrArg Prod.snd h))
  refine (Fintype.card_le_of_injective _ hi).trans_eq ?_
  rw [Fintype.card_prod]
  simp only [Fintype.card_pi, Fintype.card_finset, Fintype.card_fin,
    Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← mul_pow]; norm_num

end TiltedIsing.Impl.RG.P188
