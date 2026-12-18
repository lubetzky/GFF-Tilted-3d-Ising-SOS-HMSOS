-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepConservation
import Mathlib.Tactic

/-!
# Abstract local endpoint self-contractions
 The local input has degrees at most four;
its quartic part has zero jets and conserves each flavor's color charge.
A contracted nonconstant output therefore has degree two, zero jets,
on-site support and the same charge conservation. Choosing the charge
as the pair of flavor color charges identifies the same-flavor quadratic
sector. The constant output is excluded by `hn` and may be kept separately.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A single complete input word uses every occurrence exactly once. -/
theorem jetKernelOneStep_single_word_length {N : ℕ}
    (a : GaussianOccurrenceFamily (Fin 1) N) : (a.words 0).length = N := by
  have h := a.partition.length_eq
  simpa [Fin.sort_univ, List.finRange] using h

/-- The input is on site (`hsite`), has maximum degree
four (`hdegree`), has only allowed zero-jet labels in degree four (`hjets`),
and conserves the per-flavor charge (`hcharge`). Covariance pairs cancel
that charge (`hg`). `hq` selects genuine contractions; `hn` excludes the
constant output. The conclusion supplies the full abstract local-sector
support, including exact zero-jet and charge restrictions, for the actual
signed contraction. No local-output property is a hypothesis. -/
theorem jetKernelOneStep_self_local_of_sector_support
    {L X D : Type*} [AddCommGroup D] {q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin 1) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ) (charge : L → D)
    (hg : ∀ l m, g l m ≠ 0 → charge l.1 + charge m.1 = 0)
    (K : (i : Fin 1) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (P : L → Prop) (hq : 1 ≤ q) (hn : 2 ≤ n)
    (hsite : JetKernelOneStepOnSite (K 0))
    (hdegree : ∀ α x, K 0 α x ≠ 0 → (a.words 0).length ≤ 4)
    (hjets : (a.words 0).length = 4 → ∀ α x, K 0 α x ≠ 0 → ∀ j, P (α j))
    (hcharge : ∀ α x, K 0 α x ≠ 0 → ∑ j, charge (α j) = 0) :
    JetKernelOneStepOnSite (jetKernelOneStepContraction a g K) ∧
    ∀ α x, jetKernelOneStepContraction a g K α x ≠ 0 →
      n = 2 ∧ (∀ j, P (α j)) ∧ ∑ j, charge (α j) = 0 := by
  refine ⟨jetKernelOneStepContraction_onSite a g K hsite, ?_⟩
  intro α x hout
  have hlen := jetKernelOneStep_single_word_length a
  have hfour : (a.words 0).length = 4 := by
    by_contra hbad
    have hz (β : Fin (a.words 0).length → L)
        (y : Fin (a.words 0).length → X) : K 0 β y = 0 := by
      by_contra hh
      have hd := hdegree β y hh
      omega
    apply hout
    unfold jetKernelOneStepContraction
    simp only [jetKernelOneStepInputProduct, Fin.prod_univ_one, hz, zero_mul, tsum_zero]
  refine ⟨by omega, ?_, ?_⟩
  · intro j
    by_contra hj
    apply hout
    apply jetKernelOneStepContraction_label_support a g K P _ α x j hj
    intro i β y hβ
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    by_contra hh
    obtain ⟨j, hj⟩ := hβ
    exact hj (hjets hfour β y hh j)
  · by_contra hc
    apply hout
    apply jetKernelOneStepContraction_charge_support a heven g charge hg K _ α x hc
    intro i β y hh
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hcharge β y hh

/-- Each flavor has its own black-minus-white charge. The jet label
is invisible to this charge. -/
@[expose] def jetKernelOneStepFlavorCharge {L F : Type*} [DecidableEq F]
    (flavor : L → F) (black : L → Bool) (l : L) : F → ℤ :=
  fun f => if flavor l = f then (if black l then 1 else -1) else 0

/-- Two legs with vanishing flavor charges have the same flavor and
opposite colors. This is the abstract label classification needed after
the signed local self-contraction theorem, not a postulated locality law. -/
theorem jetKernelOneStep_quadratic_flavor_charge
    {L F : Type*} [DecidableEq F] (flavor : L → F) (black : L → Bool)
    (α : Fin 2 → L)
    (h : ∑ i, jetKernelOneStepFlavorCharge flavor black (α i) = 0) :
    flavor (α 0) = flavor (α 1) ∧ black (α 0) ≠ black (α 1) := by
  have hh := congrFun h (flavor (α 0))
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.zero_apply] at hh
  by_cases hf : flavor (α 0) = flavor (α 1)
  · refine ⟨hf, ?_⟩
    cases h0 : black (α 0) <;> cases h1 : black (α 1) <;>
      simp_all [jetKernelOneStepFlavorCharge]
  · have hf' := Ne.symm hf
    cases h0 : black (α 0) <;> simp_all [jetKernelOneStepFlavorCharge]

end TiltedIsing.Impl.RG
