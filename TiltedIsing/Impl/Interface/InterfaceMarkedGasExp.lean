-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! # The exponential expansion of the mark gas (nonnegative case)

See the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`] (the absolute sum over the multiplicities of the labels in a finite list is a product of exponential series, equal to the
exponential of the sum of the absolute weights of the individual marks): for nonnegative weights `a`
indexed by a type `κ` with `∑ a < ∞`, the sum over finitely supported multiplicity functions `S` of
`∏ a_m^{S m}/(S m)!` is at most `exp (∑ a)` (it is equal, but only the upper bound is used).  The proof is
an exact finite computation, `∑'_{S : supp S ⊆ J} ∏_{m ∈ J} f_m (S m) = ∏_{m ∈ J} ∑'_l f_m l`
(`tsum_supported_prod`), followed by an exhaustion by finite sets `J`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface.MarkedGas

open scoped Classical ENNReal
noncomputable section

section Product

variable {κ : Type*}

/-- The finitely supported multiplicity functions with support in `J`. -/
abbrev SuppIn (J : Finset κ) : Type _ := {S : κ →₀ ℕ // S.support ⊆ J}

/-- Splitting off one coordinate. -/
def suppInInsertEquiv {J : Finset κ} {j : κ} (hj : j ∉ J) : SuppIn (insert j J) ≃ ℕ × SuppIn J where
  toFun S := (S.1 j, ⟨S.1.erase j, by
    intro m hm
    have h1 := Finsupp.support_erase (a := j) (f := S.1)
    rw [h1] at hm
    have hm' := Finset.mem_erase.mp hm
    have := S.2 hm'.2
    rcases Finset.mem_insert.mp this with h | h
    · exact absurd h hm'.1
    · exact h⟩)
  invFun p := ⟨p.2.1 + Finsupp.single j p.1, by
    intro m hm
    have := Finsupp.support_add hm
    rcases Finset.mem_union.mp this with h | h
    · exact Finset.mem_insert_of_mem (p.2.2 h)
    · have := Finsupp.support_single_subset h
      rw [Finset.mem_singleton] at this
      exact this ▸ Finset.mem_insert_self _ _⟩
  left_inv S := by
    apply Subtype.ext
    ext m
    by_cases hm : m = j
    · subst hm; simp
    · simp [Finsupp.erase_ne hm, Finsupp.single_apply, Ne.symm hm]
  right_inv p := by
    obtain ⟨l, S', hS'⟩ := p
    have hj' : S' j = 0 := Finsupp.notMem_support_iff.mp (fun h => hj (hS' h))
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp [hj']
    · ext m
      by_cases hm : m = j
      · subst hm; simp [hj']
      · simp [Finsupp.erase_ne hm, Ne.symm hm]

/-- **Exact finite product formula** for the multiplicity-function sum over a finite support window. -/
theorem tsum_supported_prod (f : κ → ℕ → ℝ≥0∞) (J : Finset κ) :
    ∑' S : SuppIn J, ∏ m ∈ J, f m (S.1 m) = ∏ m ∈ J, ∑' l, f m l := by
  induction J using Finset.induction_on with
  | empty =>
    have : Subsingleton (SuppIn (∅ : Finset κ)) := ⟨fun a b => by
      apply Subtype.ext; ext m
      have ha : a.1.support ⊆ ∅ := a.2
      have hb : b.1.support ⊆ ∅ := b.2
      have ha' := Finsupp.notMem_support_iff.mp (fun h => by simpa using ha h : m ∉ a.1.support)
      have hb' := Finsupp.notMem_support_iff.mp (fun h => by simpa using hb h : m ∉ b.1.support)
      rw [ha', hb']⟩
    have h0 : Nonempty (SuppIn (∅ : Finset κ)) := ⟨⟨0, by simp⟩⟩
    obtain ⟨x⟩ := h0
    rw [tsum_eq_single x (fun b hb => (hb (Subsingleton.elim b x)).elim)]
    simp
  | insert j J hj ih =>
    rw [← (suppInInsertEquiv hj).symm.tsum_eq]
    have hrw : ∀ p : ℕ × SuppIn J,
        ∏ m ∈ insert j J, f m (((suppInInsertEquiv hj).symm p).1 m) =
          f j p.1 * ∏ m ∈ J, f m (p.2.1 m) := by
      intro p
      rw [Finset.prod_insert hj]
      have hj' : p.2.1 j = 0 := Finsupp.notMem_support_iff.mp (fun h => hj (p.2.2 h))
      congr 1
      · simp [suppInInsertEquiv, hj']
      · refine Finset.prod_congr rfl fun m hm => ?_
        have hmj : m ≠ j := fun h => hj (h ▸ hm)
        simp [suppInInsertEquiv, Finsupp.single_apply, Ne.symm hmj]
    simp_rw [hrw]
    rw [ENNReal.tsum_prod (f := fun l (S : SuppIn J) => f j l * ∏ m ∈ J, f m (S.1 m))]
    simp_rw [ENNReal.tsum_mul_left, ih]
    rw [Finset.prod_insert hj, ENNReal.tsum_mul_right]

end Product

/-- The exponential series of a nonnegative real, as a sum in `ℝ≥0∞`. -/
theorem tsum_exp_series {a : ℝ} (ha : 0 ≤ a) :
    ∑' l : ℕ, ENNReal.ofReal (a ^ l / (l.factorial : ℝ)) = ENNReal.ofReal (Real.exp a) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) a
  rw [← Real.exp_eq_exp_ℝ] at h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity) h.summable, h.tsum_eq]

section Exp

variable {κ : Type*}

/-- **Exponential bound for the multiplicity-function sum** (the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]): the sum over finitely supported
multiplicity functions `S` of `∏ a_m^{S m}/(S m)!` is at most `exp (∑ a)` for a summable nonnegative `a`. -/
theorem tsum_config_le_exp (a : κ → ℝ) (ha : ∀ m, 0 ≤ a m) (hs : Summable a) :
    ∑' S : κ →₀ ℕ, ∏ m ∈ S.support, ENNReal.ofReal (a m ^ S m / ((S m).factorial : ℝ)) ≤
      ENNReal.ofReal (Real.exp (∑' m, a m)) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  let J : Finset κ := F.biUnion Finsupp.support
  have hF : ∀ S ∈ F, S.support ⊆ J := fun S hS => Finset.subset_biUnion_of_mem Finsupp.support hS
  have hterm : ∀ S : κ →₀ ℕ, S.support ⊆ J →
      ∏ m ∈ S.support, ENNReal.ofReal (a m ^ S m / ((S m).factorial : ℝ)) =
        ∏ m ∈ J, ENNReal.ofReal (a m ^ S m / ((S m).factorial : ℝ)) := by
    intro S hS
    refine Finset.prod_subset hS ?_
    intro m _ hm
    have : S m = 0 := Finsupp.notMem_support_iff.mp hm
    simp [this]
  calc ∑ S ∈ F, ∏ m ∈ S.support, ENNReal.ofReal (a m ^ S m / ((S m).factorial : ℝ))
      = ∑ S ∈ F, ∏ m ∈ J, ENNReal.ofReal (a m ^ S m / ((S m).factorial : ℝ)) :=
        Finset.sum_congr rfl fun S hS => hterm S (hF S hS)
    _ ≤ ∑' S : SuppIn J, ∏ m ∈ J, ENNReal.ofReal (a m ^ S.1 m / ((S.1 m).factorial : ℝ)) := by
        have hinj : Set.InjOn (fun S : κ →₀ ℕ => S) (F : Set (κ →₀ ℕ)) := Set.injOn_id _
        let F' : Finset (SuppIn J) := F.attach.image fun S => ⟨S.1, hF S.1 S.2⟩
        calc ∑ S ∈ F, ∏ m ∈ J, ENNReal.ofReal (a m ^ S m / ((S m).factorial : ℝ))
            = ∑ S ∈ F', ∏ m ∈ J, ENNReal.ofReal (a m ^ S.1 m / ((S.1 m).factorial : ℝ)) := by
              rw [Finset.sum_image (by
                intro x _ y _ hxy
                exact Subtype.ext (congrArg Subtype.val hxy |> fun h => by simpa using h))]
              rw [Finset.sum_attach F (fun S => ∏ m ∈ J, ENNReal.ofReal (a m ^ S m / ((S m).factorial : ℝ)))]
          _ ≤ _ := ENNReal.sum_le_tsum _
    _ = ∏ m ∈ J, ENNReal.ofReal (Real.exp (a m)) := by
        rw [tsum_supported_prod (fun m l => ENNReal.ofReal (a m ^ l / (l.factorial : ℝ))) J]
        exact Finset.prod_congr rfl fun m _ => tsum_exp_series (ha m)
    _ = ENNReal.ofReal (Real.exp (∑ m ∈ J, a m)) := by
        rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun m _ => (Real.exp_pos _).le)]
    _ ≤ ENNReal.ofReal (Real.exp (∑' m, a m)) := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        exact hs.sum_le_tsum J (fun m _ => ha m)

end Exp

end
end TiltedIsing.Impl.Interface.MarkedGas

/-!
## Statement

* Source: the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]: the absolute sum over the multiplicities of the labels in a finite list is a product of exponential series, equal to the
  exponential of the sum of the absolute weights of the individual marks.
* `tsum_config_le_exp (a : κ → ℝ) (ha : ∀ m, 0 ≤ a m) (hs : Summable a)`:
  `∑'_{S : κ →₀ ℕ} ∏_{m ∈ supp S} a_m^{S m}/(S m)! ≤ exp (∑' a)` in `ℝ≥0∞`.  Premises: nonnegativity and
  summability of the weights; both are discharged at the interface marks by the anchored contact norm
  (`InterfaceMarkedGasInterface.lean`).  Only the inequality is proved (the equality holds).
-/
