-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelLawIdentification
import Mathlib.Tactic

/-! # Total variation of a finite mixture against a decorated law

The abstract measure-theoretic core of `prop:ising-joint-cutoff#joint-window`
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). A law on (rooted interface, spin window) that is a
finite mixture `∑ᵢ cᵢ (δ_{r i} ⊗ Qᵢ)` is compared with the decorated law `q ⊗ κ`: its `ℓ¹`
distance is at most the `ℓ¹` distance of the root marginals plus the `c`-average of the
window distances `TV(Qᵢ, κ (r i))`.
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open MeasureTheory TiltedIsing.Impl
open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- The singleton masses of a probability law on a countable space sum to one. -/
theorem jointMixture_real_hasSum {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    HasSum (fun a => μ.real {a}) 1 := by
  have h := ENNReal.hasSum_toReal μ.toPMF.tsum_coe_ne_top
  rw [← ENNReal.tsum_toReal_eq (fun a => μ.toPMF.apply_ne_top a), μ.toPMF.tsum_coe] at h
  simpa [Measure.real, Measure.toPMF_apply] using h

/-- **Mixture versus decorated law.**  Let `μ` and `ν` be probability laws on `α × β`, with `α`
countable and `β` finite. Suppose `μ{(J,w)} = ∑ᵢ [r i = J] cᵢ Qᵢ{w}` for a finite family of
nonnegative weights and probability laws `Qᵢ` on `β`, and `ν{(J,w)} = q{J} κ_J{w}` for a
probability law `q` on `α` and probability laws `κ_J`. Then the `ℓ¹` distance of `μ` and `ν` is at
most the `ℓ¹` distance of the root weights `p J = ∑ᵢ [r i = J] cᵢ` from `q`, plus the
`c`-average of `TV(Qᵢ, κ_{r i})`. -/
theorem jointLimitTV_mixture_le
    {α β ι : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype ι]
    (r : ι → α) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (Q : ι → Measure β)
    [∀ i, IsProbabilityMeasure (Q i)] (q : Measure α) [IsProbabilityMeasure q]
    (κ : α → Measure β) [∀ J, IsProbabilityMeasure (κ J)]
    (μ ν : Measure (α × β)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ J w, μ.real {(J, w)} = ∑ i, if r i = J then c i * (Q i).real {w} else 0)
    (hν : ∀ J w, ν.real {(J, w)} = q.real {J} * (κ J).real {w}) :
    jointLimitTV μ ν ≤
      (∑' J, |(∑ i, if r i = J then c i else 0) - q.real {J}|) +
        ∑ i, c i * jointLimitTV (Q i) (κ (r i)) := by
  let p : α → ℝ := fun J => ∑ i, if r i = J then c i else 0
  let T : ι → ℝ := fun i => jointLimitTV (Q i) (κ (r i))
  have hκsum (J : α) : ∑ w, (κ J).real {w} = 1 := by
    simp
  have hp_nonneg (J : α) : 0 ≤ p J :=
    Finset.sum_nonneg (fun i _ => by split_ifs <;> simp [hc i])
  -- the fiber sum bound
  have hfiber (J : α) : ∑ w, |μ.real {(J, w)} - ν.real {(J, w)}| ≤
      (∑ i, if r i = J then c i * T i else 0) + |p J - q.real {J}| := by
    have hpt (w : β) : |μ.real {(J, w)} - ν.real {(J, w)}| ≤
        (∑ i, if r i = J then c i * |(Q i).real {w} - (κ J).real {w}| else 0) +
          |p J - q.real {J}| * (κ J).real {w} := by
      have hdecomp : μ.real {(J, w)} - ν.real {(J, w)} =
          (∑ i, if r i = J then c i * ((Q i).real {w} - (κ J).real {w}) else 0) +
            (p J - q.real {J}) * (κ J).real {w} := by
        rw [hμ, hν]
        simp only [p, mul_sub, sub_mul, Finset.sum_mul]
        have : ∀ i, (if r i = J then c i * (κ J).real {w} else 0) =
            (if r i = J then c i else 0) * (κ J).real {w} := by
          intro i; split_ifs <;> simp
        have h2 : ∑ i, (if r i = J then c i * (Q i).real {w} - c i * (κ J).real {w} else 0) =
            (∑ i, if r i = J then c i * (Q i).real {w} else 0) -
              ∑ i, if r i = J then c i * (κ J).real {w} else 0 := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          split_ifs <;> simp
        rw [h2]
        simp only [this]
        ring
      rw [hdecomp]
      refine (abs_add_le _ _).trans ?_
      refine add_le_add ?_ ?_
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro i _
        by_cases h : r i = J
        · simp only [h, ite_true, abs_mul, abs_of_nonneg (hc i)]
          exact le_rfl
        · simp [h]
      · rw [abs_mul, abs_of_nonneg (measureReal_nonneg : 0 ≤ (κ J).real {w})]
    calc
      ∑ w, |μ.real {(J, w)} - ν.real {(J, w)}|
          ≤ ∑ w, ((∑ i, if r i = J then c i * |(Q i).real {w} - (κ J).real {w}| else 0) +
              |p J - q.real {J}| * (κ J).real {w}) := Finset.sum_le_sum (fun w _ => hpt w)
      _ = (∑ i, if r i = J then c i * ∑ w, |(Q i).real {w} - (κ J).real {w}| else 0) +
            |p J - q.real {J}| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hκsum, mul_one, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : r i = J
        · simp [h, Finset.mul_sum]
        · simp [h]
      _ = (∑ i, if r i = J then c i * T i else 0) + |p J - q.real {J}| := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : r i = J
        · subst h
          simp only [ite_true, T, jointLimitTV, tsum_fintype]
        · simp [h]
  have hsumf : Summable (fun a : α × β => |μ.real {a} - ν.real {a}|) :=
    ((jointMixture_real_hasSum μ).summable.sub
      (jointMixture_real_hasSum ν).summable).abs
  have hTV : jointLimitTV μ ν = ∑' J, ∑ w, |μ.real {(J, w)} - ν.real {(J, w)}| := by
    unfold jointLimitTV
    rw [hsumf.tsum_prod]
    congr 1
    ext J
    rw [tsum_fintype]
  have hg1 : Summable (fun J : α => ∑ i, if r i = J then c i * T i else 0) := by
    apply summable_of_ne_finset_zero (s := Finset.univ.image r)
    intro J hJ
    apply Finset.sum_eq_zero
    intro i _
    have : r i ≠ J := fun h => hJ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
    simp [this]
  have hp_summable : Summable p := by
    apply summable_of_ne_finset_zero (s := Finset.univ.image r)
    intro J hJ
    apply Finset.sum_eq_zero
    intro i _
    have : r i ≠ J := fun h => hJ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
    simp [this]
  have hg2 : Summable (fun J : α => |p J - q.real {J}|) :=
    (hp_summable.sub (jointMixture_real_hasSum q).summable).abs
  have hfs : Summable (fun J : α => ∑ w, |μ.real {(J, w)} - ν.real {(J, w)}|) :=
    Summable.of_nonneg_of_le
      (fun J => Finset.sum_nonneg (fun w _ => abs_nonneg _)) hfiber (hg1.add hg2)
  have hsum1 : ∑' J : α, (∑ i, if r i = J then c i * T i else 0) = ∑ i, c i * T i := by
    rw [Summable.tsum_finsetSum (fun i _ => by
      apply summable_of_ne_finset_zero (s := {r i})
      intro J hJ
      have : r i ≠ J := fun h => hJ (by simp [h])
      simp [this])]
    apply Finset.sum_congr rfl
    intro i _
    simp [eq_comm]
  rw [hTV]
  calc
    ∑' J, ∑ w, |μ.real {(J, w)} - ν.real {(J, w)}|
        ≤ ∑' J, ((∑ i, if r i = J then c i * T i else 0) + |p J - q.real {J}|) :=
      hfs.tsum_le_tsum hfiber (hg1.add hg2)
    _ = (∑ i, c i * T i) + ∑' J, |p J - q.real {J}| := by
      rw [hg1.tsum_add hg2, hsum1]
    _ = _ := by ring

end TiltedIsing.Impl.Ising

end
