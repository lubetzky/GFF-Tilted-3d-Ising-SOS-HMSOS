-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVFormalLog
import TiltedIsing.Impl.RG.ReferenceUVGaussianPartitionSeries
import Mathlib.Tactic

/-! # Exact label splitting in the trace–product derivative -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- At square-free order the formal product chooses one subset of
the unmarked labels for the first factor. The second factor receives
its complement, with no multiplicities at the labeled level. -/
theorem referenceUV_labelAntidiagonal_sum_eq_powerset
    {V A : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid A]
    (S : Finset V) (F : Finset V → Finset V → A) :
    (∑ a ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
      F a.1.support a.2.support) =
      ∑ U ∈ S.powerset, F U (S \ U) := by
  classical
  let K := Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S)
  have hsum (a : (V →₀ ℕ) × (V →₀ ℕ)) (ha : a ∈ K) : a.1+a.2 = referenceUV_labelIndex S := by
    simpa only [K, Finset.mem_antidiagonal] using ha
  have hs (a : (V →₀ ℕ) × (V →₀ ℕ)) (ha : a ∈ K) : a.1.support ⊆ S := by
    intro v hv
    have he := congrArg (fun f : V →₀ ℕ => f v) (hsum a ha)
    by_contra hn
    simp only [Finsupp.add_apply, referenceUV_labelIndex_apply, ite_eq_right hn] at he
    exact (Finsupp.mem_support_iff.mp hv) (by omega)
  have ht (a : (V →₀ ℕ) × (V →₀ ℕ)) (ha : a ∈ K) : a.2.support = S \ a.1.support := by
    ext v
    have he := congrArg (fun f : V →₀ ℕ => f v) (hsum a ha)
    change a.1 v + a.2 v = referenceUV_labelIndex S v at he
    rw [referenceUV_labelIndex_apply] at he
    by_cases h : v ∈ S
    · rw [if_pos h] at he
      simp only [Finset.mem_sdiff, h, true_and, Finsupp.mem_support_iff, not_not]
      omega
    · rw [if_neg h] at he
      have hz : a.2 v = 0 := by omega
      simp [h, Finsupp.mem_support_iff, hz]
  have hform (a : (V →₀ ℕ) × (V →₀ ℕ)) (ha : a ∈ K) :
      a = (referenceUV_labelIndex a.1.support, referenceUV_labelIndex a.2.support) := by
    have hc (v : V) := congrArg (fun f : V →₀ ℕ => f v) (hsum a ha)
    apply Prod.ext
    · symm
      apply referenceUV_labelIndex_support_of_le
      intro v
      have he := hc v
      simp only [Finsupp.add_apply, referenceUV_labelIndex_apply] at he ⊢
      split_ifs at he <;> simp <;> omega
    · symm
      apply referenceUV_labelIndex_support_of_le
      intro v
      have he := hc v
      simp only [Finsupp.add_apply, referenceUV_labelIndex_apply] at he ⊢
      split_ifs at he <;> simp <;> omega
  change (∑ a ∈ K, F a.1.support a.2.support) = _
  apply Finset.sum_bij (fun a _ => a.1.support)
  · intro a ha
    exact Finset.mem_powerset.mpr (hs a ha)
  · intro a ha b hb h
    have h₂ : a.2.support = b.2.support := by rw [ht a ha, ht b hb, h]
    rw [hform a ha, hform b hb, h, h₂]
  · intro U hU
    have hU' := Finset.mem_powerset.mp hU
    let a := (referenceUV_labelIndex U, referenceUV_labelIndex (S \ U))
    have ha : a ∈ K := by
      change a ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S)
      rw [Finset.mem_antidiagonal]
      ext v
      simp only [a, Finsupp.add_apply, referenceUV_labelIndex_apply, Finset.mem_sdiff]
      by_cases h : v ∈ U
      · simp [h, hU' h]
      · by_cases h' : v ∈ S <;> simp [h,h']
    exact ⟨a, ha, referenceUV_labelIndex_support U⟩
  · intro a ha
    rw [ht a ha]

end TiltedIsing.Impl.RG
