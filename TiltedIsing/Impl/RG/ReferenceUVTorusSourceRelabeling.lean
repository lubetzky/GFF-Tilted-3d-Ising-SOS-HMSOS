-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedLog
import Mathlib.Tactic

/-! # Source relabeling of the full-label torus logarithm -/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- Reindex the finite ordered-block cumulant when the insertions
commute. The number of blocks and every block multiplicity are preserved. -/
theorem referenceUV_gaussianCovarianceJointCumulant_equiv
    {n d : ℕ} {V U : Type*} [Fintype V] [LinearOrder V] [Fintype U] [LinearOrder U]
    (C : Matrix (Fin n) (Fin n) ℂ) (X : U → GaussianExternalAlgebra n d)
    (hX : ∀ i j, Commute (X i) (X j)) (e : V ≃ U) :
    gaussianCovarianceJointCumulant C (X ∘ e) = gaussianCovarianceJointCumulant C X := by
  classical
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  simp_rw [gaussianOccurrenceLift_jointMoment]
  rw [Fintype.card_congr e]
  refine Finset.sum_congr rfl fun s _ => congrArg (fun z : Algebra d => _ • z) ?_
  apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin s)))
  intro a
  change (if Function.Surjective a then _ else 0) =
    (if Function.Surjective (a ∘ e.symm) then _ else 0)
  have hs : Function.Surjective (a ∘ e.symm) ↔ Function.Surjective a :=
    ⟨fun h => Function.Surjective.of_comp h, fun h => h.comp e.symm.surjective⟩
  by_cases ha : Function.Surjective a
  · rw [ite_eq_left ha, ite_eq_left (hs.mpr ha)]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext j
    apply congrArg (externalCovarianceFunctional C)
    let A := Finset.univ.filter fun i => a i = j
    let B := Finset.univ.filter fun i => a (e.symm i) = j
    change ((A.sort (· ≤ ·)).map (X ∘ e)).prod = ((B.sort (· ≤ ·)).map X).prod
    rw [← List.map_map]
    have hp : ((A.sort (· ≤ ·)).map e).Perm (B.sort (· ≤ ·)) := by
      apply (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).map e.injective)
        (Finset.sort_nodup _ _)).mpr
      intro i
      simp [A, B, List.mem_map, ← e.eq_symm_apply]
    apply (hp.map X).prod_eq'
    apply List.pairwise_iff_get.mpr
    intro i j _
    obtain ⟨a, _, ha⟩ := List.mem_map.mp (List.get_mem (l := List.map X _) i)
    obtain ⟨b, _, hb⟩ := List.mem_map.mp (List.get_mem (l := List.map X _) j)
    rw [← ha, ← hb]
    exact hX a b
  · rw [ite_eq_right ha, ite_eq_right (fun h => ha (hs.mp h))]

/-- Permuting a common label set preserves the cumulant of commuting insertions. -/
theorem referenceUV_gaussianCovarianceJointCumulant_permute
    {n d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (C : Matrix (Fin n) (Fin n) ℂ) (X : V → GaussianExternalAlgebra n d)
    (hX : ∀ i j, Commute (X i) (X j)) (e : Equiv.Perm V) :
    gaussianCovarianceJointCumulant C (X ∘ e) = gaussianCovarianceJointCumulant C X :=
  referenceUV_gaussianCovarianceJointCumulant_equiv C X hX e

/-- Relabeling the independently tested source insertions leaves the
full-label formal coefficient of the actual torus log unchanged. -/
theorem referenceUV_torusFormalLog_fullLabel_permute_sources
    {r q d : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h N : ℤ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (t : Equiv.Perm (Fin q))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) =>
      Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL M v χ φ i z ∂μ i
    let X' := fun i =>
      ∫ z, referenceUV_bareSpatialVertex L hL M v (χ ∘ t.symm) (φ ∘ t.symm) i z ∂μ i
    let hv₁ := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL M v hv χ φ hφ
    let hv₂ := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL M v hv
      (χ ∘ t.symm) (φ ∘ t.symm) (fun i => hφ (t.symm i))
    let a := referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q)))
    coeff a (referenceUV_formalSourceLog
      (referenceUV_torusPartitionSeries L hL h N M P X' (fun i => (hv₂ i).2))) =
      coeff a (referenceUV_formalSourceLog
        (referenceUV_torusPartitionSeries L hL h N M P X (fun i => (hv₁ i).2))) := by
  intro m μ X X' hv₁ hv₂ a
  let b := finSumFinEquiv (m := r) (n := q)
  let e := b.symm.trans (((Equiv.refl (Fin r)).sumCongr t.symm).trans b)
  let G (χ' : Fin q → Bool) (φ' : Fin q → ℝ × ℝ → ℂ) (j : Fin r ⊕ Fin q) :=
    ∫ z : referenceUV_bareVertexSites j → ℝ × ℝ,
      referenceUV_bareSpatialVertexWeight L v φ' j z •
        referenceUV_bareSpatialDensityWord L hL M χ' j z ∂(Measure.pi fun _ => m)
  have h : X' = X ∘ e := by
    funext i
    obtain ⟨j, rfl⟩ := b.surjective i
    change G (χ ∘ t.symm) (φ ∘ t.symm) (b.symm (b j)) =
      G χ φ (b.symm (e (b j)))
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply]
    cases j <;> rfl
  apply Subtype.ext
  simp only [a, referenceUV_torusFormalSourceLog_fullLabel_eq_cumulant, h]
  exact referenceUV_gaussianCovarianceJointCumulant_permute _
    (fun i => referenceUV_externalSubstitution P (X i))
    (fun i j => ((hv₁ i).2.commute (X j)).map (referenceUV_externalSubstitution P)) e

end TiltedIsing.Impl.RG
