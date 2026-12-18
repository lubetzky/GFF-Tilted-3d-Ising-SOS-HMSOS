-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.TruncatedExpectationExternalSupport
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! # Continuous dependence of finite connected pieces on the kernels -/

public section
open Classical Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
private theorem covarianceFunctional_continuous_matrix {n : ℕ} (F : Algebra n) :
    Continuous (fun C : Matrix (Fin n) (Fin n) ℂ => gaussianCovarianceFunctional C F) := by
  have hF : F ∈ Submodule.span ℂ (gaussianColourWords n) := by
    rw [gaussianColourWords_span]
    exact Submodule.mem_top
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨⟨r,s,b,w⟩,rfl⟩ := h
    by_cases h : r = s
    · subst s
      simp only [gaussianCovarianceFunctional_colourWord]
      exact continuous_const.mul (continuous_matrix fun i j =>
        continuous_apply_apply (b i) (w j)).matrix_det
    · simp only [gaussianCovarianceFunctional_unbalanced _ _ _ h]
      exact continuous_const
  | zero => simpa only [map_zero] using (continuous_const (y := (0 : ℂ)))
  | add X Y _ _ hX hY =>
    rw [show (fun C => gaussianCovarianceFunctional C (X + Y)) =
      (fun C => gaussianCovarianceFunctional C X) + (fun C => gaussianCovarianceFunctional C Y) from
        funext fun C => (gaussianCovarianceFunctional C).map_add X Y]
    exact hX.add hY
  | smul c X _ hX =>
    rw [show (fun C => gaussianCovarianceFunctional C (c • X)) =
      c • (fun C => gaussianCovarianceFunctional C X) from funext fun C => (gaussianCovarianceFunctional C).map_smul c X]
    exact hX.const_smul c

set_option backward.isDefEq.respectTransparency false in
private theorem externalCovarianceFunctional_continuous_matrix {n d : ℕ}
    (F : GaussianExternalAlgebra n d) :
    Continuous (fun C : Matrix (Fin n) (Fin n) ℂ => externalCovarianceFunctional C F) := by
  have hF : F ∈ Submodule.span ℂ (gaussianExternalWordsOn (n := n) (d := d) Set.univ) := by
    rw [gaussianExternalWordsOn_univ_span]
    exact Submodule.mem_top
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨r,s,t,b,w,e,_,_,rfl⟩ := h
    simp only [externalCovarianceFunctional_word]
    exact (covarianceFunctional_continuous_matrix (gaussianColourWord b w)).smul continuous_const
  | zero => simpa only [map_zero] using (continuous_const (y := (0 : Algebra d)))
  | add X Y _ _ hX hY =>
    rw [show (fun C => externalCovarianceFunctional C (X + Y)) =
      (fun C => externalCovarianceFunctional C X) + (fun C => externalCovarianceFunctional C Y) from
        funext fun C => (externalCovarianceFunctional C).map_add X Y]
    exact hX.add hY
  | smul c X _ hX =>
    rw [show (fun C => externalCovarianceFunctional C (c • X)) =
      c • (fun C => externalCovarianceFunctional C X) from funext fun C => (externalCovarianceFunctional C).map_smul c X]
    exact hX.const_smul c

set_option backward.isDefEq.respectTransparency false in
/-- A finite external-valued Gaussian expectation depends continuously
on its covariance entries and its actual polynomial insertion. The
argument works across singular covariances (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_continuous_externalCovarianceFunctional {n d : ℕ} :
    Continuous (fun p : Matrix (Fin n) (Fin n) ℂ × GaussianExternalAlgebra n d =>
      externalCovarianceFunctional p.1 p.2) := by
  let B := Module.finBasis ℂ (GaussianExternalAlgebra n d)
  have h (p : Matrix (Fin n) (Fin n) ℂ × GaussianExternalAlgebra n d) :
      externalCovarianceFunctional p.1 p.2 =
        ∑ i, B.coord i p.2 • externalCovarianceFunctional p.1 (B i) := by
    conv_lhs => rw [← B.sum_repr p.2]
    simp only [map_sum, map_smul, Module.Basis.coord_apply]
  simp_rw [h]
  apply continuous_finsetSum
  intro i _
  exact ((B.coord i).continuous_of_finiteDimensional.comp continuous_snd).smul
    ((externalCovarianceFunctional_continuous_matrix (B i)).comp continuous_fst)

set_option backward.isDefEq.respectTransparency false in
private theorem continuous_externalMoment {P : Type*} [TopologicalSpace P] {n d : ℕ}
    (C : P → Matrix (Fin n) (Fin n) ℂ) (F : P → GaussianExternalAlgebra n d)
    (hC : Continuous C) (hF : Continuous F) :
    Continuous (fun p => externalCovarianceFunctional (C p) (F p)) := by
  change Continuous ((fun p : Matrix (Fin n) (Fin n) ℂ × GaussianExternalAlgebra n d =>
    externalCovarianceFunctional p.1 p.2) ∘ (fun p => (C p, F p)))
  exact (torusFirstTrees_continuous_externalCovarianceFunctional (n := n) (d := d)).comp
    (hC.prodMk hF)

set_option backward.isDefEq.respectTransparency false in
private theorem continuous_connectedBlock {n d : ℕ} {V : Type*} [LinearOrder V]
    (S : Finset V) :
    Continuous (fun p : Matrix (Fin n) (Fin n) ℂ × (V → GaussianExternalAlgebra n d) =>
      externalCovarianceFunctional p.1 ((S.sort (· ≤ ·)).map p.2).prod) := by
  let P := Matrix (Fin n) (Fin n) ℂ × (V → GaussianExternalAlgebra n d)
  let m (p : P) := ((S.sort (· ≤ ·)).map p.2).prod
  have hm : Continuous m := continuous_list_prod _ (fun i _ => (continuous_apply i).comp continuous_snd)
  exact continuous_externalMoment (n := n) (d := d) (Prod.fst : P → _) m continuous_fst hm

set_option backward.isDefEq.respectTransparency false in
/-- Each complete connected coefficient on a fixed finite chart is
continuous in the actual covariance and all its original insertions.
Thus entrywise convergence may be passed through the whole finite
connected integral before summing over planar labels. -/
theorem torusFirstTrees_continuous_connectedCoefficient {n d : ℕ} {V : Type*}
    [Fintype V] [LinearOrder V] (U : Finset (Fin (2*d))) :
    Continuous (fun p : Matrix (Fin n) (Fin n) ℂ × (V → GaussianExternalAlgebra n d) =>
      (monomialBasis d).coord U (gaussianCovarianceJointCumulant p.1 p.2)) := by
  apply ((monomialBasis d).coord U).continuous_of_finiteDimensional.comp
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  simp_rw [gaussianOccurrenceLift_jointMoment]
  apply continuous_finsetSum
  intro r _
  let g (p : Matrix (Fin n) (Fin n) ℂ × (V → GaussianExternalAlgebra n d)) :=
    ∑ f : V → Fin r, if Function.Surjective f then
      (List.ofFn fun j : Fin r => externalCovarianceFunctional p.1
        (((Finset.univ.filter fun i => f i = j).sort (· ≤ ·)).map p.2).prod).prod else 0
  suffices hg : Continuous g by
    let c := (((-1 : ℂ)^(r-1))/(r : ℂ))
    change Continuous (fun a => c • g a)
    rw [show (fun a => c • g a) = c • g from funext fun _ => rfl]
    exact hg.const_smul c
  unfold g
  apply continuous_finsetSum
  intro f _
  by_cases hf : Function.Surjective f
  · simp only [hf, ite_true, List.ofFn_eq_map]
    exact continuous_list_prod _ (fun j _ => continuous_connectedBlock
      (n := n) (d := d) (Finset.univ.filter fun i => f i = j))
  · simpa only [hf, ite_false] using (continuous_const (y := (0 : Algebra d)))

end TiltedIsing.Impl.RG
