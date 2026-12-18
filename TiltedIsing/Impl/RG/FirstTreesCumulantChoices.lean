-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesOccurrenceBlocks
public import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic

/-! # Independent fast/external choices in the actual Berezin cumulant

Theorem 5.10 [`thm:truncated_expectation_bound`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Each ordered moment–cumulant term
is multilinear in all the original occurrence vectors. The block
partition equivalence is the actual bijection of slots. Therefore
expanding a field as fast plus external gives exactly the sum over
all independent occurrence choices, without a new combinatorial factor.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

variable {V : Type*} [Fintype V] [LinearOrder V] {N n d : ℕ}

/-- Ordered product of the actual Gaussian moments of all blocks,
as a multilinear map in the full original occurrence carrier. -/
@[expose] noncomputable def firstTreeOrderedBlockMultilinear
    (C : Matrix (Fin n) (Fin n) ℂ) (a : GaussianOccurrenceFamily V N)
    {r : ℕ} (f : V → Fin r) :
    MultilinearMap ℂ (fun _ : Fin N => GeneratorSpace n × GeneratorSpace d) (Algebra d) :=
  ((MultilinearMap.mkPiAlgebraFin ℂ r (Algebra d)).compMultilinearMap
    (fun j : Fin r => (externalCovarianceFunctional C).compMultilinearMap
      (ExteriorAlgebra.ιMulti ℂ (firstTreeBlockOccurrences a f j).length).toMultilinearMap)).domDomCongr
        (firstTreeBlockPartitionEquiv a f)

/-- Evaluation of the multilinear map is the original ordered block
moment product, with the actual Gaussian functional in each block. -/
theorem firstTreeOrderedBlockMultilinear_apply
    (C : Matrix (Fin n) (Fin n) ℂ) (a : GaussianOccurrenceFamily V N)
    {r : ℕ} (f : V → Fin r)
    (v : Fin N → GeneratorSpace n × GeneratorSpace d) :
    firstTreeOrderedBlockMultilinear C a f v =
      (List.ofFn fun j : Fin r => externalCovarianceFunctional C
        ((((Finset.univ.filter (fun i => f i = j)).sort (· ≤ ·)).map (a.insertion v)).prod)).prod := by
  simp_rw [firstTreeBlockOccurrence_product]
  unfold firstTreeOrderedBlockMultilinear
  change (List.ofFn fun j : Fin r => externalCovarianceFunctional C
    (ExteriorAlgebra.ιMulti ℂ (firstTreeBlockOccurrences a f j).length
      (fun k => v (firstTreeBlockPartitionEquiv a f ⟨j,k⟩)))).prod = _
  congr 1

/-- The actual ordered-partition cumulant, represented as a
multilinear map in all original field-occurrence vectors. -/
@[expose] noncomputable def firstTreeCumulantMultilinear
    (C : Matrix (Fin n) (Fin n) ℂ) (a : GaussianOccurrenceFamily V N) :
    MultilinearMap ℂ (fun _ : Fin N => GeneratorSpace n × GeneratorSpace d) (Algebra d) :=
  ∑ r ∈ (Finset.range (Fintype.card V+1)).erase 0,
    (((-1 : ℂ)^(r-1))/(r : ℂ)) •
      ∑ f : V → Fin r, if Function.Surjective f then firstTreeOrderedBlockMultilinear C a f else 0

/-- This multilinear map is the existing normalized Berezin Gaussian
cumulant, rather than a replacement functional defined by a tree bound. -/
theorem firstTreeCumulantMultilinear_apply
    (C : Matrix (Fin n) (Fin n) ℂ) (a : GaussianOccurrenceFamily V N)
    (v : Fin N → GeneratorSpace n × GeneratorSpace d) :
    firstTreeCumulantMultilinear C a v = gaussianCovarianceJointCumulant C (a.insertion v) := by
  unfold firstTreeCumulantMultilinear gaussianCovarianceJointCumulant gaussianJointCumulant
  simp only [MultilinearMap.sum_apply, MultilinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  by_cases hs : Function.Surjective f
  · simp only [hs, ite_true]
    rw [firstTreeOrderedBlockMultilinear_apply]
    simp_rw [gaussianOccurrenceLift_jointMoment]
  · simp [hs]

/-- Exact all-slot fast/external expansion of the actual connected
Gaussian Berezin operation. Every slot chooses once, so no vertex
degree or input-order factor is introduced. -/
theorem firstTreeCumulant_expand_choices
    (C : Matrix (Fin n) (Fin n) ℂ) (a : GaussianOccurrenceFamily V N)
    (fast external : Fin N → GeneratorSpace n × GeneratorSpace d) :
    gaussianCovarianceJointCumulant C (a.insertion (fast+external)) =
      ∑ S : Finset (Fin N),
        gaussianCovarianceJointCumulant C (a.insertion (S.piecewise fast external)) := by
  rw [← firstTreeCumulantMultilinear_apply, MultilinearMap.map_add_univ]
  apply Finset.sum_congr rfl
  intro S hS
  exact firstTreeCumulantMultilinear_apply C a _

end TiltedIsing.Impl.RG
