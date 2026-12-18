-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorMaskedGaussianUV
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorExteriorWindow
import Mathlib.Tactic

/-! # Independent finite UV logarithm with its residual quadratic -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- Collect the degrees actually emitted by the retained UV histories
and the residual quadratic. The set is determined by the cutoff. -/
@[expose] noncomputable def UVQuotientCutoff.emittedDegrees
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (F : UVQuotientCutoff T E) (G : CoefficientRgSampledPhysicalGrid T) : Finset ℕ :=
  insert 2 (F.orders.biUnion fun k =>
    Finset.univ.image fun b : UVQuotientPointwiseAddress G F.inputs k =>
      physicalT3OuterEmittedDegree b.1.val)

/-- The residual term already has the incoming field normalization.
The raw factor of two from its diagonal table cancels its exterior
factorial when the sites are collected. -/
theorem preparedDiagonalExterior_eq_bilinear_of_mem
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (degrees : Finset ℕ) (h2 : 2 ∈ degrees)
    (D₀ : Fin G.modes → ℂ) :
    quotientExteriorEvaluation G A degrees (preparedDiagonalSiteCoefficient G D₀ []) =
      bilinearForm G.modes (Matrix.diagonal D₀) := by
  let W (u : Fin 2 → JetLeg × Q[T]) :=
    ExteriorAlgebra.ιMulti ℂ 2 (physicalT3SiteGenerator G A ∘ u)
  let K := preparedDiagonalSiteCoefficient G D₀ []
  have hK (v : QuotientWord T) (hv : v.1 ≠ 2) : K v = 0 := by
    have hne (j : Fin G.modes) (x : Fin 2 → Q[T]) :
        (⟨2, physicalT3KineticSiteWord G j j x⟩ : QuotientWord T) ≠ v :=
      fun h => hv (congrArg Sigma.fst h).symm
    simp [K, preparedDiagonalSiteCoefficient, hne]
  rw [exteriorEvaluation_eq_degree G A degrees _ 2 hK, ite_eq_left h2]
  have hsum : (∑ u, K ⟨2, u⟩ • W u) =
      ∑ j : Fin G.modes, ∑ x : Fin 2 → Q[T],
        preparedDiagonalSiteWeight G D₀ j x • W (physicalT3KineticSiteWord G j j x) := by
    simp only [K, preparedDiagonalSiteCoefficient, ite_true, Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    let q := physicalT3KineticSiteWord G j j x
    rw [Finset.sum_eq_single q]
    · simp [q]
    · intro u _ hu
      rw [ite_eq_right (fun h => hu (Sigma.mk.inj_iff.mp h.symm).2.eq), zero_smul]
    · simp
  change (((2 : ℕ).factorial : ℂ)⁻¹) • (∑ u, K ⟨2, u⟩ • W u) = _
  rw [hsum, physicalT3Kinetic_eq_siteWordSum]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · apply Finset.sum_congr rfl
    intro x _
    simp only [smul_smul, Matrix.diagonal_apply_eq, W]
    congr 1
    norm_num [preparedDiagonalSiteWeight, Nat.factorial_two, ← mul_assoc]
  · intro l _ hl
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hl)]
  · simp

/-- At the finite primitive and formal-order windows, the entire seed
is the independently centered UV log plus the prescribed residual
quadratic. The same scalar is removed before the first regular step. -/
theorem UVQuotientCutoff.pointwise_exterior_eq_centeredLog_add_diagonal
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E) (X : CoefficientRgFiniteSource E)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ]
      GeneratorSpace G.modes) (D₀ : Fin G.modes → ℂ) :
    let U := ∑ k ∈ F.orders, physicalT3OuterLogOrderAtInputs D β ξ hT cut y X F.inputs C L (k+1)
    quotientExteriorEvaluation G A (F.emittedDegrees G)
        (F.pointwise D β ξ hT cut y G C L D₀ X) =
      U - grassmannScalarPart G.modes U • 1 + bilinearForm G.modes (Matrix.diagonal D₀)
    := by
  intro U
  let deg := F.emittedDegrees G
  let K k := uvQuotientPointwiseAtOrder D β ξ hT cut y G F.inputs C L k X
  let J := preparedDiagonalSiteCoefficient G D₀ []
  let eval := quotientExteriorEvaluation G A deg
  have hEval : eval (fun v => (∑ k ∈ F.orders, K k v) + J v) =
      (∑ k ∈ F.orders, eval (K k)) + eval J := by
    simp only [eval, quotientExteriorEvaluation, mul_add, add_smul, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_smul]
    exact congrArg (· + eval J) ((Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)).trans
      Finset.sum_comm)
  change eval (fun v => (∑ k ∈ F.orders, K k v) + J v) = _
  rw [hEval, show eval J = bilinearForm G.modes (Matrix.diagonal D₀) from
    preparedDiagonalExterior_eq_bilinear_of_mem G A deg (Finset.mem_insert_self _ _) D₀]
  apply congrArg (· + bilinearForm G.modes (Matrix.diagonal D₀))
  simp only [U, map_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  refine uvQuotientPointwiseAtOrder_exterior_of_complete_degrees
    D β ξ hT cut y G A X F.inputs C L k deg (fun b => ?_)
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨k, hk, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

