-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageIdentification
import Mathlib.Tactic

/-! # Summing the common image rows over trees and external degrees -/

public section
open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- A per-tree budget bounds the sum of the image moduli in its fibre.
The resulting estimate on the disjoint union is taken before any signed
image summation. -/
theorem torusFirstStep_imageSigma_budget {A : Type*} {I : A → Type*}
    (mass : (Σ t, I t) → ℝ) (bound : A → ℝ)
    (hnonneg : ∀ i, 0 ≤ mass i) (hbound : Summable bound)
    (hfibre : ∀ t, Summable (fun i => mass ⟨t, i⟩) ∧
      (∑' i, mass ⟨t, i⟩) ≤ bound t) :
    Summable mass ∧ (∑' i, mass i) ≤ ∑' t, bound t := by
  have hinner := hbound.of_nonneg_of_le
    (g := fun t => ∑' i, mass ⟨t, i⟩)
    (fun _ => tsum_nonneg (fun _ => hnonneg _)) (fun t => (hfibre t).2)
  have hs := (summable_sigma_of_nonneg hnonneg).2 ⟨fun t => (hfibre t).1, hinner⟩
  exact ⟨hs, by
    rw [hs.tsum_sigma' (fun t => (hfibre t).1)]
    exact hinner.tsum_le_tsum (fun t => (hfibre t).2) hbound⟩

/-- Reindex the signed nested tree and image sums as one sum, after
establishing absolute convergence on the joint carrier. -/
theorem torusFirstStep_imageSigma_tsum {A : Type*} {I : A → Type*}
    (value : (Σ t, I t) → ℂ) (tree : A → ℂ)
    (habs : Summable (fun i => ‖value i‖))
    (hfibre : ∀ t, HasSum (fun i => value ⟨t, i⟩) (tree t)) :
    (∑' i, value i) = ∑' t, tree t := by
  rw [habs.of_norm.tsum_sigma' (fun t => (hfibre t).summable)]
  exact tsum_congr (fun t => (hfibre t).tsum_eq)

private theorem imageSigma_tsum_ite {A : Type*} {I : A → Type*}
    (value : (Σ t, I t) → ℂ) (P : (Σ t, I t) → Prop) (tree : A → ℂ)
    (habs : Summable (fun i => ‖value i‖))
    (hfibre : ∀ t, HasSum (fun i => if P ⟨t, i⟩ then value ⟨t, i⟩ else 0) (tree t)) :
    (∑' i, if P i then value i else 0) = ∑' t, tree t := by
  apply torusFirstStep_imageSigma_tsum _ _ _ hfibre
  apply habs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro i
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

/-- Assemble the two signed rows, in the local gauge of
`TorusFirstStepCommonBBFImageIdentification`, from their tree
decompositions and per-tree image identities. The exceptional series is charged separately
on its original index with the pattern-size reserve. The degree budget
sums the bounds for the regular tree fibres and both exceptional rows.
This helper takes the row decompositions and per-fibre absolute bounds
as inputs. -/
theorem torusFirstStep_commonBBFImageIdentification_of_treeRows
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} {T : RGTorusShape}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (hT : T ∈ F.tori)
    (D : TorusFirstStepCutoff) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (y : Fin 3 → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T))
    {A E X : ℕ → Type*} {I : (n : ℕ) → A n → Type*}
    (net : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n →
      (Σ t, I n t) → E n → HexCoord)
    (regular : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n →
      (Σ t, I n t) → ℂ)
    (exceptionalTorus exceptionalBulk :
      (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → X n → ℂ)
    (ell : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n →
      (Σ t, I n t) → ℝ)
    (size : (n : ℕ) → X n → ℝ)
    (weight : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → ℝ)
    (c a N s : ℝ) (Bregular Bexceptional : ℕ → ℝ) (B : ℝ)
    (treeTorus treeBulk :
      (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → A n → ℂ)
    (bound : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → A n → ℝ)
    (hslow : ∃ scalar V, TorusFirstStepSlowOutputClauses F β ξ hT D.cutoff y 0 terms scalar V)
    (hrowTorus : ∀ n q, torusFirstStepImageGaugedTorusRow T y terms n q =
      (∑' t, treeTorus n q t) + ∑' x, exceptionalTorus n q x)
    (hrowBulk : ∀ n q, torusFirstStepImagePhysicalBulkRow T y
      (initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1)
        D.profile.toFun D.cutoff.d.val sites) n q =
      (∑' t, treeBulk n q t) + ∑' x, exceptionalBulk n q x)
    (htreeTorus : ∀ n q t, HasSum (fun i =>
      if ∀ e, (net n q ⟨t, i⟩ e : HexCoord ⧸ rgPeriodLattice T.basis) = 0
        then regular n q ⟨t, i⟩ else 0) (treeTorus n q t))
    (htreeBulk : ∀ n q t, HasSum (fun i =>
      if ∀ e, net n q ⟨t, i⟩ e = 0 then regular n q ⟨t, i⟩ else 0) (treeBulk n q t))
    (hreserve : ∀ n q i, 0 ≤ c * ell n q i)
    (hfibre : ∀ n q t,
      Summable (fun i => Real.exp (c * ell n q ⟨t, i⟩) * ‖regular n q ⟨t, i⟩‖) ∧
      (∑' i, Real.exp (c * ell n q ⟨t, i⟩) * ‖regular n q ⟨t, i⟩‖) ≤ bound n q t)
    (hbound : ∀ n q, Summable (bound n q))
    (hweight : ∀ n q, 0 ≤ weight n q)
    (hX : ∀ n q, Summable (fun x => Real.exp (c * size n x) *
      (‖exceptionalTorus n q x‖ + ‖exceptionalBulk n q x‖)))
    (hwind : ∀ n q i, (∀ e, (net n q i e : HexCoord ⧸ rgPeriodLattice T.basis) = 0) →
      (∃ e, net n q i e ≠ 0) → Real.sqrt (N * s) ≤ ell n q i)
    (hsize : ∀ n x, a * N ≤ size n x)
    (hdegree : ∀ n, (∑ q, weight n q * ∑' t, bound n q t) ≤ Bregular n)
    (hdegreeX : ∀ n, (∑ q, weight n q * ∑' x, Real.exp (c * size n x) *
      (‖exceptionalTorus n q x‖ + ‖exceptionalBulk n q x‖)) ≤ Bexceptional n)
    (hBr : Summable Bregular) (hBx : Summable Bexceptional)
    (hB : ((∑' n, Bregular n) + ∑' n, Bexceptional n) ≤ B) :
    TorusFirstStepCommonBBFImageIdentification Q hT D L M sites y terms
      (fun n => Σ t, I n t) E X net regular exceptionalTorus exceptionalBulk
      ell size weight c a N s Bregular Bexceptional B := by
  classical
  have hmass n q := torusFirstStep_imageSigma_budget
    (fun i => Real.exp (c * ell n q i) * ‖regular n q i‖) (bound n q)
    (fun _ => by positivity) (hbound n q) (hfibre n q)
  have habs n q : Summable (fun i => ‖regular n q i‖) :=
    (hmass n q).1.of_nonneg_of_le (fun _ => norm_nonneg _) fun i =>
      le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (hreserve n q i))
  dsimp only [TorusFirstStepCommonBBFImageIdentification]
  refine ⟨hslow, ?_, ?_, fun n q => ⟨hweight n q, habs n q, (hmass n q).1, hX n q⟩,
    hwind, hsize, ?_, hdegreeX, hBr, hBx, hB⟩
  · intro n q
    exact (hrowTorus n q).trans (congrArg
      (fun z : ℂ => z + ∑' x, exceptionalTorus n q x)
      (imageSigma_tsum_ite (regular n q)
        (fun i => ∀ e, (net n q i e : HexCoord ⧸ rgPeriodLattice T.basis) = 0)
        (treeTorus n q) (habs n q) (htreeTorus n q)).symm)
  · intro n q
    exact (hrowBulk n q).trans (congrArg
      (fun z : ℂ => z + ∑' x, exceptionalBulk n q x)
      (imageSigma_tsum_ite (regular n q) (fun i => ∀ e, net n q i e = 0)
        (treeBulk n q) (habs n q) (htreeBulk n q)).symm)
  · intro n
    exact (Finset.sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_left (hmass n q).2 (hweight n q)).trans (hdegree n)

/-- Every period lattice of a torus shape contains a nonzero period: the
first basis column. -/
theorem rgPeriodLattice_exists_ne_zero (B : RGPeriodBasis) :
    ∃ p ∈ rgPeriodLattice B, p ≠ 0 := by
  refine ⟨(B.a, B.c), AddSubgroup.subset_closure ⟨0, by simp⟩, fun h => ?_⟩
  have ha : B.a = 0 := congrArg Prod.fst h
  have hc : B.c = 0 := congrArg Prod.snd h
  have h₁ := B.right₁₁
  rw [ha, hc] at h₁
  norm_num at h₁

/-- The contract follows from an absolute bound on the physical bulk rows
together with the winding reserve on the weighted difference of the two
rows. The whole difference is recorded as one regular term whose closing
datum is a nonzero period, so it closes on the torus and not on the plane.
No exceptional family is needed. Together with
`torusFirstStep_winding_of_commonBBFImageIdentification`, this shows that the
contract is the weighted first-step finite-size estimate with the rate
`e^{-c √(N s)}` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`], "and `e^{-c√N}` at the first
integration"). -/
theorem torusFirstStep_commonBBFImageIdentification_of_weightedDifference
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} {T : RGTorusShape}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (hT : T ∈ F.tori)
    (D : TorusFirstStepCutoff) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (y : Fin 3 → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T))
    (weight : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → ℝ)
    (c a N s : ℝ) (Bregular : ℕ → ℝ) (B : ℝ)
    (hslow : ∃ scalar V, TorusFirstStepSlowOutputClauses F β ξ hT D.cutoff y 0 terms scalar V)
    (hweight : ∀ n q, 0 ≤ weight n q)
    (hdegree : ∀ n, (∑ q, weight n q *
      (‖torusFirstStepImagePhysicalBulkRow T y (initialEndpoint_bulkSignedKernel Q L M
          D.cutoff (fun _ => 1) D.profile.toFun D.cutoff.d.val sites) n q‖ +
        Real.exp (c * Real.sqrt (N * s)) *
          ‖torusFirstStepImageGaugedTorusRow T y terms n q -
            torusFirstStepImagePhysicalBulkRow T y (initialEndpoint_bulkSignedKernel Q L M
              D.cutoff (fun _ => 1) D.profile.toFun D.cutoff.d.val sites) n q‖)) ≤ Bregular n)
    (hBr : Summable Bregular) (hB : (∑' n, Bregular n) ≤ B) :
    let Γ := rgPeriodLattice T.basis
    let K := initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1)
      D.profile.toFun D.cutoff.d.val sites
    let p₀ := (rgPeriodLattice_exists_ne_zero T.basis).choose
    TorusFirstStepCommonBBFImageIdentification Q hT D L M sites y terms
      (fun _ => Bool) (fun _ => Unit) (fun _ => Empty)
      (fun _ _ i _ => if i then p₀ else 0)
      (fun n q i => if i then torusFirstStepImageGaugedTorusRow T y terms n q -
        torusFirstStepImagePhysicalBulkRow T y K n q
        else torusFirstStepImagePhysicalBulkRow T y K n q)
      (fun _ _ x => x.elim) (fun _ _ x => x.elim)
      (fun _ _ i => if i then Real.sqrt (N * s) else 0)
      (fun _ x => x.elim) weight c a N s Bregular (fun _ => 0) B := by
  intro Γ K p₀
  have hp₀ := (rgPeriodLattice_exists_ne_zero T.basis).choose_spec
  have hne : p₀ ≠ 0 := hp₀.2
  have hq : (p₀ : (ℤ × ℤ) ⧸ rgPeriodLattice T.basis) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 hp₀.1
  dsimp only [TorusFirstStepCommonBBFImageIdentification]
  refine ⟨hslow, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hBr, summable_zero, ?_⟩
  · intro n q
    simp only [tsum_fintype, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
      QuotientAddGroup.mk_zero, forall_const, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [if_pos hq]
    ring
  · intro n q
    simp only [tsum_fintype, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
      forall_const, Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add]
    rw [if_neg hne]
    ring
  · intro n q
    exact ⟨hweight n q, Summable.of_finite, Summable.of_finite, Summable.of_finite⟩
  · intro n q i _ hi
    cases i
    · simp at hi
    · simp
  · intro n x
    exact x.elim
  · intro n
    refine le_trans (le_of_eq ?_) (hdegree n)
    apply Finset.sum_congr rfl
    intro q _
    congr 1
    simp only [tsum_fintype, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
      mul_zero, Real.exp_zero, one_mul]
    ring
  · intro n
    simp
  · simpa using hB

/-- Even for a one-by-one minor, a signed estimate after image
summation does not control the sum of the image moduli. This example
isolates the distinction from the choice of spatial or degree weight. -/
theorem torusFirstStep_minorImage_signedCancellation :
    ∃ A : Bool → Matrix (Fin 1) (Fin 1) ℂ,
      (∑' i, (A i).det) = 0 ∧ (∑' i, ‖(A i).det‖) = 2 := by
  refine ⟨fun i => Matrix.of fun _ _ => if i then 1 else -1, ?_⟩
  norm_num [tsum_fintype, Fintype.sum_bool, Matrix.det_fin_one]

end TiltedIsing.Impl.RG
