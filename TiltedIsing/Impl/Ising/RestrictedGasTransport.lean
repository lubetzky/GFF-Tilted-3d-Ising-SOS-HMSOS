-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.RestrictedGasFiniteCarrierTransport
public import TiltedIsing.Impl.Ising.OneSheetSummable
public import Mathlib.Data.Finset.SymmDiff
import Mathlib

/-!
# Transport of finite-cylinder cluster terms to the common carrier

The finite-height inclusions preserve the pair factors, contour masses, and activities. This file
records the real-valued Ursell fact needed to transport the absolute cluster bounds
(§6.6.1 [`sec:ising-bubbles`]).
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.RGExternalDraft
open Filter
open scoped symmDiff

/-- The absolute cluster summand is the complex norm of the corresponding complex summand. -/
theorem clusterSummandAbs_eq_norm {P : Type*} [DecidableEq P]
    (incompatible : P → P → Prop) (w : P → ℂ)
    (p : Σ k : ℕ, Fin (k + 1) → P) :
    clusterSummandAbs incompatible w p =
      ‖clusterSummand incompatible w p‖ := by
  classical
  simp [clusterSummandAbs, clusterSummand, norm_mul, norm_prod, norm_inv,
    Real.norm_eq_abs]

/-- Increasing the absolute activity pointwise increases every absolute cluster summand. -/
theorem clusterSummandAbs_mono_weight {P : Type*} [DecidableEq P]
    (incompatible : P → P → Prop) (w w' : P → ℂ)
    (p : Σ k : ℕ, Fin (k + 1) → P)
    (hweight : ∀ γ, ‖w γ‖ ≤ ‖w' γ‖) :
    clusterSummandAbs incompatible w p ≤ clusterSummandAbs incompatible w' p := by
  classical
  unfold clusterSummandAbs
  apply mul_le_mul_of_nonneg_left
  apply mul_le_mul_of_nonneg_left
  · exact Finset.prod_le_prod₀ (fun i hi => norm_nonneg _) (fun i hi => hweight (p.2 i))
  · exact norm_nonneg _
  · positivity

private theorem clusterSummandAbs_nonneg {P : Type*} [DecidableEq P]
    (incompatible : P → P → Prop) (w : P → ℂ)
    (p : Σ k : ℕ, Fin (k + 1) → P) :
    0 ≤ clusterSummandAbs incompatible w p := by
  unfold clusterSummandAbs
  positivity

private theorem complex_im_prod_eq_zero {α : Type*} (s : Finset α) (f : α → ℂ)
    (hf : ∀ x ∈ s, (f x).im = 0) : (∏ x ∈ s, f x).im = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Complex.mul_im]
      simp [hf x (Finset.mem_insert_self x s), ih (fun y hy => hf y (Finset.mem_insert_of_mem hy))]

/-- Every hard-core Ursell coefficient is real because each graph weight is a product of
`-1`, `0`, and `1` (§6.6.1 [`sec:ising-bubbles`]). -/
theorem ursellCoefficient_im_eq_zero {P : Type*} {k : ℕ}
    (incompatible : P → P → Prop) (xs : Fin (k + 1) → P) :
    (ursellCoefficient incompatible xs).im = 0 := by
  classical
  unfold ursellCoefficient
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro E hE
  by_cases hconn : graphConnected E
  · have hfactor (i j : Fin (k + 1)) :
        (if hij : i < j then
          if ⟨(i, j), hij⟩ ∈ E then
            if incompatible (xs i) (xs j) then (-1 : ℂ) else 0
          else 1 else 1).im = 0 := by
      by_cases hij : i < j
      · by_cases hedge : (⟨(i, j), hij⟩ : FiniteGraphEdge k) ∈ E
        · by_cases hrel : incompatible (xs i) (xs j) <;> simp [hij, hedge, hrel]
        · simp [hij, hedge]
      · simp [hij]
    have hinner (i : Fin (k + 1)) :
        (∏ j : Fin (k + 1),
          if hij : i < j then
            if ⟨(i, j), hij⟩ ∈ E then
              if incompatible (xs i) (xs j) then (-1 : ℂ) else 0
            else 1 else 1).im = 0 := by
      apply complex_im_prod_eq_zero
      intro j hj
      exact hfactor i j
    have hweight : (graphWeight incompatible xs E).im = 0 := by
      unfold graphWeight
      apply complex_im_prod_eq_zero
      intro i hi
      exact hinner i
    simpa [hconn, hweight]
  · simp [hconn]

private theorem matchingSectorPlaquette_eq_matchingCylinderPlaquette
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    Plaquette (contourSectorLattice n Θ₁ Θ₂ M) =
      MatchingCylinderPlaquette
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) := by
  rfl

/-- The finite-cylinder plaquette equivalence with the common carrier's explicit quotient type. -/
noncomputable def restrictedGasCommonPlaquetteEquiv
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    CylinderPlaquetteQuotient n Θ₁ Θ₂ ≃
      Plaquette (contourSectorLattice n Θ₁ Θ₂ M) :=
  restrictedGasPlaquetteEquiv M hM

theorem restrictedGas_adj_to_source
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    {p q : Plaquette (contourSectorLattice n Θ₁ Θ₂ M)}
    (h : (graph (contourSectorLattice n Θ₁ Θ₂ M)).Adj p q) :
    (cylinderPlaquetteGraph n Θ₁ Θ₂).Adj
      ((restrictedGasCommonPlaquetteEquiv M hM).symm p)
      ((restrictedGasCommonPlaquetteEquiv M hM).symm q) := by
  classical
  let E := restrictedGasCommonPlaquetteEquiv M hM
  have hrel : p ≠ q ∧ (Adjacent (contourSectorLattice n Θ₁ Θ₂ M) p q ∨
      Adjacent (contourSectorLattice n Θ₁ Θ₂ M) q p) := by
    simpa only [graph, SimpleGraph.fromRel_adj] using h
  have hneq : E.symm p ≠ E.symm q := by
    intro heq
    apply hrel.1
    rw [← E.apply_symm_apply p, ← E.apply_symm_apply q]
    exact congrArg E heq
  have hadj (a b : Plaquette (contourSectorLattice n Θ₁ Θ₂ M))
      (hab : Adjacent (contourSectorLattice n Θ₁ Θ₂ M) a b) :
      CylinderPlaquetteAdjacent n Θ₁ Θ₂ (E.symm a) (E.symm b) := by
    rcases hab with ⟨u, v, hu, hv, huv⟩
    have hu' : E (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) u) = a := by
      exact hu
    have hv' : E (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) v) = b := by
      exact hv
    have hu'' : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) u = E.symm a := by
      apply E.injective
      rw [E.apply_symm_apply]
      exact hu'
    have hv'' : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) v = E.symm b := by
      apply E.injective
      rw [E.apply_symm_apply]
      exact hv'
    exact ⟨u, v, hu'', hv'', huv⟩
  have hsource : CylinderPlaquetteAdjacent n Θ₁ Θ₂ (E.symm p) (E.symm q) := by
    rcases hrel.2 with hpq | hqp
    · exact hadj p q hpq
    · exact cylinderPlaquetteAdjacent_symm n Θ₁ Θ₂ (hadj q p hqp)
  change E.symm p ≠ E.symm q ∧
    (CylinderPlaquetteAdjacent n Θ₁ Θ₂ (E.symm p) (E.symm q) ∨
      CylinderPlaquetteAdjacent n Θ₁ Θ₂ (E.symm q) (E.symm p))
  exact ⟨hneq, Or.inl hsource⟩

/-- The reverse adjacency transport from the finite quotient to the common carrier. -/
theorem restrictedGas_source_adj_to_common
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    {q q' : CylinderPlaquetteQuotient n Θ₁ Θ₂}
    (h : (cylinderPlaquetteGraph n Θ₁ Θ₂).Adj q q') :
    (graph (contourSectorLattice n Θ₁ Θ₂ M)).Adj
      ((restrictedGasCommonPlaquetteEquiv M hM) q)
      ((restrictedGasCommonPlaquetteEquiv M hM) q') := by
  classical
  let E := restrictedGasCommonPlaquetteEquiv M hM
  have hrel : q ≠ q' ∧
      (CylinderPlaquetteAdjacent n Θ₁ Θ₂ q q' ∨
        CylinderPlaquetteAdjacent n Θ₁ Θ₂ q' q) := by
    simpa only [cylinderPlaquetteGraph, SimpleGraph.fromRel_adj] using h
  have hadj {a b : CylinderPlaquetteQuotient n Θ₁ Θ₂}
      (hab : CylinderPlaquetteAdjacent n Θ₁ Θ₂ a b) :
      Adjacent (contourSectorLattice n Θ₁ Θ₂ M) (E a) (E b) := by
    rcases hab with ⟨u, v, hu, hv, huv⟩
    have hu' : E (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) u) =
        project (contourSectorLattice n Θ₁ Θ₂ M) u := by
      change restrictedGasPlaquetteEquiv M hM
        (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) u) = _
      rw [restrictedGasPlaquetteEquiv_apply_mk]
      rfl
    have hv' : E (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) v) =
        project (contourSectorLattice n Θ₁ Θ₂ M) v := by
      change restrictedGasPlaquetteEquiv M hM
        (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) v) = _
      rw [restrictedGasPlaquetteEquiv_apply_mk]
      rfl
    rw [hu] at hu'
    rw [hv] at hv'
    exact ⟨u, v, hu'.symm, hv'.symm, huv⟩
  have hneq : E q ≠ E q' := by
    intro heq
    exact hrel.1 (E.injective heq)
  have hcommon : Adjacent (contourSectorLattice n Θ₁ Θ₂ M) (E q) (E q') := by
    rcases hrel.2 with hforward | hbackward
    · exact hadj hforward
    · have hrev := hadj hbackward
      rcases hrev with ⟨u, v, hu, hv, huv⟩
      exact ⟨v, u, hv, hu, TiltedIsing.Impl.Erasure.plaquetteAdj_symm u v huv⟩
  change E q ≠ E q' ∧
    (Adjacent (contourSectorLattice n Θ₁ Θ₂ M) (E q) (E q') ∨
      Adjacent (contourSectorLattice n Θ₁ Θ₂ M) (E q') (E q))
  exact ⟨hneq, Or.inl hcommon⟩

/-- Every common-carrier support plaquette of a finite-height contour comes from its
quotient-cylinder plaquette support (eq. (6.41) [`eq:ising-anchored-clusters`]). -/
theorem isingCommonContour_support_to_quotient
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ N)
    (p : Plaquette (contourSectorLattice n Θ₁ Θ₂ M))
    (hp : p ∈ (isingContourToMatchingSector n Θ₁ Θ₂ N M hM γ).val) :
    (restrictedGasCommonPlaquetteEquiv M hM).symm p ∈
      contourPlaquetteSupport n Θ₁ Θ₂ N γ := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let E := restrictedGasCommonPlaquetteEquiv M hM
  let η := finiteCylinderContourMatching n Θ₁ Θ₂ N P γ
    (restrictedGas_sectorPeriod_iff M hM)
  have hη : p ∈ η.boundary_finite.toFinset := by
    apply η.boundary_finite.mem_toFinset.mpr
    obtain ⟨b, hb, rfl⟩ :=
      (isingContourToMatchingSector_support_iff n Θ₁ Θ₂ N M hM γ p).mp hp
    exact (finiteCylinderContourMatching_boundary_iff n Θ₁ Θ₂ N P γ
      (restrictedGas_sectorPeriod_iff M hM) b).mpr hb
  have hmap := restrictedGas_contourSupport_map M hM N γ
  have hsource : p ∈
      (contourPlaquetteSupport n Θ₁ Θ₂ N γ).map
        (restrictedGasPlaquetteEquiv M hM).toEmbedding := by
    rw [hmap]
    exact hη
  rcases Finset.mem_map.mp hsource with ⟨q, hq, hqp⟩
  have hqeq : q = E.symm p := by
    apply E.injective
    calc
      E q = p := hqp
      _ = E (E.symm p) := (E.apply_symm_apply p).symm
  change q = (restrictedGasCommonPlaquetteEquiv M hM).symm p at hqeq
  simpa only [hqeq] using hq

/-- The finite quotient support maps to the common support of the descended contour. -/
theorem isingContourToMatchingSector_support_map
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ N) :
    (contourPlaquetteSupport n Θ₁ Θ₂ N γ).map
        (restrictedGasPlaquetteEquiv M hM).toEmbedding =
      (isingContourToMatchingSector n Θ₁ Θ₂ N M hM γ).val := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let η := finiteCylinderContourMatching n Θ₁ Θ₂ N P γ
    (restrictedGas_sectorPeriod_iff M hM)
  have hmap := restrictedGas_contourSupport_map M hM N γ
  simpa only [isingContourToMatchingSector, η, P, matchingCylinderSupportContour] using hmap

/-- Rooted contact is preserved by the finite-height tuple inclusion. -/
theorem matchingSectorTupleTouches_iff_ising
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ)
    (p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ N)
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    matchingSectorUrsellTupleTouches
        (isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM p)
        ((restrictedGasCommonPlaquetteEquiv M hM) q) = true ↔
      ∃ i, contourTouchesPlaquette N q (p.2 i) := by
  classical
  let E := restrictedGasCommonPlaquetteEquiv M hM
  rw [matchingSectorUrsellTupleTouches_iff]
  constructor
  · rintro ⟨p', hp', hrel⟩
    rcases Finset.mem_biUnion.mp hp' with ⟨i, hi, hpi⟩
    have hsource : E.symm p' ∈ contourPlaquetteSupport n Θ₁ Θ₂ N (p.2 i) :=
      isingCommonContour_support_to_quotient M hM N (p.2 i) p' (by
        simpa [isingUrsellTupleToMatchingSector] using hpi)
    have hclose : E.symm p' ∈ plaquetteClosedNeighbors q := by
      rcases hrel with heq | hadj
      · have heq' : E.symm p' = q := by
          calc
            E.symm p' = E.symm (E q) := congrArg E.symm heq
            _ = q := E.symm_apply_apply q
        rw [heq']
        simp [plaquetteClosedNeighbors, SimpleGraph.mem_neighborSet]
      · have hadj' := restrictedGas_adj_to_source M hM hadj
        have hsymm : (cylinderPlaquetteGraph n Θ₁ Θ₂).Adj q (E.symm p') := by
          change (cylinderPlaquetteGraph n Θ₁ Θ₂).Adj
            (E.symm p') (E.symm (E q)) at hadj'
          simpa using hadj'.symm
        apply (show E.symm p' ∈ plaquetteClosedNeighbors q ↔
          E.symm p' = q ∨ (cylinderPlaquetteGraph n Θ₁ Θ₂).Adj q (E.symm p') by
            simp [plaquetteClosedNeighbors, SimpleGraph.mem_neighborSet]).mpr
        exact Or.inr hsymm
    exact ⟨i, E.symm p', hsource, hclose⟩
  · rintro ⟨i, p', hp', hclose⟩
    have hmapRaw := isingContourToMatchingSector_support_map M hM N (p.2 i)
    have hmap : (contourPlaquetteSupport n Θ₁ Θ₂ N (p.2 i)).map E.toEmbedding =
        (isingContourToMatchingSector n Θ₁ Θ₂ N M hM (p.2 i)).val := by
      change (contourPlaquetteSupport n Θ₁ Θ₂ N (p.2 i)).map
          (restrictedGasPlaquetteEquiv M hM).toEmbedding = _
      exact hmapRaw
    have hpCommon : E p' ∈ (isingContourToMatchingSector n Θ₁ Θ₂ N M hM (p.2 i)).val := by
      rw [← hmap]
      exact Finset.mem_map.mpr ⟨p', hp', rfl⟩
    have hpTuple : E p' ∈
        matchingSectorUrsellTupleSupport
          (isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM p) := by
      apply Finset.mem_biUnion.mpr
      exact ⟨i, Finset.mem_univ _, hpCommon⟩
    have hclosed' : p' = q ∨ (cylinderPlaquetteGraph n Θ₁ Θ₂).Adj q p' := by
      simpa [plaquetteClosedNeighbors, SimpleGraph.mem_neighborSet] using hclose
    have hrel : E p' = E q ∨
        (graph (contourSectorLattice n Θ₁ Θ₂ M)).Adj (E p') (E q) := by
      rcases hclosed' with heq | hadj
      · exact Or.inl (congrArg E heq)
      · have hcommon := restrictedGas_source_adj_to_common M hM hadj
        exact Or.inr hcommon.symm
    exact ⟨E p', hpTuple, hrel⟩

/-- The common real cluster term is bounded by the rooted absolute summand. -/
theorem matchingSectorAnchoredAbs_le_ising
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ N)
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    (if matchingSectorUrsellTupleTouches
          (isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM p)
          ((restrictedGasCommonPlaquetteEquiv M hM) q) = true then
      |matchingSectorUrsellTupleTerm β
        (isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM p)| else 0) ≤
      isingAnchoredClusterSummandAbs β n Θ₁ Θ₂ N q p := by
  classical
  by_cases htouch : ∃ i, contourTouchesPlaquette N q (p.2 i)
  · have hcommon := (matchingSectorTupleTouches_iff_ising M hM N p q).2 htouch
    simp only [if_pos hcommon, isingAnchoredClusterSummandAbs, htouch]
    rw [matchingSectorUrsellTupleTerm_eq_isingClusterSummand_re]
    calc
      |(clusterSummand contoursIncompatible
          (isingPhysicalWeightComplex β n Θ₁ Θ₂ N) p).re| ≤
          clusterSummandAbs contoursIncompatible
            (isingPhysicalWeightComplex β n Θ₁ Θ₂ N) p := by
              rw [clusterSummandAbs_eq_norm]
              exact Complex.abs_re_le_norm _
      _ ≤ clusterSummandAbs contoursIncompatible
          (isingPolymerWeightComplex β n Θ₁ Θ₂ N) p :=
        clusterSummandAbs_mono_weight contoursIncompatible
          (isingPhysicalWeightComplex β n Θ₁ Θ₂ N)
          (isingPolymerWeightComplex β n Θ₁ Θ₂ N) p (by
            intro γ
            simp only [isingPhysicalWeightComplex, isingPolymerWeightComplex,
              Complex.norm_real, Real.norm_eq_abs]
            change |Real.exp (-β * (contourArea n Θ₁ Θ₂ N γ : ℝ))| ≤
              |Real.exp (-(3 * β / 4) * (contourArea n Θ₁ Θ₂ N γ : ℝ))|
            rw [abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (Real.exp_nonneg _)]
            apply Real.exp_le_exp.mpr
            have harea : 0 ≤ (contourArea n Θ₁ Θ₂ N γ : ℝ) := Nat.cast_nonneg _
            nlinarith)
  · have hcommon : matchingSectorUrsellTupleTouches
        (isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM p)
        ((restrictedGasCommonPlaquetteEquiv M hM) q) = false := by
      cases hv : matchingSectorUrsellTupleTouches
          (isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM p)
          ((restrictedGasCommonPlaquetteEquiv M hM) q) with
      | false => rfl
      | true => exact False.elim (htouch
          ((matchingSectorTupleTouches_iff_ising M hM N p q).1 hv))
    simp [isingAnchoredClusterSummandAbs, htouch, hcommon]

/-- The physical cluster norm with its quarter-mass reserve is the weak cluster norm used by
the rooted estimate (§6.6.1 [`sec:ising-bubbles`]). -/
theorem isingClusterSummandAbs_reserve_eq
    (n Θ₁ Θ₂ : ℕ+) (N : ℕ) (β : ℝ)
    (p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ N) :
    clusterSummandAbs contoursIncompatible
        (isingPhysicalWeightComplex β n Θ₁ Θ₂ N) p *
        Real.exp (β / 4 *
          (∑ i : Fin (p.1 + 1), (contourArea n Θ₁ Θ₂ N (p.2 i) : ℝ))) =
      clusterSummandAbs contoursIncompatible
        (isingPolymerWeightComplex β n Θ₁ Θ₂ N) p := by
  classical
  let area : Fin (p.1 + 1) → ℝ := fun i => contourArea n Θ₁ Θ₂ N (p.2 i)
  have hexp : Real.exp (β / 4 * ∑ i : Fin (p.1 + 1), area i) =
      ∏ i : Fin (p.1 + 1), Real.exp (β / 4 * area i) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
  have hprod :
      (∏ i : Fin (p.1 + 1), Real.exp (-β * area i)) *
          Real.exp (β / 4 * ∑ i : Fin (p.1 + 1), area i) =
        ∏ i : Fin (p.1 + 1), Real.exp (-(3 * β / 4) * area i) := by
    rw [hexp, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [← Real.exp_add]
    congr 1
    ring
  unfold clusterSummandAbs
  simp only [isingPhysicalWeightComplex, isingPolymerWeightComplex,
    isingPolymerWeight, contourActivity, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  simp only [area] at hexp hprod
  let fac : ℝ := 1 / (Nat.factorial (p.1 + 1) : ℝ)
  let coeff : ℝ := ‖ursellCoefficient contoursIncompatible p.2‖
  let prodPhys : ℝ := ∏ i : Fin (p.1 + 1),
    Real.exp (-β * (contourArea n Θ₁ Θ₂ N (p.2 i) : ℝ))
  let reserve : ℝ := Real.exp (β / 4 *
    (∑ i : Fin (p.1 + 1), (contourArea n Θ₁ Θ₂ N (p.2 i) : ℝ)))
  let prodWeak : ℝ := ∏ i : Fin (p.1 + 1),
    Real.exp (-(3 * β / 4) * (contourArea n Θ₁ Θ₂ N (p.2 i) : ℝ))
  have hprod' : prodPhys * reserve = prodWeak := by
    dsimp [prodPhys, reserve, prodWeak]
    exact hprod
  change fac * (coeff * prodPhys) * reserve = fac * (coeff * prodWeak)
  calc
    _ = fac * (coeff * (prodPhys * reserve)) := by ring
    _ = fac * (coeff * prodWeak) := by rw [hprod']

/-- The rooted summand dominates the common-carrier term after the quarter-mass reserve. -/
theorem matchingSectorAnchoredReserveAbs_le_ising
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ N)
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    (if matchingSectorUrsellTupleTouches
          (isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM p)
          ((restrictedGasCommonPlaquetteEquiv M hM) q) = true then
      |matchingSectorUrsellTupleTerm β
        (isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM p)| * Real.exp
          (matchingSectorUrsellTupleReserveExponent β hβ
            (isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM p) : ℝ) else 0) ≤
      isingAnchoredClusterSummandAbs β n Θ₁ Θ₂ N q p := by
  classical
  by_cases htouch : ∃ i, contourTouchesPlaquette N q (p.2 i)
  · have hcommon := (matchingSectorTupleTouches_iff_ising M hM N p q).2 htouch
    have hexponent :
        (matchingSectorUrsellTupleReserveExponent β hβ
          (isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM p) : ℝ) =
          β / 4 * ∑ i : Fin (p.1 + 1),
            (contourArea n Θ₁ Θ₂ N (p.2 i) : ℝ) := by
      change β / 4 *
        (matchingSectorUrsellTupleMass
          (isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM p) : ℝ) = _
      rw [isingUrsellTupleToMatchingSector_mass]
      simp only [Nat.cast_sum]
    simp only [if_pos hcommon, isingAnchoredClusterSummandAbs, htouch]
    rw [hexponent]
    rw [matchingSectorUrsellTupleTerm_eq_isingClusterSummand_re]
    calc
      |(clusterSummand contoursIncompatible
          (isingPhysicalWeightComplex β n Θ₁ Θ₂ N) p).re| *
          Real.exp (β / 4 *
            ∑ i : Fin (p.1 + 1), (contourArea n Θ₁ Θ₂ N (p.2 i) : ℝ)) ≤
          ‖clusterSummand contoursIncompatible
            (isingPhysicalWeightComplex β n Θ₁ Θ₂ N) p‖ *
          Real.exp (β / 4 *
            ∑ i : Fin (p.1 + 1), (contourArea n Θ₁ Θ₂ N (p.2 i) : ℝ)) :=
        mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _)
          (Real.exp_nonneg _)
      _ = clusterSummandAbs contoursIncompatible
          (isingPhysicalWeightComplex β n Θ₁ Θ₂ N) p *
          Real.exp (β / 4 *
            ∑ i : Fin (p.1 + 1), (contourArea n Θ₁ Θ₂ N (p.2 i) : ℝ)) := by
          rw [← clusterSummandAbs_eq_norm]
      _ = clusterSummandAbs contoursIncompatible
          (isingPolymerWeightComplex β n Θ₁ Θ₂ N) p :=
        isingClusterSummandAbs_reserve_eq n Θ₁ Θ₂ N β p
  · have hcommon : matchingSectorUrsellTupleTouches
        (isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM p)
        ((restrictedGasCommonPlaquetteEquiv M hM) q) = false := by
      cases hv : matchingSectorUrsellTupleTouches
          (isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM p)
          ((restrictedGasCommonPlaquetteEquiv M hM) q) with
      | false => rfl
      | true => exact False.elim (htouch
          ((matchingSectorTupleTouches_iff_ising M hM N p q).1 hv))
    simp [isingAnchoredClusterSummandAbs, htouch, hcommon]

private theorem e102Transport_plaquetteAdj_translate (v : Cube) {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') :
    TiltedIsing.PlaquetteAdj (translateBond v b) (translateBond v b') := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  have hinj : Function.Injective (translateBond v) := by
    intro x y hxy
    rcases x with ⟨x, i⟩
    rcases y with ⟨y, j⟩
    change (x + v, i) = (y + v, j) at hxy
    have hx : x + v = y + v := congrArg Prod.fst hxy
    have hi : i = j := congrArg Prod.snd hxy
    exact Prod.ext (add_right_cancel hx) hi
  refine ⟨fun heq => hne (hinj heq), c + v, i, j, hij, ?_, ?_⟩
  · rcases hb with h | h | h | h <;> subst b <;>
      simp [translateBond, add_assoc, add_comm, add_left_comm]
  · rcases hb' with h | h | h | h <;> subst b' <;>
      simp [translateBond, add_assoc, add_comm, add_left_comm]

private theorem e102Transport_plaquetteAdj_symm {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') :
    TiltedIsing.PlaquetteAdj b' b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  exact ⟨hne.symm, c, i, j, hij, hb', hb⟩

private theorem e102Transport_sameCylinderPlaquette_symm
    {n Θ₁ Θ₂ : ℕ+} {b b' : Bond}
    (h : SameCylinderPlaquette n Θ₁ Θ₂ b b') :
    SameCylinderPlaquette n Θ₁ Θ₂ b' b := by
  rcases h with ⟨v, hv, heq⟩
  refine ⟨-v, TiltedIsing.Impl.Erasure.inPeriodLattice_neg n Θ₁ Θ₂ hv, ?_⟩
  rcases b' with ⟨c', i'⟩
  change b = (c' + v, i') at heq
  change (c', i') = (b.1 + -v, b.2)
  rw [heq]
  apply Prod.ext
  · simp [add_assoc]
  · rfl

private theorem e102Transport_cylinderPlaquetteAdj_symm
    {n Θ₁ Θ₂ : ℕ+} {b b' : Bond}
    (h : CylinderPlaquetteAdj n Θ₁ Θ₂ b b') :
    CylinderPlaquetteAdj n Θ₁ Θ₂ b' b := by
  rcases h with ⟨v, hv, hadj⟩
  refine ⟨-v, TiltedIsing.Impl.Erasure.inPeriodLattice_neg n Θ₁ Θ₂ hv, ?_⟩
  have htranslated := e102Transport_plaquetteAdj_translate (-v) hadj
  have hshift : translateBond (-v) (translateBond v b') = b' := by
    rcases b' with ⟨c', i'⟩
    apply Prod.ext
    · simp [translateBond, add_assoc]
    · rfl
  rw [hshift] at htranslated
  exact e102Transport_plaquetteAdj_symm htranslated

private theorem e102Transport_contoursIncompatible_symm
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    {γ δ : IsingContour n Θ₁ Θ₂ M} (h : contoursIncompatible γ δ) :
    contoursIncompatible δ γ := by
  rcases h with ⟨b, hb, b', hb', hrel⟩
  refine ⟨b', hb', b, hb, ?_⟩
  rcases hrel with hrel | hrel
  · exact Or.inl (e102Transport_sameCylinderPlaquette_symm hrel)
  · exact Or.inr (e102Transport_cylinderPlaquetteAdj_symm hrel)

private theorem e102Transport_contoursIncompatible_refl
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) : contoursIncompatible γ γ := by
  rcases γ.2 with ⟨τ, hτ, hdis, ⟨b, hb⟩, hconn⟩
  refine ⟨b, hb, b, hb, Or.inl ?_⟩
  refine ⟨(0, 0, 0), ⟨0, 0, by simp⟩, ?_⟩
  rcases b with ⟨c, i⟩
  simp [translateBond]

private theorem e102Transport_contourArea_pos'
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) :
    0 < contourArea n Θ₁ Θ₂ M γ := by
  rw [← contourPlaquetteSupport_card]
  exact Finset.card_pos.mpr (contourPlaquetteSupport_connected n Θ₁ Θ₂ M γ).1

private theorem e102Transport_contourBond_mem_quotientSupport
    (n Θ₁ Θ₂ : ℕ+) (N : ℕ) (γ : IsingContour n Θ₁ Θ₂ N)
    (b : Bond) (hb : b ∈ γ.1) :
    Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b ∈
      contourPlaquetteSupport n Θ₁ Θ₂ N γ := by
  have hchar := (isContourSupport_iff_closed_zero_end_cochain n Θ₁ Θ₂ N γ.1).mp γ.2
  have hperiod : IsPeriodInvariantCochain n Θ₁ Θ₂ γ.1 := hchar.2.2.1.1
  rcases b with ⟨c, i⟩
  obtain ⟨d, hδ, hx₀, hx₁, hy₀, hy₁⟩ :=
    TiltedIsing.Impl.exists_fundamental_cube n Θ₁ Θ₂ c
  let b₀ : Bond := (d, i)
  have hb₀ : b₀ ∈ γ.1 := by
    have h := hperiod c i (d - c) hδ
    have heq : c + (d - c) = d := by abel
    simpa [b₀, heq] using h.mpr hb
  have hdis : b₀ ∈ disagreementBonds (contourFilling n Θ₁ Θ₂ N γ) := by
    simpa [(contourFilling_spec n Θ₁ Θ₂ N γ).2.1] using hb₀
  have hcell : b₀ ∈ polymerCellDisagreements n
      (contourFilling n Θ₁ Θ₂ N γ) := by
    change 0 ≤ d.1 ∧ d.1 < ((n : ℕ) : ℤ) ∧
      0 ≤ d.2.1 ∧ d.2.1 < ((n : ℕ) : ℤ) ∧
        (contourFilling n Θ₁ Θ₂ N γ d ≠
          contourFilling n Θ₁ Θ₂ N γ (d + TiltedIsing.unitVec i))
    exact ⟨hx₀, hx₁, hy₀, hy₁, by simpa [disagreementBonds] using hdis⟩
  have hmem := (mem_contourPlaquetteSupport_iff n Θ₁ Θ₂ N γ
    (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b₀)).2 ⟨b₀, hcell, rfl⟩
  have hquot : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b₀ =
      Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) (c, i) := by
    apply Quotient.sound
    exact ⟨d - c, hδ, by
      change b₀ = translateBond (d - c) (c, i)
      dsimp [b₀, translateBond]
      exact Prod.ext (by abel) rfl⟩
  simpa [hquot] using hmem

private theorem e102Transport_interfaceBond_iff_commonSupport
    {n Θ₁ Θ₂ : ℕ+} (M₀ : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M₀)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    (∃ b : Bond, b ∈ disagreementBonds I.1.1 ∧
      Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b = q) ↔
      restrictedGasCommonPlaquetteEquiv M hM q ∈
        (oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ M₀ I M hM).support := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let τ := I.1.1
  let F := oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ M₀ I M hM
  have hperiod : ∀ v ∈ matchingPeriodLattice P, Function.Periodic τ v := by
    intro v hv c
    have hper : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v :=
      (restrictedGas_sectorPeriod_iff M hM v).mp hv
    have hspin : τ c = τ (c + v) := by
      have hper' : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ ((c + v) - c) := by
        simpa using hper
      exact TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M₀ τ I.1.2 hper'
    exact hspin.symm
  refine Quotient.inductionOn q ?_
  intro b₀
  rcases b₀ with ⟨c₀, i₀⟩
  have hE : restrictedGasCommonPlaquetteEquiv M hM
      (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) (c₀, i₀)) =
      matchingCylinderPlaquetteMk P (c₀, i₀) := by
    change restrictedGasPlaquetteEquiv M hM _ = _
    exact restrictedGasPlaquetteEquiv_apply_mk M hM (c₀, i₀)
  have hstart : F.reference (QuotientAddGroup.mk c₀) = τ c₀ := by
    change finiteCylinderConfigDescend P τ (QuotientAddGroup.mk c₀) = τ c₀
    exact finiteCylinderConfigDescend_mk P τ hperiod c₀
  have hend : F.reference
      (QuotientAddGroup.mk (c₀ + TiltedIsing.unitVec i₀)) =
      τ (c₀ + TiltedIsing.unitVec i₀) := by
    change finiteCylinderConfigDescend P τ
      (QuotientAddGroup.mk (c₀ + TiltedIsing.unitVec i₀)) = _
    exact finiteCylinderConfigDescend_mk P τ hperiod _
  constructor
  · rintro ⟨b, hb, hq⟩
    rcases b with ⟨cb, ib⟩
    have hsame : SameCylinderPlaquette n Θ₁ Θ₂ (cb, ib) (c₀, i₀) := by
      apply (restrictedGas_samePlaquette_iff M hM (cb, ib) (c₀, i₀)).mpr
      apply (restrictedGas_matchingPlaquette_eq_iff M hM (cb, ib) (c₀, i₀)).2
      exact hq
    rcases hsame with ⟨δ, hδ, hbond⟩
    have hcoords : cb = c₀ + δ ∧ ib = i₀ := by
      change (cb, ib) = (c₀ + δ, i₀) at hbond
      exact Prod.mk.inj hbond
    have hδ' : TiltedIsing.InPeriodLattice n Θ₁ Θ₂
        ((c₀ + δ) - c₀) := by simpa using hδ
    have hspin₀ : τ c₀ = τ (c₀ + δ) :=
      TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M₀ τ I.1.2 hδ'
    have hδ'' : TiltedIsing.InPeriodLattice n Θ₁ Θ₂
        (((c₀ + TiltedIsing.unitVec i₀) + δ) - (c₀ + TiltedIsing.unitVec i₀)) := by
      simpa using hδ'
    have hspin₁ : τ (c₀ + TiltedIsing.unitVec i₀) =
        τ (c₀ + δ + TiltedIsing.unitVec i₀) := by
      calc
        τ (c₀ + TiltedIsing.unitVec i₀) =
            τ ((c₀ + TiltedIsing.unitVec i₀) + δ) :=
          TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M₀ τ I.1.2 hδ''
        _ = τ (c₀ + δ + TiltedIsing.unitVec i₀) := by congr 1 <;> abel
    have hdis : τ cb ≠ τ (cb + TiltedIsing.unitVec ib) := by
      simpa [disagreementBonds] using hb
    have hdis₀ : τ c₀ ≠ τ (c₀ + TiltedIsing.unitVec i₀) := by
      have hdis' : τ (c₀ + δ) ≠
          τ ((c₀ + δ) + TiltedIsing.unitVec i₀) := by
        simpa [hcoords.1, hcoords.2] using hdis
      rw [← hspin₀, ← hspin₁] at hdis'
      exact hdis'
    have href : F.reference (QuotientAddGroup.mk c₀) ≠
        F.reference (QuotientAddGroup.mk c₀ +
          QuotientAddGroup.mk (TiltedIsing.unitVec i₀)) := by
      rw [← QuotientAddGroup.mk_add, hstart, hend]
      exact hdis₀
    have hmem : (restrictedGasCommonPlaquetteEquiv M hM
        (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) (c₀, i₀)) :
        Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) ∈ (F.support : Set _) := by
      rw [F.support_eq]
      change F.reference (QuotientAddGroup.mk c₀) ≠
        F.reference (QuotientAddGroup.mk c₀ +
          QuotientAddGroup.mk (TiltedIsing.unitVec i₀))
      exact href
    exact hmem
  · intro hmem
    change (restrictedGasCommonPlaquetteEquiv M hM
      (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) (c₀, i₀)) :
        Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) ∈ (F.support : Set _) at hmem
    rw [F.support_eq] at hmem
    change F.reference (QuotientAddGroup.mk c₀) ≠
      F.reference (QuotientAddGroup.mk c₀ +
        QuotientAddGroup.mk (TiltedIsing.unitVec i₀)) at hmem
    have hdis : F.reference (QuotientAddGroup.mk c₀) ≠
        F.reference (QuotientAddGroup.mk c₀ +
          QuotientAddGroup.mk (TiltedIsing.unitVec i₀)) := by
      simpa only [← QuotientAddGroup.mk_add] using hmem
    refine ⟨(c₀, i₀), ?_, rfl⟩
    · change τ c₀ ≠ τ (c₀ + TiltedIsing.unitVec i₀)
      rw [← hstart, ← hend]
      exact hdis

private theorem e102Transport_sourceContact_quotientClose
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    {b b' : Bond}
    (h : SameCylinderPlaquette n Θ₁ Θ₂ b b' ∨
      CylinderPlaquetteAdj n Θ₁ Θ₂ b b') :
    Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b =
        Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b' ∨
      (cylinderPlaquetteGraph n Θ₁ Θ₂).Adj
        (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b)
        (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b') := by
  rcases h with hsame | hadj
  · left
    exact ((restrictedGas_matchingPlaquette_eq_iff M hM b b').1
      ((restrictedGas_samePlaquette_iff M hM b b').mp hsame))
  · rcases hadj with ⟨δ, hδ, hplaquette⟩
    let q := Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b
    let q' := Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b'
    let r := Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) (translateBond δ b')
    have hr : r = q' := by
      apply Quotient.sound
      exact ⟨δ, hδ, rfl⟩
    have hrel : CylinderPlaquetteAdjacent n Θ₁ Θ₂ q r :=
      ⟨b, translateBond δ b', rfl, rfl, hplaquette⟩
    by_cases hqq : q = q'
    · left
      exact hqq
    · right
      change q ≠ q' ∧
        (CylinderPlaquetteAdjacent n Θ₁ Θ₂ q q' ∨
          CylinderPlaquetteAdjacent n Θ₁ Θ₂ q' q)
      rw [hr] at hrel
      exact ⟨hqq, Or.inl hrel⟩

/-- Source interface incompatibility is exactly contact between the descended contour and the
common finite interface support (eq. (6.41) [`eq:ising-anchored-clusters`]). -/
theorem isingContourInterfaceContact_iff_common
    {n Θ₁ Θ₂ : ℕ+} (N M₀ : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M₀)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (γ : IsingContour n Θ₁ Θ₂ N) :
    contourIncompatibleWithInterface γ (disagreementBonds I.1.1) ↔
      ∃ p ∈ (isingContourToMatchingSector n Θ₁ Θ₂ N M hM γ).val,
        ∃ q ∈ (oneSheetInterfaceMatchingCylinderFiniteInterface
          n Θ₁ Θ₂ M₀ I M hM).support,
          p = q ∨ (graph (contourSectorLattice n Θ₁ Θ₂ M)).Adj p q := by
  classical
  cases matchingSectorPlaquette_eq_matchingCylinderPlaquette M
  let E := restrictedGasCommonPlaquetteEquiv M hM
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let F := oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ M₀ I M hM
  constructor
  · rintro ⟨b, hb, b', hb', hrel⟩
    let qb := Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b
    let qi := Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b'
    have hbCommon : E qb ∈ (isingContourToMatchingSector n Θ₁ Θ₂ N M hM γ).val := by
      rw [← isingContourToMatchingSector_support_map M hM N γ]
      exact Finset.mem_map.mpr ⟨qb, e102Transport_contourBond_mem_quotientSupport
        n Θ₁ Θ₂ N γ b hb, rfl⟩
    have hiCommon : E qi ∈ F.support :=
      (e102Transport_interfaceBond_iff_commonSupport M₀ I M hM qi).mp ⟨b', hb', rfl⟩
    have hclose := e102Transport_sourceContact_quotientClose M hM hrel
    rcases hclose with heq | hadj
    · exact ⟨E qb, hbCommon, E qi, hiCommon, Or.inl (by simpa [qb, qi] using congrArg E heq)⟩
    · have hcommon := restrictedGas_source_adj_to_common M hM hadj
      exact ⟨E qb, hbCommon, E qi, hiCommon, Or.inr hcommon⟩
  · rintro ⟨p, hp, q, hq, hrel⟩
    obtain ⟨b, hb, rfl⟩ :=
      (isingContourToMatchingSector_support_iff n Θ₁ Θ₂ N M hM γ p).mp hp
    let qi := E.symm q
    have hqSource : ∃ b' : Bond, b' ∈ disagreementBonds I.1.1 ∧
        Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b' = qi :=
      (e102Transport_interfaceBond_iff_commonSupport M₀ I M hM qi).mpr (by
        have hqi : E qi = q := by dsimp [qi]; exact E.apply_symm_apply q
        rw [hqi]
        exact hq)
    rcases hqSource with ⟨b', hb', hclass⟩
    have hqb : E (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b) =
        (matchingCylinderPlaquetteMk P b : Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) := by
      change restrictedGasPlaquetteEquiv M hM _ = _
      exact restrictedGasPlaquetteEquiv_apply_mk M hM b
    have hqB' : E (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b') = q := by
      calc
        E (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b') = E qi :=
          congrArg E hclass
        _ = q := by dsimp [qi]; exact E.apply_symm_apply q
    rcases hrel with hsame | hadj
    · have hclass' : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b =
          Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b' := by
        apply E.injective
        have hsameE := hsame
        rw [← hqb] at hsameE
        exact hsameE.trans hqB'.symm
      exact ⟨b, hb, b', hb', Or.inl ((restrictedGas_samePlaquette_iff M hM b b').mpr
        ((restrictedGas_matchingPlaquette_eq_iff M hM b b').2 hclass'))⟩
    · have hgraph : (graph (contourSectorLattice n Θ₁ Θ₂ M)).Adj
          (E (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b))
          (E (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b')) := by
        rw [hqb, hqB']
        exact hadj
      change (matchingCylinderPlaquetteGraph P).Adj
        (matchingCylinderPlaquetteMk P b) (matchingCylinderPlaquetteMk P b') at hgraph
      change matchingCylinderPlaquetteMk P b ≠ matchingCylinderPlaquetteMk P b' ∧
        (matchingCylinderPlaquetteAdj P
            (matchingCylinderPlaquetteMk P b) (matchingCylinderPlaquetteMk P b') ∨
          matchingCylinderPlaquetteAdj P
            (matchingCylinderPlaquetteMk P b') (matchingCylinderPlaquetteMk P b)) at hgraph
      rcases hgraph.2 with hab | hba
      · exact ⟨b, hb, b', hb', Or.inr
          ((restrictedGas_cylinderPlaquetteAdj_iff M hM b b').mpr hab)⟩
      · exact ⟨b, hb, b', hb', Or.inr
          (e102Transport_cylinderPlaquetteAdj_symm
            ((restrictedGas_cylinderPlaquetteAdj_iff M hM b' b).mpr hba))⟩

/-- The interface-bad tuple predicate is the finite-support contact predicate on the
common carrier (eq. (6.42) [`eq:ising-U-clusters`]). -/
theorem isingUrsellTupleInterfaceContact_iff_common
    {n Θ₁ Θ₂ : ℕ+} (N M₀ : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M₀)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ N) :
    (∃ i, contourIncompatibleWithInterface (p.2 i) (disagreementBonds I.1.1)) ↔
      ClusterMeetsSupport matchingSectorUrsellTupleTouches
        (isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM p)
        (oneSheetInterfaceMatchingCylinderFiniteInterface
          n Θ₁ Θ₂ M₀ I M hM).support := by
  classical
  let K := isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM p
  let F := oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ M₀ I M hM
  constructor
  · rintro ⟨i, hbad⟩
    obtain ⟨q, hq, r, hr, hrel⟩ :=
      (isingContourInterfaceContact_iff_common N M₀ I M hM (p.2 i)).mp hbad
    have hqTuple : q ∈ matchingSectorUrsellTupleSupport K := by
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq⟩
    have htouch := (matchingSectorUrsellTupleTouches_iff K r).2
      ⟨q, hqTuple, hrel⟩
    exact ⟨r, hr, htouch⟩
  · rintro ⟨r, hr, hmeet⟩
    rcases (matchingSectorUrsellTupleTouches_iff K r).mp hmeet with
      ⟨q, hq, hrel⟩
    rcases Finset.mem_biUnion.mp hq with ⟨i, hi, hqi⟩
    exact ⟨i, (isingContourInterfaceContact_iff_common N M₀ I M hM (p.2 i)).mpr
      ⟨q, hqi, r, hr, hrel⟩⟩

/-- The finite normalized correction is the common-carrier potential restricted to the
finite-height image (§6.6.1 [`sec:ising-bubbles`]). -/
theorem isingNormalizedCorrection_eq_commonCutoffPotential
    {n Θ₁ Θ₂ : ℕ+} (N : ℕ) (β : ℝ)
    (I : ErasureInterface n Θ₁ Θ₂ N)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (hU : oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I =
      - (∑' p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ N,
        isingBadInterfaceClusterSummand β n Θ₁ Θ₂ N I p).re)
    (hAbs : Summable (clusterSummandAbs contoursIncompatible
      (isingPhysicalWeightComplex β n Θ₁ Θ₂ N))) :
    oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I =
      clusterPotentialAtCutoff (matchingSectorUrsellTupleTerm β)
        matchingSectorUrsellTupleTouches (matchingSectorUrsellTupleAdmitted M)
        (oneSheetInterfaceMatchingCylinderFiniteInterface
          n Θ₁ Θ₂ N I M hM).support N := by
  classical
  let C := MatchingSectorUrsellTuple n Θ₁ Θ₂ M
  let P := Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ N
  let f : P → C := isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM
  let S : Set C := {K | matchingSectorUrsellTupleAdmitted M N K = true}
  let g : P → S := fun p => ⟨f p, (matchingSectorUrsellTupleAdmitted_iff_isingImage
    M hM N (f p)).2 ⟨p, rfl⟩⟩
  have hginj : Function.Injective g := by
    intro p q hpq
    apply isingUrsellTupleToMatchingSector_injective n Θ₁ Θ₂ N M hM
    exact congrArg Subtype.val hpq
  have hgsurj : Function.Surjective g := by
    intro a
    obtain ⟨p, hp⟩ := (matchingSectorUrsellTupleAdmitted_iff_isingImage
      M hM N a.1).1 a.2
    refine ⟨p, ?_⟩
    apply Subtype.ext
    exact hp
  let e : P ≃ S := Equiv.ofBijective g ⟨hginj, hgsurj⟩
  let F := oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N I M hM
  have hbadSummable : Summable (isingBadInterfaceClusterSummand β n Θ₁ Θ₂ N I) := by
    apply Summable.of_norm
    apply hAbs.of_norm_bounded
    intro p
    by_cases hb : ∃ i, contourIncompatibleWithInterface
        (p.2 i) (disagreementBonds I.1.1)
    · simp [isingBadInterfaceClusterSummand, hb, clusterSummandAbs_eq_norm]
    · simp [isingBadInterfaceClusterSummand, hb]
      exact clusterSummandAbs_nonneg contoursIncompatible
        (isingPhysicalWeightComplex β n Θ₁ Θ₂ N) p
  have hsum :
      (∑' K : C, if matchingSectorUrsellTupleAdmitted M N K = true ∧
          ClusterMeetsSupport matchingSectorUrsellTupleTouches K F.support then
          matchingSectorUrsellTupleTerm β K else 0) =
        ∑' p : P, (isingBadInterfaceClusterSummand β n Θ₁ Θ₂ N I p).re := by
    let sourceF : P → ℝ := fun p =>
      (isingBadInterfaceClusterSummand β n Θ₁ Θ₂ N I p).re
    let commonF : S → ℝ := fun a =>
      if ClusterMeetsSupport matchingSectorUrsellTupleTouches a.1 F.support then
        matchingSectorUrsellTupleTerm β a.1 else 0
    have hpoint : ∀ p, commonF (g p) = sourceF p := by
      intro p
      by_cases hb : ∃ i, contourIncompatibleWithInterface
          (p.2 i) (disagreementBonds I.1.1)
      · have hc := (isingUrsellTupleInterfaceContact_iff_common
          N N I M hM p).mp hb
        change (if ClusterMeetsSupport matchingSectorUrsellTupleTouches
            (f p) F.support then matchingSectorUrsellTupleTerm β (f p) else 0) = _
        rw [if_pos hc]
        change matchingSectorUrsellTupleTerm β (f p) = _
        rw [matchingSectorUrsellTupleTerm_eq_isingClusterSummand_re]
        change (clusterSummand contoursIncompatible
          (isingPhysicalWeightComplex β n Θ₁ Θ₂ N) p).re =
          (if ∃ i, contourIncompatibleWithInterface
            (p.2 i) (disagreementBonds I.1.1) then
              clusterSummand contoursIncompatible
                (isingPhysicalWeightComplex β n Θ₁ Θ₂ N) p else 0).re
        rw [if_pos hb]
      · have hc : ¬ ClusterMeetsSupport matchingSectorUrsellTupleTouches
          (f p) F.support := by
          intro hc
          exact hb ((isingUrsellTupleInterfaceContact_iff_common
            N N I M hM p).mpr hc)
        change (if ClusterMeetsSupport matchingSectorUrsellTupleTouches
            (f p) F.support then matchingSectorUrsellTupleTerm β (f p) else 0) = _
        rw [if_neg hc]
        change 0 =
          (if ∃ i, contourIncompatibleWithInterface
            (p.2 i) (disagreementBonds I.1.1) then
              clusterSummand contoursIncompatible
                (isingPhysicalWeightComplex β n Θ₁ Θ₂ N) p else 0).re
        rw [if_neg hb]
        simp
    have hsubtype :
        (∑' a : S, commonF a) =
          ∑' K : C, if matchingSectorUrsellTupleAdmitted M N K = true ∧
            ClusterMeetsSupport matchingSectorUrsellTupleTouches K F.support then
            matchingSectorUrsellTupleTerm β K else 0 := by
      change (∑' a : {K : C // K ∈
          ({K : C | matchingSectorUrsellTupleAdmitted M N K = true} : Set C)},
        if ClusterMeetsSupport matchingSectorUrsellTupleTouches a.1 F.support then
          matchingSectorUrsellTupleTerm β a.1 else 0) = _
      have hts := tsum_subtype
        ({K : C | matchingSectorUrsellTupleAdmitted M N K = true} : Set C)
        (fun K : C => if ClusterMeetsSupport matchingSectorUrsellTupleTouches
          K F.support then matchingSectorUrsellTupleTerm β K else 0)
      calc
        _ = ∑' K : C,
            ({K : C | matchingSectorUrsellTupleAdmitted M N K = true} : Set C).indicator
              (fun K => if ClusterMeetsSupport matchingSectorUrsellTupleTouches
                K F.support then matchingSectorUrsellTupleTerm β K else 0) K := hts
        _ = ∑' K : C,
            if matchingSectorUrsellTupleAdmitted M N K = true then
              (if ClusterMeetsSupport matchingSectorUrsellTupleTouches
                K F.support then matchingSectorUrsellTupleTerm β K else 0) else 0 := by
          apply tsum_congr
          intro K
          by_cases ha : matchingSectorUrsellTupleAdmitted M N K = true
          · simp [Set.indicator_apply, ha]
          · simp [Set.indicator_apply, ha]
        _ = _ := by
          apply tsum_congr
          intro K
          by_cases ha : matchingSectorUrsellTupleAdmitted M N K = true
          · by_cases hc : ClusterMeetsSupport matchingSectorUrsellTupleTouches K F.support
            · simp [ha, hc]
            · simp [ha, hc]
          · simp [ha]
    calc
      _ = ∑' a : S, commonF a := hsubtype.symm
      _ = ∑' p : P, commonF (g p) := (Equiv.tsum_eq e commonF).symm
      _ = ∑' p : P, sourceF p := by
        apply tsum_congr
        exact hpoint
  have hreal :
      (∑' p : P, isingBadInterfaceClusterSummand β n Θ₁ Θ₂ N I p).re =
        ∑' p : P, (isingBadInterfaceClusterSummand β n Θ₁ Θ₂ N I p).re := by
    rw [Complex.re_tsum hbadSummable]
  rw [hU, hreal, clusterPotentialAtCutoff]
  exact congrArg Neg.neg hsum.symm

/-- The frozen rooted input supplies weak-activity cluster summability in each finite cylinder.
This is the summability half needed to pass its rooted estimates through the carrier exhaustion. -/
private theorem restrictedGasWeakClusterSummandSummable (hP : RootedPolymerConvergenceInput) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (N : ℕ),
        Summable (clusterSummandAbs contoursIncompatible
          (isingPolymerWeightComplex β n Θ₁ Θ₂ N)) := by
  obtain ⟨β₀, hβ₀, hbudget⟩ := isingContour_KPCriterion
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ N
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ N) := isingContours_finite n Θ₁ Θ₂ N
  letI : Fintype (IsingContour n Θ₁ Θ₂ N) := Fintype.ofFinite _
  letI : Countable (IsingContour n Θ₁ Θ₂ N) := inferInstance
  have hKP : rootedKPCondition contoursIncompatible
      (isingPolymerWeightComplex β n Θ₁ Θ₂ N)
      (isingPolymerSize n Θ₁ Θ₂ N) := by
    change ∀ γ, (∑' δ, if contoursIncompatible δ γ then
      ‖isingPolymerWeightComplex β n Θ₁ Θ₂ N δ‖ *
        Real.exp (isingPolymerSize n Θ₁ Θ₂ N δ) else 0) ≤ _
    intro γ
    rw [tsum_fintype]
    have hsum := hbudget β hβ n Θ₁ Θ₂ N γ
    have hEq : (∑ δ : IsingContour n Θ₁ Θ₂ N,
        if contoursIncompatible δ γ then
          ‖isingPolymerWeightComplex β n Θ₁ Θ₂ N δ‖ *
            Real.exp (isingPolymerSize n Θ₁ Θ₂ N δ) else 0) =
      ∑ δ ∈ incompatibleContours n Θ₁ Θ₂ N γ,
        |isingPolymerWeight β n Θ₁ Θ₂ N δ| *
          Real.exp (isingPolymerSize n Θ₁ Θ₂ N δ) := by
      calc
        _ = ∑ δ : IsingContour n Θ₁ Θ₂ N,
            if contoursIncompatible γ δ then
              ‖isingPolymerWeightComplex β n Θ₁ Θ₂ N δ‖ *
                Real.exp (isingPolymerSize n Θ₁ Θ₂ N δ) else 0 := by
              apply Finset.sum_congr rfl
              intro δ hδ
              by_cases h : contoursIncompatible γ δ
              · have hs : contoursIncompatible δ γ :=
                  e102Transport_contoursIncompatible_symm n Θ₁ Θ₂ N h
                simp [h, hs]
              · have hs : ¬ contoursIncompatible δ γ := by
                  intro hs
                  exact h (e102Transport_contoursIncompatible_symm n Θ₁ Θ₂ N hs)
                simp [h, hs]
        _ = ∑ δ ∈ incompatibleContours n Θ₁ Θ₂ N γ,
            |isingPolymerWeight β n Θ₁ Θ₂ N δ| *
              Real.exp (isingPolymerSize n Θ₁ Θ₂ N δ) := by
              simp [incompatibleContours, isingPolymerWeightComplex,
                isingPolymerWeight, isingPolymerSize, Finset.sum_filter,
                Complex.norm_exp, Complex.ofReal_re,
                abs_of_nonneg (Real.exp_nonneg _)]
    rw [hEq]
    simpa [isingPolymerSize] using hsum
  have hsum : Summable (fun γ : IsingContour n Θ₁ Θ₂ N =>
      ‖isingPolymerWeightComplex β n Θ₁ Θ₂ N γ‖ *
        Real.exp (isingPolymerSize n Θ₁ Θ₂ N γ)) := by
    convert isingContour_weightedActivity_summable n Θ₁ Θ₂ N β using 1
    ext γ
    change ‖(Real.exp (-(3 * β / 4) *
        (contourArea n Θ₁ Θ₂ N γ : ℝ)) : ℂ)‖ *
        Real.exp (contourArea n Θ₁ Θ₂ N γ : ℝ) =
      |Real.exp (-(3 * β / 4) * (contourArea n Θ₁ Θ₂ N γ : ℝ))| *
        Real.exp (contourArea n Θ₁ Θ₂ N γ : ℝ)
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hapos : ∀ γ : IsingContour n Θ₁ Θ₂ N,
      0 < isingPolymerSize n Θ₁ Θ₂ N γ := by
    intro γ
    change 0 < (contourArea n Θ₁ Θ₂ N γ : ℝ)
    exact_mod_cast e102Transport_contourArea_pos' n Θ₁ Θ₂ N γ
  have hsymm : ∀ γ γ' : IsingContour n Θ₁ Θ₂ N,
      contoursIncompatible γ γ' → contoursIncompatible γ' γ := by
    intro γ γ' h
    exact e102Transport_contoursIncompatible_symm n Θ₁ Θ₂ N h
  have hresult := hP (IsingContour n Θ₁ Θ₂ N) contoursIncompatible
    (isingPolymerWeightComplex β n Θ₁ Θ₂ N)
    (isingPolymerSize n Θ₁ Θ₂ N)
    (fun γ => e102Transport_contoursIncompatible_refl n Θ₁ Θ₂ N γ)
    hsymm hapos hsum hKP
  exact hresult.1

/-- The rooted weak-activity estimate transports to each anchor of the common carrier by
finite-height exhaustion (§6.6.1 [`sec:ising-bubbles`]). -/
theorem matchingSectorAnchoredClusters_of_ising
    (hP : RootedPolymerConvergenceInput) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ ∃ hβ₀ : 0 < β₀,
      ∀ β : ℝ, ∀ (hβ : β₀ ≤ β),
        ∀ {n Θ₁ Θ₂ : ℕ+}
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
          (x : Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
          Summable (fun K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M =>
            if matchingSectorUrsellTupleTouches K x = true then
              |matchingSectorUrsellTupleTerm β K| * Real.exp
                (matchingSectorUrsellTupleReserveExponent β
                  (le_trans (le_of_lt hβ₀) hβ) K : ℝ)
            else 0) ∧
          (∑' K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M,
            if matchingSectorUrsellTupleTouches K x = true then
              |matchingSectorUrsellTupleTerm β K| * Real.exp
                (matchingSectorUrsellTupleReserveExponent β
                  (le_trans (le_of_lt hβ₀) hβ) K : ℝ)
            else 0) ≤ C * Real.exp (-c * β) := by
  classical
  obtain ⟨C, c, β₀, hC, hc, hβ₀, hanchored⟩ :=
    ising_anchored_clusters_summable hP
  refine ⟨C, c, β₀, hC, hc, ⟨hβ₀, ?_⟩⟩
  intro β hβ n Θ₁ Θ₂ M hM x
  have hβA' : β₀ ≤ β := hβ
  have hβnonneg : 0 ≤ β := le_trans (le_of_lt hβ₀) hβA'
  let E := restrictedGasCommonPlaquetteEquiv M hM
  let q : CylinderPlaquetteQuotient n Θ₁ Θ₂ := E.symm x
  let commonF : MatchingSectorUrsellTuple n Θ₁ Θ₂ M → ℝ := fun K =>
    if matchingSectorUrsellTupleTouches K x = true then
      |matchingSectorUrsellTupleTerm β K| * Real.exp
        (matchingSectorUrsellTupleReserveExponent β hβnonneg K : ℝ)
    else 0
  have hcommonNonneg : ∀ K, 0 ≤ commonF K := by
    intro K
    dsimp [commonF]
    split_ifs <;> positivity
  have hfinite : ∀ s : Finset (MatchingSectorUrsellTuple n Θ₁ Θ₂ M),
      ∑ K ∈ s, commonF K ≤ C * Real.exp (-c * β) := by
    intro s
    have heventually : ∀ᶠ N : ℕ in atTop,
        ∀ K ∈ s, matchingSectorUrsellTupleAdmitted M N K = true := by
      induction s using Finset.induction_on with
      | empty =>
          filter_upwards [] with N
          intro K hK
          simp at hK
      | @insert K s hKs ih =>
          filter_upwards
            [matchingSectorUrsellTuple_eventually_admitted M hM K, ih] with N hK hrest
          intro K' hK'
          rcases Finset.mem_insert.mp hK' with hEq | htail
          · subst K'
            exact hK
          · exact hrest K' htail
    rcases heventually.exists with ⟨N, hN⟩
    let P := Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ N
    let pick : {K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M // K ∈ s} → P := fun a =>
      Classical.choose ((matchingSectorUrsellTupleAdmitted_iff_isingImage M hM N a.1).1
        (hN a.1 a.2))
    have hpick (a : {K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M // K ∈ s}) :
        isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM (pick a) = a.1 :=
      Classical.choose_spec ((matchingSectorUrsellTupleAdmitted_iff_isingImage M hM N a.1).1
        (hN a.1 a.2))
    have hinj : Function.Injective pick := by
      intro a b hab
      apply Subtype.ext
      calc
        a.1 = isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM (pick a) := (hpick a).symm
        _ = isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM (pick b) := congrArg _ hab
        _ = b.1 := hpick b
    let sourceF : P → ℝ := fun p => isingAnchoredClusterSummandAbs β n Θ₁ Θ₂ N q p
    let t : Finset P := Finset.univ.image pick
    have hsourceNonneg : ∀ p, 0 ≤ sourceF p := by
      intro p
      by_cases ht : ∃ i, contourTouchesPlaquette N q (p.2 i)
      · simp [sourceF, isingAnchoredClusterSummandAbs, ht]
        exact clusterSummandAbs_nonneg contoursIncompatible
          (isingPolymerWeightComplex β n Θ₁ Θ₂ N) p
      · simp [sourceF, isingAnchoredClusterSummandAbs, ht]
    have hSourceAtQ := hanchored β hβA' n Θ₁ Θ₂ N q
    have hsourceSummable : Summable sourceF := by
      simpa [sourceF] using hSourceAtQ.1
    have hsumCompare :
        (∑ a : {K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M // K ∈ s}, commonF a.1) ≤
          ∑ a : {K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M // K ∈ s}, sourceF (pick a) := by
      apply Finset.sum_le_sum
      intro a ha
      have hle := matchingSectorAnchoredReserveAbs_le_ising
        M hM N β hβnonneg (pick a) q
      simpa [commonF, sourceF, E, q, hpick a] using hle
    have hsumImage :
        (∑ a : {K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M // K ∈ s}, sourceF (pick a)) =
          ∑ p ∈ t, sourceF p := by
      change (∑ a ∈ Finset.univ, sourceF (pick a)) =
        ∑ p ∈ Finset.univ.image pick, sourceF p
      rw [← Finset.sum_image (fun a ha b hb hab => hinj hab)]
    have hsourceBound : (∑ p ∈ t, sourceF p) ≤ C * Real.exp (-c * β) := by
      calc
        _ ≤ ∑' p : P, sourceF p :=
          hsourceSummable.sum_le_tsum t (fun p hp => hsourceNonneg p)
        _ ≤ C * Real.exp (-c * β) := by simpa [sourceF] using hSourceAtQ.2
    have hattach :
        (∑ K ∈ s, commonF K) =
          ∑ a : {K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M // K ∈ s}, commonF a.1 := by
      simpa using (Finset.sum_attach s commonF).symm
    rw [hattach]
    exact hsumCompare.trans (hsumImage ▸ hsourceBound)
  have hsum : Summable commonF := summable_of_sum_le hcommonNonneg hfinite
  refine ⟨?_, ?_⟩
  · simpa [commonF, hβnonneg] using hsum
  · simpa [commonF, hβnonneg] using Real.tsum_le_of_sum_le hcommonNonneg hfinite

private theorem matchingSectorDropReserveAnchor {C X : Type*} [Countable C]
    (term : C → ℝ) (touches : C → X → Bool) (reserveExponent : C → NNReal)
    (ε : ℝ)
    (hAnchored : ∀ x : X,
      Summable (fun c => if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ∧
      (∑' c, if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ≤ ε) :
    ∀ x : X,
      Summable (fun c => if touches c x = true then |term c| else 0) ∧
      (∑' c, if touches c x = true then |term c| else 0) ≤ ε := by
  intro x
  let g : C → ℝ := fun c => if touches c x = true then |term c| else 0
  let f : C → ℝ := fun c => if touches c x = true then
    |term c| * Real.exp (reserveExponent c : ℝ) else 0
  have hgnonneg : ∀ c, 0 ≤ g c := by
    intro c
    by_cases h : touches c x = true <;> simp [g, h]
  have hgf : ∀ c, g c ≤ f c := by
    intro c
    by_cases h : touches c x = true
    · have hreserve : 1 ≤ Real.exp (reserveExponent c : ℝ) := by
        apply Real.one_le_exp
        exact_mod_cast (reserveExponent c).property
      simp only [g, f, if_pos h]
      simpa using mul_le_mul_of_nonneg_left hreserve (abs_nonneg (term c))
    · simp [g, f, h]
  have hsum : Summable g := Summable.of_nonneg_of_le hgnonneg hgf (hAnchored x).1
  exact ⟨hsum, (hsum.tsum_le_tsum hgf (hAnchored x).1).trans (hAnchored x).2⟩

private theorem matchingSectorFiniteSupportSum_summable
    {C X : Type*} [Countable C] [DecidableEq X]
    (S : Finset X) (g : X → C → ℝ)
    (hg : ∀ x ∈ S, Summable (g x)) :
    Summable (fun c => S.sum (fun x => g x c)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
      have hS : ∀ y ∈ S, Summable (g y) := fun y hy => hg y (Finset.mem_insert_of_mem hy)
      simpa only [Finset.sum_insert hx] using
        (hg x (Finset.mem_insert_self x S)).add (ih hS)

/-- Rooted anchor summability and the quarter-mass reserve imply the common-carrier absolute
cluster convergence required in the restricted-gas assembly (§6.6.1 [`sec:ising-bubbles`]). -/
theorem matchingSectorClusterConvergence_of_anchored
    {C X : Type*} [Countable C] [DecidableEq X]
    (term : C → ℝ) (touches : C → X → Bool) (reserveExponent : C → NNReal)
    (ε : ℝ)
    (hAnchored : ∀ x : X,
      Summable (fun c => if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ∧
      (∑' c, if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ≤ ε) :
    ∀ S : Finset X,
      Summable (fun c => if ClusterMeetsSupport touches c S then term c else 0) ∧
      Summable (fun c => if ClusterMeetsSupport touches c S then |term c| else 0) := by
  classical
  intro S
  have hplain := matchingSectorDropReserveAnchor term touches reserveExponent ε hAnchored
  let g : X → C → ℝ := fun x c => if touches c x = true then |term c| else 0
  have hsum : Summable (fun c => S.sum (fun x => g x c)) :=
    matchingSectorFiniteSupportSum_summable S g (fun x hx => (hplain x).1)
  have hmajor : ∀ c,
      (if ClusterMeetsSupport touches c S then |term c| else 0) ≤
        S.sum (fun x => g x c) := by
    intro c
    by_cases hmeet : ClusterMeetsSupport touches c S
    · rcases hmeet with ⟨x, hx, htouch⟩
      calc
        (if ClusterMeetsSupport touches c S then |term c| else 0) = |term c| := if_pos ⟨x, hx, htouch⟩
        _ = g x c := by simp [g, htouch]
        _ ≤ S.sum (fun y => g y c) := Finset.single_le_sum
          (f := fun y => g y c) (fun y hy => by
            dsimp [g]
            split_ifs <;> positivity) (a := x) hx
    · simp only [if_neg hmeet]
      exact Finset.sum_nonneg fun x hx => by
        dsimp [g]
        split_ifs <;> positivity
  have hAbs : Summable (fun c => if ClusterMeetsSupport touches c S then |term c| else 0) :=
    Summable.of_nonneg_of_le (fun c => by split_ifs <;> positivity) hmajor hsum
  have hSigned : Summable (fun c => if ClusterMeetsSupport touches c S then term c else 0) := by
    apply Summable.of_norm
    convert hAbs using 1
    ext c
    by_cases h : ClusterMeetsSupport touches c S <;> simp [h, Real.norm_eq_abs]
  exact ⟨hSigned, hAbs⟩


end TiltedIsing.Impl.Ising

end
