-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeRows
import Mathlib.Tactic

/-! # Rooting all labelled source images on the original planar tuple -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical ENNReal

/-- For a fixed tuple and allocation, every non-root relative image
is recoverable from its incident labelled planar edge. Repeated
sources owned by either the same or different endpoints are included. -/
noncomputable def vacuumFirstChange_planarImageEmbedding
    (T : RGTorusShape) {k m : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (owner : Fin (m+1) → Fin k) (p : Fin k → TorusFirstTreesPlanarInput) :
    {u : VacuumPlanarTuple T e owner // u.val.1 = p} ↪
      (∀ l : Fin m, {a // a ∈ (p (owner l.succ)).edges}) := by
  let f (u : {u : VacuumPlanarTuple T e owner // u.val.1 = p}) (l : Fin m) :
      {a // a ∈ (p (owner l.succ)).edges} :=
    ⟨torusFirstStepSourceEdge (vacuumLiftedSourceEdge T e u.val.val.2 l.succ), by
      have h := congrArg (fun v => (v (owner l.succ)).edges) u.property
      exact h ▸ u.val.property.1 l.succ⟩
  refine ⟨f,fun u v h => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext (u.property.trans v.property.symm) ?_
  funext l
  have he := congrArg (fun g => (g l).val.1.1) h
  change (e l.succ).1 + (u.val.val.2 l).val = (e l.succ).1 + (v.val.val.2 l).val at he
  exact Subtype.ext (add_left_cancel he)

/-- Sum the source images over one fixed allocation before summing
endpoint tuples. The root is the first source, and each other label
costs an incident edge in its own allocated endpoint. -/
theorem vacuumFirstChange_planarImageFibre_le
    (T : RGTorusShape) {k m : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (owner : Fin (m+1) → Fin k) (p : Fin k → TorusFirstTreesPlanarInput) (A : ℝ≥0∞) :
    (∑' _ : {u : VacuumPlanarTuple T e owner // u.val.1 = p}, A) ≤
      A * (if blackVertex (e 0).1 ∈ (p (owner 0)).support then 1 else 0) *
        ∏ l : Fin m, ((p (owner l.succ)).edges.card : ℝ≥0∞) := by
  by_cases h : blackVertex (e 0).1 ∈ (p (owner 0)).support
  · calc
      _ ≤ ∑' _ : (∀ l : Fin m, {a // a ∈ (p (owner l.succ)).edges}), A :=
        ENNReal.tsum_comp_le_tsum_of_injective
          (vacuumFirstChange_planarImageEmbedding T e owner p).injective _
      _ = _ := by
        rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_pi,nsmul_eq_mul]
        simp only [h,ite_true,mul_one,Nat.cast_prod,Fintype.card_coe,mul_comm]
  · have hn (u : {u : VacuumPlanarTuple T e owner // u.val.1 = p}) : False := by
      apply h
      have hx : torusFirstStepSourceEdge (e 0) ∈ (p (owner 0)).edges := by
        rw [← u.property]
        simpa [vacuumLiftedSourceEdge] using u.val.property.1 0
      exact ((p (owner 0)).edges_spec hx).2.2.1
    rw [ENNReal.tsum_eq_zero.mpr (fun u => (hn u).elim)]
    exact bot_le

/-- Root and count the relative images at a fixed connected order
and allocation. The retained factors allow the endpoint weights to
absorb each incidence using its own source factorial. -/
theorem vacuumFirstChange_planarAllocated_root_le
    (T : RGTorusShape) {k m : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (owner : Fin (m+1) → Fin k) (A : (Fin k → TorusFirstTreesPlanarInput) → ℝ≥0∞) :
    (∑' u : VacuumPlanarTuple T e owner, A u.val.1) ≤
      ∑' p : Fin k → TorusFirstTreesPlanarInput,
        A p * (if blackVertex (e 0).1 ∈ (p (owner 0)).support then 1 else 0) *
          ∏ l : Fin m, ((p (owner l.succ)).edges.card : ℝ≥0∞) := by
  rw [← ENNReal.tsum_fiberwise (fun u : VacuumPlanarTuple T e owner => A u.val.1)
    (fun u => u.val.1)]
  apply ENNReal.tsum_le_tsum
  intro p
  have h (u : {u : VacuumPlanarTuple T e owner // u.val.1 = p}) : A u.val.val.1 = A p :=
    congrArg A u.property
  change (∑' u : {u : VacuumPlanarTuple T e owner // u.val.1 = p}, A u.val.val.1) ≤ _
  exact (tsum_congr h).le.trans (vacuumFirstChange_planarImageFibre_le T e owner p (A p))

/-- A linear size reserve pays all choices of source incidences at
one endpoint with exactly one factorial for its allocated labels. -/
theorem vacuumFirstChange_edgeChoices_le_sourceReserve
    (n m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (n : ℝ)^m ≤ Real.exp (δ*n) * (m.factorial : ℝ) * (δ⁻¹)^m := by
  have hfac : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (δ*n)
    (mul_nonneg hδ.le (Nat.cast_nonneg n)) m)
  rw [mul_pow] at h
  have hp := mul_le_mul_of_nonneg_right h (pow_nonneg (inv_nonneg.mpr hδ.le) m)
  calc
    _ = (δ^m * (n : ℝ)^m) * (δ⁻¹)^m := by
      rw [mul_comm (δ^m), mul_assoc, ← mul_pow, mul_inv_cancel₀ hδ.ne',
        one_pow,mul_one]
    _ ≤ _ := hp

end TiltedIsing.Impl.RG.Packet3

