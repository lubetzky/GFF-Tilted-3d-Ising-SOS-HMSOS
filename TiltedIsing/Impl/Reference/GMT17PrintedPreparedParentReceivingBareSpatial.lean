-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePacket
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquettePairSum
import all TiltedIsing.Impl.Reference.GMT17NativePlaneBareKernels
import Mathlib.Tactic

/-! # Physical translation of the complete unary bare coefficient -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG

private theorem bareSpatial_reindex_of_pos {n : ℕ} (hn : 0 < n)
    (y : Fin n → Position) (α : Fin n → Fin 4) (B : (Fin n → Position) → ℂ) :
    let F (t : Position) := if ∀ i, chartSiteParity (t + y i) = ((α i).val % 2 : ℕ) then
      B (fun i => chartSiteCell (t + y i)) else 0
    let G (x : Fin n → Position) :=
      (∑' t : Position, if ∀ i, t + y i = chartCellSite (α i) (x i) then
        (1 : ℂ) else 0) * B x
    (∑' x, G x) = (∑' t, F t) ∧ (Summable G ↔ Summable F) := by
  cases n with
  | zero => omega
  | succ n => exact printedPreparedBareSpatial_reindex y α B

/-- Against a summable joint weight on the original occurrence
positions, the entire bare contour coefficient can be moved to the
physical anchor with its original signed order. The weight is allowed
to contain the complete fast determinant and all retained packets. -/
theorem printedPreparedBareTerm_weighted_tsum_of_summable
    (a : ℝ) (e : BareEndpoint) :
    let n := 2 * (e.degree + 1)
    ∀ (α : Fin n → Fin 4) (B : (Fin n → Position) → ℂ),
      (∀ σ : Equiv.Perm (Fin n), Summable (fun t : Position =>
        B (fun i => chartSiteCell (t + e.sites (σ i))) *
          ∏ i, chartConstantSiteVector (t + e.sites (σ i)) (α i))) →
      (∑' x : Fin n → Position, (printedPreparedBareTerm a e).value n
        (fun i => (α i, JetMultiIndex.zero)) x * B x) =
        e.activity a * ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
          ∑' t : Position, B (fun i => chartSiteCell (t + e.sites (σ i))) *
            ∏ i, chartConstantSiteVector (t + e.sites (σ i)) (α i) := by
  intro n α B hB
  let F (σ : Equiv.Perm (Fin n)) (t : Position) :=
    B (fun i => chartSiteCell (t + e.sites (σ i))) *
      ∏ i, chartConstantSiteVector (t + e.sites (σ i)) (α i)
  let C (x : Fin n → Position) := B x * ∏ i, chartCellWeight (α i) (x i)
  let G (σ : Equiv.Perm (Fin n)) (x : Fin n → Position) :=
    (∑' t : Position, if ∀ i, t + e.sites (σ i) = chartCellSite (α i) (x i) then
      (1 : ℂ) else 0) * C x
  have hn : 0 < n := by dsimp [n]; omega
  have hG (σ : Equiv.Perm (Fin n)) :
      (∑' x, G σ x) = (∑' t, F σ t) ∧ Summable (G σ) := by
    let p (t : Position) := ∀ i, chartSiteParity (t + e.sites (σ i)) = ((α i).val % 2 : ℕ)
    have h := bareSpatial_reindex_of_pos hn (e.sites ∘ σ) α C
    have hF (t : Position) :
        (if p t then C (fun i => chartSiteCell (t + e.sites (σ i))) else 0) = F σ t := by
      by_cases ht : p t
      · rw [ite_eq_left ht]
        unfold C F
        apply congrArg (B (fun i => chartSiteCell (t + e.sites (σ i))) * ·)
        exact Finset.prod_congr rfl fun i _ => (ite_eq_left (ht i)).symm
      · rw [ite_eq_right ht]
        obtain ⟨i, hi⟩ := not_forall.mp ht
        unfold F
        have hz : chartConstantSiteVector (t + e.sites (σ i)) (α i) = 0 := ite_eq_right hi
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
    change (∑' x, G σ x) = (∑' t, if p t then C (fun i => chartSiteCell (t + e.sites (σ i)))
        else 0) ∧
      (Summable (G σ) ↔ Summable (fun t => if p t then
        C (fun i => chartSiteCell (t + e.sites (σ i))) else 0)) at h
    simp only [hF] at h
    exact ⟨h.1, h.2.mpr (hB σ)⟩
  have hsites : Function.Injective e.sites := by
    cases e with
    | plaquette => change Function.Injective plaquetteOffset; decide
    | contour b m => exact contourOffset_injective b (m + 3)
  have hpoint (x : Fin n → Position) :
      (printedPreparedBareTerm a e).value n (fun i => (α i, JetMultiIndex.zero)) x * B x =
        e.activity a * ∑ σ, (Equiv.Perm.sign σ : ℂ) * G σ x := by
    rw [printedPreparedBareTerm_eq_translatedPermutations a e hsites α x,
      mul_assoc, mul_assoc, Finset.sum_mul]
    apply congrArg (e.activity a * ·)
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold G C
    ring
  simp only [hpoint, tsum_mul_left]
  rw [Summable.tsum_finsetSum (fun σ _ => (hG σ).2.mul_left (Equiv.Perm.sign σ : ℂ))]
  simp only [tsum_mul_left, fun σ => (hG σ).1, F]

end TiltedIsing.Impl.Reference.GMT17Printed
