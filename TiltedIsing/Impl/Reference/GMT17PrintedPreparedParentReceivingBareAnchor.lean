-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareSpatial
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquette
import Mathlib.Tactic

/-! # The bare physical anchor with the actual fast determinant and retained packets -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG

private theorem bareMatrix_det_norm_le {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℂ) (B : ℝ) (hM : ∀ i j, ‖M i j‖ ≤ B) :
    ‖M.det‖ ≤ (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * B ^ m := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), B ^ m := by
      refine Finset.sum_le_sum fun σ _ => ?_
      have hσ : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
        rcases Int.isUnit_iff.mp (Equiv.Perm.sign σ).isUnit with h | h <;> simp [h]
      simp only [norm_mul, hσ, norm_prod, one_mul]
      calc
        _ ≤ ∏ _ : Fin m, B :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hM _ _)
        _ = _ := by simp
    _ = _ := by simp [nsmul_eq_mul]

private theorem bareAnchor_packet_value (D : InfraredShellData) {p : ℕ}
    (q : Probe 1 (p + 1)) (i : Fin (p + 1)) (f : Fin 4) (x : Position) (hf : f = q.color i)
    (hx : chartSiteParity x = ((f.val % 2 : ℕ) : ℤ)) :
    (preparedParentCellProbe D q).jetValue i (f, JetMultiIndex.zero) (chartSiteCell x) =
      packetAt (q.packet i) (x - chartCellSite (q.color i) 0) := by
  subst f
  have hsite := chartCellSite_siteCell hx
  have H := bareCellPacket_at_site D (j := 1) le_rfl (q.packet i) (q.color i) (chartSiteCell x)
  rw [hsite] at H
  simpa only [JetLowFamily.jetValue, JetLowFunction.jet_zero, preparedParentCellProbe, ite_true, jetShellSite] using H

private theorem bareAnchor_product_bound {n p : ℕ} (retained : Fin p ↪ Fin n)
    (W : Fin n → ℂ) (f : Fin p → ℂ) (hW : ∀ i, ‖W i‖ ≤ 1) :
    ‖(∏ i : Fin p, f i) * ∏ j, W j‖ ≤ ‖∏ i, W (retained i) * f i‖ := by
  have h : (∏ j, ‖W j‖) ≤ ∏ i : Fin p, ‖W (retained i)‖ := by
    calc
      _ ≤ ∏ j ∈ Finset.univ.map retained, ‖W j‖ :=
        Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
          (fun _ _ => norm_nonneg _) (fun j _ _ => hW j)
      _ = _ := by rw [Finset.prod_map]
  simp only [norm_mul, norm_prod, Finset.prod_mul_distrib]
  rw [mul_comm (∏ i, ‖W (retained i)‖)]
  exact mul_le_mul_of_nonneg_left h (Finset.prod_nonneg (fun _ _ => norm_nonneg _))

private theorem bareDetPacket_anchor_summable (D : InfraredShellData) {n p : ℕ}
    (retained : Fin (p + 1) ↪ Fin n) (q : Probe 1 (p + 1)) (α : Fin n → Fin 4)
    (hColour : ∀ i, α (retained i) = q.color i) (y : Fin n → Position)
    (H : (Fin n → Position) → ℂ) (C : ℝ) (hC : 0 ≤ C) (hH : ∀ x, ‖H x‖ ≤ C) :
    let x (t : Position) (i : Fin n) := chartSiteCell (t + y i)
    Summable (fun t : Position => (H (x t) *
      ∏ i, (preparedParentCellProbe D q).jetValue i
        (α (retained i), JetMultiIndex.zero) (x t (retained i))) *
          ∏ i, chartConstantSiteVector (t + y i) (α i)) := by
  intro x
  let c (t : Position) (i : Fin n) := chartConstantSiteVector (t + y i) (α i)
  let f (t : Position) (i : Fin (p + 1)) :=
    packetAt (q.packet i) (t + y (retained i) - chartCellSite (q.color i) 0)
  let W (t : Position) := ∏ i, c t (retained i) * f t i
  let L (t : Position) := (H (x t) *
    ∏ i, (preparedParentCellProbe D q).jetValue i
      (α (retained i), JetMultiIndex.zero) (x t (retained i))) * ∏ i, c t i
  have hpack : Summable (fun t => C * ‖W t‖) := by
    simpa only [W, c, hColour, f] using
      (bareTranslatedPacket_summable q (fun i => y (retained i))).mul_left C
  have hL (t : Position) : ‖L t‖ ≤ C * ‖W t‖ := by
    by_cases ht : ∀ i, chartSiteParity (t + y i) = ((α i).val % 2 : ℕ)
    · have hf (i : Fin (p + 1)) :
          (preparedParentCellProbe D q).jetValue i (α (retained i), JetMultiIndex.zero)
            (x t (retained i)) = f t i :=
        bareAnchor_packet_value D q i _ _ (hColour i) (ht (retained i))
      have hbound := bareAnchor_product_bound retained (c t) (f t)
        (fun i => chartConstantSiteVector_norm_le _ _)
      calc
        _ = ‖H (x t)‖ * ‖(∏ i, f t i) * ∏ j, c t j‖ := by
          change ‖(H (x t) * ∏ i, (preparedParentCellProbe D q).jetValue i
            (α (retained i), JetMultiIndex.zero) (x t (retained i))) * ∏ j, c t j‖ = _
          simp only [hf, mul_assoc, norm_mul]
        _ ≤ C * ‖W t‖ := mul_le_mul (hH _) hbound (norm_nonneg _) hC
    · obtain ⟨i, hi⟩ := not_forall.mp ht
      have hzero : c t i = 0 := ite_eq_right hi
      have hprod : (∏ j, c t j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hzero
      change ‖(H (x t) * ∏ i, (preparedParentCellProbe D q).jetValue i
        (α (retained i), JetMultiIndex.zero) (x t (retained i))) * ∏ j, c t j‖ ≤ _
      rw [hprod, mul_zero, norm_zero]
      exact mul_nonneg hC (norm_nonneg _)
  exact (hpack.of_nonneg_of_le (g := fun t => ‖L t‖) (fun _ => norm_nonneg _) hL).of_norm

/-- A fixed complete charge row of the bare unary packet can be moved
to both physical starts with its original fast determinant and retained
packets. The retained charges are the charges selected by the test.
The first retained packet and the product-top Gram bound supply the
absolute anchor summability used in the reindexing. -/
theorem printedPreparedBareTerm_detPacket_tsum (D : InfraredShellData)
    (a : ℝ) (e : BareEndpoint) {m p : ℕ}
    (b w : Fin m → Fin (2 * (e.degree + 1)))
    (retained : Fin (p + 1) ↪ Fin (2 * (e.degree + 1)))
    (q : Probe 1 (p + 1)) (α : Fin (2 * (e.degree + 1)) → Fin 4)
    (hColour : ∀ i, α (retained i) = q.color i) :
    let n := 2 * (e.degree + 1)
    let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
    let B (x : Fin n → Position) :=
      (Matrix.of fun i j => g ((α (b i), JetMultiIndex.zero), x (b i))
        ((α (w j), JetMultiIndex.zero), x (w j))).det *
        ∏ i, (preparedParentCellProbe D q).jetValue i
          (α (retained i), JetMultiIndex.zero) (x (retained i))
    (∑' x : Fin n → Position, (printedPreparedBareTerm a e).value n
      (fun i => (α i, JetMultiIndex.zero)) x * B x) =
      e.activity a * ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
        ∑' t : Position, B (fun i => chartSiteCell (t + e.sites (σ i))) *
          ∏ i, chartConstantSiteVector (t + e.sites (σ i)) (α i) := by
  intro n g B
  refine printedPreparedBareTerm_weighted_tsum_of_summable a e α B ?_
  obtain ⟨_, T, _, hT, hCov, _⟩ := printedPreparedTopBare_pinnedMajorant D
  let C := (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (T ^ 2) ^ m
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let H (x : Fin n → Position) :=
    (Matrix.of fun i j => g ((α (b i), JetMultiIndex.zero), x (b i))
      ((α (w j), JetMultiIndex.zero), x (w j))).det
  intro σ
  refine bareDetPacket_anchor_summable D retained q α hColour (e.sites ∘ σ) H C hC ?_
  intro x
  exact bareMatrix_det_norm_le _ (T ^ 2) (fun i j => hCov _ _)

end TiltedIsing.Impl.Reference.GMT17Printed
