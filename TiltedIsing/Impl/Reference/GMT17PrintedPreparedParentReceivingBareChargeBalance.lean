-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingChargePreparation
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchPlacement
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquette
import all TiltedIsing.Impl.Reference.GMT17NativeChartGeometry
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparationTranslate
import Mathlib.Tactic

/-! # Charge balance of the selected bare rows before the exterior sum -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- Resolve one charge in the inverse Majorana basis at every physical
point. The output color simply carries the extracted scalar. -/
@[expose] noncomputable def printedChargeRow (α : Fin 4) (γ δ : Fin 4) : ℂ :=
  if δ = 0 then chartMajoranaInverseEntry γ α else 0

theorem printedColorMap_bareFieldAt (α : Fin 4) (x : Position) :
    printedColorMap (printedChargeRow α) (bareFieldAt x) =
      chartConstantSiteVector x α • planeFieldAt (x, 0) := by
  classical
  have h (γ : Fin 4) :
      printedColorMap (printedChargeRow α) (planeFieldAt (x, γ)) =
        chartMajoranaInverseEntry γ α • planeFieldAt (x, 0) := by
    rw [printedColorMap_at, Finset.sum_eq_single 0]
    · simp [printedChargeRow]
    · intro δ _ hδ
      simp [printedChargeRow, hδ]
    · simp
  simp only [bareFieldAt, map_sum, map_smul, h, smul_smul, ← Finset.sum_smul]
  exact congrArg (fun c : ℂ => c • planeFieldAt (x, 0)) (bareMajorana_inverse x α)

private theorem bareEndpoint_siteCharge (e : BareEndpoint) (x : Position) :
    ∑ i, chartSiteCharge (x + e.sites i) = 0 := by
  cases e with
  | plaquette => exact chartPlaquette_charge x
  | contour b k => exact chartContour_charge b x (k + 3)

private theorem labelBalance_of_siteCharge {n : ℕ} (α : Fin n → Fin 4) (x : Fin n → Position)
    (hx : ∑ i, chartSiteCharge (x i) = 0)
    (hα : ∀ i, chartSiteParity (x i) = ((α i).val % 2 : ℕ)) :
    InfraredBalancedLabels α := by
  classical
  have he (i : Fin n) : chartSiteCharge (x i) =
      (if (α i).val % 2 = 0 then (1 : ℤ) else 0) -
        (if (α i).val % 2 = 1 then (1 : ℤ) else 0) := by
    rw [chartSiteCharge, hα i]
    have hh : (α i).val % 2 = 0 ∨ (α i).val % 2 = 1 := by omega
    rcases hh with hh | hh <;> simp [hh]
  simp only [he, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
    mul_one] at hx
  unfold InfraredBalancedLabels
  exact_mod_cast sub_eq_zero.mp hx

private theorem sum_internal_siteCharge {r d : ℕ} (A : PlaneWickDatum r d)
    (x : PlaneSlot A.degree → Position) :
    (∑ b ∈ (planeInternalSlots A).toFinset, chartSiteCharge (x b)) +
      (∑ i, chartSiteCharge (x (A.external i))) = ∑ b, chartSiteCharge (x b) := by
  classical
  have hset : (planeInternalSlots A).toFinset = Finset.univ \ Finset.univ.map A.external := by
    ext b
    simp [planeInternalSlots_mem]
  rw [hset, ← Finset.sum_map Finset.univ A.external (fun b => chartSiteCharge (x b))]
  exact Finset.sum_sdiff (Finset.subset_univ _)

private theorem internal_siteCharge_zero_of_balance {r d : ℕ} (A : PlaneWickDatum r d)
    (x : PlaneSlot A.degree → Position)
    (h : ((planeInternalSlots A).filter (fun i => chartSiteParity (x i) == 0)).length =
      ((planeInternalSlots A).filter (fun i => !(chartSiteParity (x i) == 0))).length) :
    ∑ b ∈ (planeInternalSlots A).toFinset, chartSiteCharge (x b) = 0 := by
  classical
  let F := planeInternalSlots A
  let B (i) := chartSiteParity (x i) == 0
  have hcard (f : PlaneSlot A.degree → Bool) :
      (F.toFinset.filter fun i => f i).card = (F.filter f).length := by
    have he : F.toFinset.filter (fun i => f i) = (F.filter f).toFinset := by
      ext i
      simp
    rw [he, List.toFinset_card_of_nodup ((planeInternalSlots_nodup A).filter f)]
  have he (i : PlaneSlot A.degree) : chartSiteCharge (x i) =
      (if B i then (1 : ℤ) else 0) - (if !B i then (1 : ℤ) else 0) := by
    by_cases hi : chartSiteParity (x i) = 0 <;> simp [chartSiteCharge, B, hi]
  change (∑ b ∈ F.toFinset, chartSiteCharge (x b)) = 0
  simp only [he, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
    mul_one, mul_zero, add_zero]
  rw [hcard B, hcard (fun b => !B b)]
  exact sub_eq_zero.mpr (congrArg (fun n : ℕ => (n : ℤ)) h)

private theorem bareSelected_siteCharge_zero_of_fastWeight_ne_zero {s d : ℕ}
    (children : Fin (s + 1) → BareEndpoint) (t : Fin s → Position) (u : Position)
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (children i).degree))
    (h : printedPreparedBareBranchFastWeight children t R ≠ 0) :
    ∑ i, chartSiteCharge (printedPreparedBarePlacedSite children t (R i) + u) = 0 := by
  classical
  let A : PlaneWickDatum (s + 1) d := ⟨fun i => (children i).degree, R, fun _ => 0⟩
  let x (b : PlaneSlot A.degree) := printedPreparedBarePlacedSite children t b + u
  let B (b) := chartSiteParity (x b) == 0
  have hb : ((planeInternalSlots A).filter B).length =
      ((planeInternalSlots A).filter fun b => !B b).length := by
    by_contra hn
    apply h
    apply printedPreparedBareBranchFastWeight_eq_zero_of_placedImbalance children t u R
    change ((planeInternalSlots A).filter (fun b => B b == false)).length ≠
      ((planeInternalSlots A).filter (fun b => B b == true)).length
    intro he
    exact hn (by simpa using he.symm)
  have htotal : (∑ b, chartSiteCharge (x b)) = 0 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun i _ => ?_
    simpa only [x, printedPreparedBarePlacedSite, add_right_comm] using
      bareEndpoint_siteCharge (children i) (Fin.cases 0 t i + u)
  have hs := sum_internal_siteCharge A x
  rw [internal_siteCharge_zero_of_balance A x hb, zero_add, htotal] at hs
  exact hs

/-- The original shell-zero fast coefficient, followed by the actual
preparation on its retained sites, vanishes on each unbalanced charge
row and at either translated start. This is an ordered response, before
any exterior permutation, with an arbitrary multilinear spatial test. -/
theorem printedPreparedBareSelected_response_eq_zero_of_unbalanced {s d : ℕ}
    (a z : ℝ) (children : Fin (s + 1) → BareEndpoint) (t : Fin s → Position) (u : Position)
    (r : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (children i).degree))
    (α : Fin (2 * (d + 1)) → Fin 4) (hα : ¬ InfraredBalancedLabels α)
    (T : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    let c := ((s + 1).factorial : ℂ)⁻¹ * printedPreparedBareBranchFastWeight children t r *
      ∏ i, (children i).activity a
    let M : PlaneGroupedMonomial d :=
      ⟨c, fun i => bareFieldAt (printedPreparedBarePlacedSite children t (r i) + u)⟩
    (prepareWord z ⟨d, M⟩).response d
      (T.compLinearMap fun i => printedColorMap (printedChargeRow (α i))) = 0 := by
  intro c M
  by_cases h : printedPreparedBareBranchFastWeight children t r = 0
  · rw [prepareWord_response_eq_remainderMultilinear]
    simp only [M, c, h, mul_zero, zero_mul]
  · let x (i : Fin (2 * (d + 1))) := printedPreparedBarePlacedSite children t (r i) + u
    have hx := bareSelected_siteCharge_zero_of_fastWeight_ne_zero children t u r h
    obtain ⟨i, hi⟩ : ∃ i, chartSiteParity (x i) ≠ ((α i).val % 2 : ℕ) := by
      by_contra hn
      exact hα (labelBalance_of_siteCharge α x hx (by simpa only [not_exists, not_not] using hn))
    refine prepareWord_colorMap_response_eq_zero_of_slot z M T
      (fun i => printedChargeRow (α i)) i ?_
    change printedColorMap (printedChargeRow (α i)) (bareFieldAt (x i)) = 0
    rw [printedColorMap_bareFieldAt, chartConstantSiteVector, if_neg hi, zero_smul]

end TiltedIsing.Impl.Reference.GMT17Printed
