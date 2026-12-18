-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartGeometry
import TiltedIsing.Impl.RG.JetKernelOneStepCarrier
import Mathlib.Tactic

/-! # The checkerboard bare endpoint

Each even-degree coefficient uses the positional determinant of the
native action and the (n!) conversion from (6.5) to the ordered
`JetKernel` convention. The charged generator at an even site is
`ψω + i ψω+2` and at an odd site it is `ψω - i ψω+2`.
These are the doubled fields, without the factor (1/\sqrt 2) of a
unitary change of basis.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG
open scoped BigOperators

/-- A positive even kernel degree has an index in the plane carrier. -/
theorem chartDegree (n : ℕ) (h : 2 ≤ n ∧ Even n) :
    2 * (n / 2 - 1 + 1) = n := by
  obtain ⟨k, hk⟩ := h.2
  have := h.1
  omega

/-- The checkerboard geometry at arbitrary degree, extended by zero
on scalar, linear and odd degrees. -/
noncomputable def chartBareGeometryAt (a : ℝ) (n : ℕ) (x : Fin n → Position) : ℂ :=
  if h : 2 ≤ n ∧ Even n then
    chartBareGeometry a (n / 2 - 1) (fun i => x (Fin.cast (chartDegree n h) i))
  else 0

theorem chartBareGeometryAt_even (a : ℝ) (m : ℕ)
    (x : Fin (2 * (m + 1)) → Position) :
    chartBareGeometryAt a (2 * (m + 1)) x = chartBareGeometry a m x := by
  rw [chartBareGeometryAt, dite_eq_left ⟨by omega, even_two_mul _⟩]
  have aux (k : ℕ) (hk : 2 * (k + 1) = 2 * (m + 1)) (he : k = m) :
      chartBareGeometry a k (fun i => x (Fin.cast hk i)) = chartBareGeometry a m x := by
    subst k
    rfl
  exact aux _ _ (by omega)

private theorem chartBareGeometryAt_perm (a : ℝ) (n : ℕ)
    (x : Fin n → Position) (σ : Equiv.Perm (Fin n)) :
    chartBareGeometryAt a n (x ∘ σ) =
      (Equiv.Perm.sign σ : ℂ) * chartBareGeometryAt a n x := by
  by_cases h : 2 ≤ n ∧ Even n
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 2 * (m + 1) := ⟨n / 2 - 1, (chartDegree n h).symm⟩
    subst n
    simpa only [chartBareGeometryAt_even] using chartBareGeometry_perm a m x σ
  · simp [chartBareGeometryAt, h]

private theorem chartBareGeometryAt_translate (a : ℝ) (n : ℕ)
    (x : Fin n → Position) (t : Position) :
    chartBareGeometryAt a n (fun i => x i + t) = chartBareGeometryAt a n x := by
  unfold chartBareGeometryAt
  split
  · apply chartBareGeometry_translate
  · rfl

private theorem chartSiteCharge_cellSite (γ : JetLeg) (x : Position) :
    chartSiteCharge (chartCellSite γ.1 x) = jetKernelOneStepColorCharge γ := by
  simp only [chartSiteCharge, chartCellSite_parity, jetKernelOneStepColorCharge, Int.natCast_eq_zero]

/-- The bare endpoint (2.22), (2.44), (2.52) in checkerboard cell
coordinates. A charge at fixed cell coordinate names a physical site.
All derivative labels are zero at the initial endpoint. -/
noncomputable def chartCellBare (a : ℝ) : JetKernel chartCellFermi where
  value n α x :=
    if ∀ i, (α i).2 = JetMultiIndex.zero then
      ((n.factorial : ℂ) * chartBareGeometryAt a n (fun i => chartCellSite (α i).1 (x i))) *
        ∏ i, chartCellWeight (α i).1 (x i)
    else 0
  antisymmetric n α x σ := by
    have he : (∀ i, ((α ∘ σ) i).2 = JetMultiIndex.zero) ↔
        ∀ i, (α i).2 = JetMultiIndex.zero :=
      ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩
    rw [if_congr he rfl rfl]
    split_ifs with h
    · rw [show (fun i => chartCellSite ((α ∘ σ) i).1 ((x ∘ σ) i)) =
          (fun i => chartCellSite (α i).1 (x i)) ∘ σ by rfl,
        chartBareGeometryAt_perm]
      simp only [Function.comp_apply, Equiv.prod_comp σ (fun i => chartCellWeight (α i).1 (x i))]
      ring
    · simp
  support n α h x := by
    split_ifs with hj
    · by_cases hn : 2 ≤ n ∧ Even n
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 2 * (m + 1) := ⟨n / 2 - 1, (chartDegree n hn).symm⟩
        subst n
        have hz : chartBareGeometry a m (fun i => chartCellSite (α i).1 (x i)) = 0 := by
          by_contra hz
          apply h
          refine ⟨hn.1, hn.2, (jetKernelOneStep_balanced_iff_charge α).mpr ?_⟩
          simpa only [chartSiteCharge_cellSite] using chartBareGeometry_charge hz
        rw [chartBareGeometryAt_even, hz, mul_zero, zero_mul]
      · simp [chartBareGeometryAt, hn]
    · rfl
  translate n α x t := by
    split_ifs with h
    · simp only [chartCellSite_add, chartBareGeometryAt_translate, chartCellWeight_add,
        Finset.prod_mul_distrib, jetWordMomentum, renormalizedLatticeCharacter_sum, mul_assoc]
    · rw [zero_mul]

theorem chartCellBare_value (a : ℝ) (m : ℕ) (α : Fin (2 * (m + 1)) → Fin 4)
    (x : Fin (2 * (m + 1)) → Position) :
    (chartCellBare a).value _ (fun i => (α i, JetMultiIndex.zero)) x =
      ((2 * (m + 1)).factorial : ℂ) *
        chartBareGeometry a m (fun i => chartCellSite (α i) (x i)) *
          ∏ i, chartCellWeight (α i) (x i) := by
  simp [chartCellBare, chartBareGeometryAt_even]

/-- The coefficient of Majorana `γ` in the doubled charge field `α`. -/
def chartMajoranaEntry (α γ : Fin 4) : ℂ :=
  if (infraredLabelFlavor α).val = γ.val % 2 then
    if γ.val < 2 then 1 else if α.val % 2 = 0 then Complex.I else -Complex.I
  else 0

private theorem chartPhase_cellDisplacement (γ : Fin 4) (y : Position) :
    fermiPhase γ (chartCellDisplacement y) =
      fermiPhase (⟨γ.val % 2, by omega⟩ : Fin 4) (chartCellDisplacement y) := by
  rcases y with ⟨x, y⟩
  have hp (s : ℤ) : Complex.exp (2 * (Real.pi : ℂ) * s * Complex.I) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I s using 2
    ring
  fin_cases γ <;>
    simp [fermiPhase, fermiPoint, positionCharacter, chartCellDisplacement] <;> push_cast
  · convert hp x using 2
    ring
  · have h : (((Real.pi : ℂ) * (x - y)) * Complex.I) =
        ((Real.pi : ℂ) * (x + y)) * Complex.I + 2 * (Real.pi : ℂ) * (-y) * Complex.I := by ring
    rw [h, Complex.exp_add, ← Int.cast_neg, hp, mul_one]

/-- Equation (2.22), componentwise in the charge assigned by the site.
The same chirality condition selects the two Majoranas being combined. -/
theorem chartCellWeight_mul_chartMajoranaEntry (α γ : Fin 4) (x : Position)
    (h : (infraredLabelFlavor α).val = γ.val % 2) :
    chartCellWeight α x * chartMajoranaEntry α γ =
      constantSiteVector (chartCellSite α x) γ := by
  have hx : chartCellSite α x = chartCellSite α 0 + chartCellDisplacement x := by
    simpa only [zero_add] using chartCellSite_add α 0 x
  have hγ : (⟨γ.val % 2, by omega⟩ : Fin 4) =
      (infraredLabelFlavor α).castLE (by decide) := Fin.ext h.symm
  have he : constantSiteVector (chartCellSite α 0) ((infraredLabelFlavor α).castLE
      (by decide)) * chartMajoranaEntry α γ = constantSiteVector (chartCellSite α 0) γ := by
    fin_cases α <;> fin_cases γ
    all_goals norm_num [infraredLabelFlavor] at h
    all_goals norm_num [chartMajoranaEntry, constantSiteVector, infraredLabelFlavor, chartCellSite,
        chartCellDisplacement, Fin.castLE, fermiPrefactor, fermiPhase, fermiPoint, positionCharacter,
        Complex.exp_pi_mul_I, Complex.I_mul_I, Complex.I_sq]
  unfold chartCellWeight
  rw [hx]
  simp only [constantSiteVector, fermiPhase_add, chartPhase_cellDisplacement γ x, hγ]
  simp only [constantSiteVector] at he
  linear_combination (fermiPhase ((infraredLabelFlavor α).castLE (by decide))
    (chartCellDisplacement x)) * he

/-- The physical site and native flavor select the unique cell charge
label that contributes to the native Majorana coefficient. -/
def chartMajoranaLabel (w : Leg) : Fin 4 :=
  ⟨2 * (w.2.val % 2) + (chartSiteParity w.1).toNat, by
    unfold chartSiteParity
    omega⟩

theorem chartMajoranaLabel_flavor (w : Leg) :
    (infraredLabelFlavor (chartMajoranaLabel w)).val = w.2.val % 2 := by
  simp only [infraredLabelFlavor, chartMajoranaLabel]
  unfold chartSiteParity
  omega

theorem chartCellSite_chartMajoranaLabel (w : Leg) :
    chartCellSite (chartMajoranaLabel w) (chartSiteCell w.1) = w.1 := by
  apply chartCellSite_siteCell
  change (w.1.1 + w.1.2) % 2 =
    ((2 * (w.2.val % 2) + ((w.1.1 + w.1.2) % 2).toNat) % 2 : ℕ)
  omega

/-- Coefficient transport for (2.22), (2.43)–(2.44) and (2.52), in
every positive even degree. This includes the ordered factorial,
all signs, and every restored external Majorana Fermi phase. -/
theorem chartCellBare_to_planeBare (a : ℝ) (m : ℕ)
    (w : Fin (2 * (m + 1)) → Leg) :
    ((2 * (m + 1)).factorial : ℂ) * planeBare a m w *
        (∏ i, fermiPhase (w i).2 (w i).1) =
      (chartCellBare a).value _ (fun i => (chartMajoranaLabel (w i), JetMultiIndex.zero))
          (fun i => chartSiteCell (w i).1) *
        ∏ i, chartMajoranaEntry (chartMajoranaLabel (w i)) (w i).2 := by
  rw [chartCellBare_value, planeBare_eq_chartBareGeometry]
  simp only [chartCellSite_chartMajoranaLabel, mul_assoc, ← Finset.prod_mul_distrib,
    chartCellWeight_mul_chartMajoranaEntry _ _ _ (chartMajoranaLabel_flavor _), constantSiteVector]

end TiltedIsing.Impl.Reference.GMT17Native
