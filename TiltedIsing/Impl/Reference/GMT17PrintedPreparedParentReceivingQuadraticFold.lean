-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticSymbol
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadratic
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedMomentum
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryDiagonalFormula
import TiltedIsing.Impl.Reference.GMT17PrintedMixedModes
import Mathlib.Tactic

/-! # The physical sine jet in the ordered cell coordinates -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The two derivatives of the folded symbol produce the physical sine
stencil. The white offset contributes to both cell slopes and is
removed from the physical gradient before the phase is restored. -/
theorem preparedParentPrintedQuadraticLocal_eq_foldedSineJet
    (g : Momentum → ℂ) (L : Momentum →L[ℝ] ℂ) (hg : HasFDerivAt g L 0) (p : Momentum) :
    let f (q : Momentum) := Complex.exp (((chartCellMomentum q).1 : ℂ) * Complex.I) * g (chartCellMomentum q)
    preparedParentPrintedQuadraticLocal (f 0) (deriv (fun t : ℝ => f (t, 0)) 0)
      (deriv (fun t : ℝ => f (0, t)) 0) p =
      Complex.exp (((chartCellMomentum p).1 : ℂ) * Complex.I) *
        (g 0 + printedQuadraticSineJet g (chartCellMomentum p)) := by
  intro f
  let ex : Momentum := (1, 0)
  let ey : Momentum := (0, 1)
  let dx := L ex
  let dy := L ey
  have hline (v : Momentum) : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hG (v : Momentum) : HasDerivAt (fun t : ℝ => g (t • v)) (L v) 0 :=
    hg.comp_hasDerivAt_of_eq 0 (hline v) (by simp)
  have hx : HasDerivAt (fun t : ℝ => g (t, 0)) dx 0 := by
    simpa [ex, dx, Prod.smul_def] using hG ex
  have hy : HasDerivAt (fun t : ℝ => g (0, t)) dy 0 := by
    simpa [ey, dy, Prod.smul_def] using hG ey
  have hDx : (fun t : ℝ => chartCellMomentum (t, 0)) =
      fun t : ℝ => t • ((1 / 2 : ℝ) • (ex + ey)) := by
    funext t
    ext <;> simp [chartCellMomentum, ex, ey, Prod.smul_def, div_eq_mul_inv, mul_comm]
  have hDy : (fun t : ℝ => chartCellMomentum (0, t)) =
      fun t : ℝ => t • ((1 / 2 : ℝ) • (ex - ey)) := by
    funext t
    ext <;> simp [chartCellMomentum, ex, ey, Prod.smul_def, div_eq_mul_inv, mul_comm]
  have hGx : HasDerivAt (fun t : ℝ => g (chartCellMomentum (t, 0))) ((dx + dy) / 2) 0 := by
    simp_rw [congrFun hDx]
    simpa [dx, dy, map_smul, Complex.real_smul, div_eq_mul_inv, mul_comm, mul_add] using
      hG ((1 / 2 : ℝ) • (ex + ey))
  have hGy : HasDerivAt (fun t : ℝ => g (chartCellMomentum (0, t))) ((dx - dy) / 2) 0 := by
    simp_rw [congrFun hDy]
    simpa [dx, dy, map_smul, Complex.real_smul, div_eq_mul_inv, mul_comm] using hG ((1 / 2 : ℝ) • (ex - ey))
  have hPhase : HasDerivAt (fun t : ℝ => Complex.exp ((↑(t / 2) : ℂ) * Complex.I)) (Complex.I / 2) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).div_const 2).ofReal_comp.mul_const Complex.I).cexp
    convert h using 1 <;> simp [div_eq_mul_inv, mul_comm]
  have hzero : ((0, 0) : Momentum) = 0 := rfl
  have hfx : HasDerivAt (fun t : ℝ => f (t, 0)) (Complex.I / 2 * g 0 + (dx + dy) / 2) 0 := by
    convert hPhase.mul hGx using 1
    · funext t
      simp [f, chartCellMomentum]
    · simp [chartCellMomentum, hzero]
  have hfy : HasDerivAt (fun t : ℝ => f (0, t)) (Complex.I / 2 * g 0 + (dx - dy) / 2) 0 := by
    convert hPhase.mul hGy using 1
    · funext t
      simp [f, chartCellMomentum]
    · simp [chartCellMomentum, hzero]
  have hf0 : f 0 = g 0 := by simp [f, chartCellMomentum, hzero]
  rw [hf0, hfx.deriv, hfy.deriv, printedQuadraticSineJet, hx.deriv, hy.deriv]
  unfold preparedParentPrintedQuadraticLocal
  ring

private theorem quadratic_reciprocal_iff (γ : Fin 2 → Fin 4) :
    (∃ m : Position, (∑ i, fermiPoint (γ i)) = momentumShift m) ↔ γ 0 = γ 1 := by
  constructor
  · rintro ⟨m, hm⟩
    by_contra hne
    have hb : conservingMomenta (0 : FreeMomenta 1) 0 ∈ centralCell := by
      rw [conservingMomenta_zero, Pi.zero_apply]
      exact mem_of_mem_nhds centralCell_mem_nhds_zero
    have hx := mixed_inner_no_conserving_modes 0 hne (0 : FreeMomenta 1) (zero_mem_allowedModes 1)
    rw [torusConservingMomenta_eq_of_mem hm hb, conservingMomenta_zero, Pi.zero_apply] at hx
    exact hx (zero_mem_allowedModes 1)
  · intro hγ
    have h : γ = fun _ => γ 0 := by funext i; fin_cases i <;> simp [hγ]
    rw [h]
    exact diagonalQuadratic_fermi_sum (γ 0)

/-- At every conserving physical momentum only diagonal native colours
contribute to the rotated quadratic density. The same offset multiplies
the complete signed colour sum. -/
theorem preparedParentChargeDensity_quadratic_conserving
    (α : Fin 2 → Fin 4) (F : (Fin 2 → Fin 4) → (Fin 2 → Momentum) → ℂ) (p : Momentum) :
    preparedParentChargeDensity α F ![-p, p] =
      positionCharacter p (chartCellSite (α 1) 0 - chartCellSite (α 0) 0) *
        ∑ c : Fin 4, (chartMajoranaInverseEntry c (α 0) * chartMajoranaInverseEntry c (α 1)) *
          F (fun _ => c) ![-p, p] := by
  classical
  let W (γ : Fin 2 → Fin 4) :=
    if γ 0 = γ 1 then F γ ![-p,p] * ∏ i,
      (chartMajoranaInverseEntry (γ i) (α i) * positionCharacter (![-p,p] i) (chartCellSite (α i) 0))
    else 0
  let E : Fin 4 ≃ {γ : Fin 2 → Fin 4 // γ 0 = γ 1} :=
    { toFun := fun c => ⟨fun _ => c, rfl⟩
      invFun := fun γ => γ.val 0
      left_inv := fun _ => rfl
      right_inv := fun γ => Subtype.ext (funext fun i => by fin_cases i <;> simp [γ.property]) }
  have hsum : (∑ γ, W γ) = ∑ γ : {γ : Fin 2 → Fin 4 // γ 0 = γ 1}, W γ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun γ : Fin 2 → Fin 4 => γ 0 = γ 1) W]
    have hz : (∑ γ ∈ Finset.univ.filter (fun γ : Fin 2 → Fin 4 => ¬ γ 0 = γ 1), W γ) = 0 := by
      apply Finset.sum_eq_zero
      intro γ hγ
      simp [W, (Finset.mem_filter.mp hγ).2]
    rw [hz, add_zero]
    exact Finset.sum_subtype _ (by simp) _
  unfold preparedParentChargeDensity
  simp_rw [quadratic_reciprocal_iff]
  change (∑ γ, W γ) = _
  rw [hsum, ← E.sum_comp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change W (fun _ => c) = _
  simp only [W, ite_true, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [char_sub_position]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
