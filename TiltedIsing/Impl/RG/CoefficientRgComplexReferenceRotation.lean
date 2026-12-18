-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
import TiltedIsing.Impl.RG.CriticalFlowReferenceSymmetry
import TiltedIsing.Impl.RG.ReferenceConstantHistoryCancellationBridge
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! # Adapted phases of the complex reference lines -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators

/-- The complex scalar history is unchanged by rotations of adapted
momentum. The reference covariance acquires the inverse Dirac phase,
and exchanging the flavors while reflecting the second axis gives a
minus sign (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]; §5.4.1 [`sec:infrared-scales`]). -/
theorem criticalComplexReferenceShell_adaptedPhases
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (w : Fin 2)
    (p : ℝ × ℝ) :
    let g := fun v q => criticalComplexShells D z true j v (D.A.symm q)
    g w (-p.2, p.1) = (if w = 0 then -Complex.I else Complex.I) * g w p ∧
    g (1 - w) (p.1, -p.2) = -g w p := by
  intro g
  have hcut (k : ℕ) := adaptedInfraredCutoff_axisReflections D k p
  have hrot (k : ℕ) : adaptedInfraredCutoff D k (D.A.symm (-p.2, p.1)) =
      adaptedInfraredCutoff D k (D.A.symm p) :=
    (adaptedInfraredCutoff_axisReflections D k (p.1, -p.2)).2.trans (hcut k).1
  have he (v : Fin 2) (q : ℝ × ℝ) :
      g v q = (1 + z j) * ((adaptedInfraredShellCutoff D j (D.A.symm q) : ℂ) /
        ((1 + z j * (adaptedInfraredCutoff D j (D.A.symm q) : ℂ)) *
          referenceIsotropicDirac v q)) := by
    simp only [g, criticalComplexShells, jetWickAdaptedRunningMultiplier, ite_true,
      linearDispersion_eq_referenceIsotropicDirac, D.A.apply_symm_apply]
  have hp : referenceIsotropicDirac w (-p.2, p.1) =
      (if w = 0 then Complex.I else -Complex.I) * referenceIsotropicDirac w p := by
    fin_cases w
    · simp [referenceIsotropicDirac]
      linear_combination -(p.2 : ℂ) * Complex.I_mul_I
    · simp [referenceIsotropicDirac]
      linear_combination (p.2 : ℂ) * Complex.I_mul_I
  have hflip : referenceIsotropicDirac (1 - w) (p.1, -p.2) = -referenceIsotropicDirac w p := by
    fin_cases w <;> norm_num [referenceIsotropicDirac] <;> ring
  constructor
  · simp only [he, adaptedInfraredShellCutoff, hrot j, hrot (j+1), hp]
    fin_cases w <;> simp [div_eq_mul_inv, mul_inv_rev, Complex.inv_I] <;> ring
  · simp only [he, adaptedInfraredShellCutoff, (hcut j).1, (hcut (j+1)).1, hflip, mul_neg, div_neg]

open Classical in
/-- A plus two-leg reference graph has one more internal minus line
than plus line. On such a product the line phases give the outgoing
plus phase (i), including for complex histories (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem criticalComplexReferenceGraph_quarterTurn
    {E : Type*} [Fintype E] (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ)
    (j : E → ℕ) (w : E → Fin 2)
    (hcount : Fintype.card {e // w e ≠ 0} = Fintype.card {e // w e = 0} + 1)
    (p : E → ℝ × ℝ) :
    let g (e : E) (q : ℝ × ℝ) := criticalComplexShells D z true (j e) (w e) (D.A.symm q)
    (∏ e, g e (-(p e).2, (p e).1)) = Complex.I * (∏ e, g e (p e)) := by
  intro g
  let phase (e : E) := if w e = 0 then -Complex.I else Complex.I
  have h (e : E) : g e (-(p e).2, (p e).1) = phase e * g e (p e) :=
    (criticalComplexReferenceShell_adaptedPhases D z (j e) (w e) (p e)).1
  simp only [h, Finset.prod_mul_distrib]
  congr 1
  change ∏ e, phase e = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun e => w e = 0) phase]
  have h₁ : (∏ e : {e // w e = 0}, phase e.val) =
      (-Complex.I) ^ Fintype.card {e // w e = 0} := by
    simp only [phase, show ∀ e : {e // w e = 0}, w e.val = 0 from fun e => e.property,
      ite_true, Finset.prod_const, Finset.card_univ]
  have h₂ : (∏ e : {e // w e ≠ 0}, phase e.val) =
      Complex.I ^ Fintype.card {e // w e ≠ 0} := by
    simp only [phase, show ∀ e : {e // w e ≠ 0}, ¬ w e.val = 0 from fun e => e.property,
      ite_false, Finset.prod_const, Finset.card_univ]
  rw [h₁, h₂, hcount, pow_succ, ← mul_assoc, ← mul_pow,
    neg_mul, Complex.I_mul_I, neg_neg, one_pow, one_mul]

/-- For a continuum loop integral of a plus two-leg reference diagram,
all loop momenta rotate by the same measure-preserving quarter-turn.
The graph phase passes through the integral with the actual complex
reference shell multipliers (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem criticalComplexReferenceLoop_quarterTurn
    {E J : Type*} [Fintype E] [Fintype J]
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : E → ℕ) (w : E → Fin 2)
    (hcount : Fintype.card {e // w e ≠ 0} = Fintype.card {e // w e = 0} + 1)
    (a : E → ℝ) (b : E → J → ℝ) (c : ℂ) (p : ℝ × ℝ) :
    let F (q : ℝ × ℝ) (x : J → ℝ × ℝ) := c * ∏ e,
      criticalComplexShells D z true (j e) (w e)
        (D.A.symm (a e • q + ∑ i, b e i • x i))
    (∫ x, F (-p.2, p.1) x) = Complex.I * (∫ x, F p x) := by
  intro F
  let N : ℝ ≃ᵐ ℝ :=
    { toEquiv := ⟨fun r => -r, fun r => -r, neg_neg, neg_neg⟩
      measurable_toFun := measurable_id.neg
      measurable_invFun := measurable_id.neg }
  let R := (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)).trans
    (MeasurableEquiv.prodCongr N (MeasurableEquiv.refl ℝ))
  let Rₗ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    (-(LinearMap.snd ℝ ℝ ℝ)).prod (LinearMap.fst ℝ ℝ ℝ)
  have hRₗ (q : ℝ × ℝ) : R q = Rₗ q := by
    change (-q.2, q.1) = _
    simp [Rₗ, LinearMap.prod_apply]
  let Rj := MeasurableEquiv.piCongrRight (fun _ : J => R)
  have hR : MeasurePreserving R :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure ℝ))).comp Measure.measurePreserving_swap
  have hRj : MeasurePreserving Rj := volume_preserving_pi (fun _ => hR)
  change (∫ x, F (R p) x) = Complex.I * (∫ x, F p x)
  rw [← hRj.integral_comp' (F (R p)), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hroute (e : E) :
      a e • R p + ∑ i, b e i • Rj x i = R (a e • p + ∑ i, b e i • x i) := by
    have h (i : J) : Rj x i = R (x i) := rfl
    simp only [h, hRₗ, map_add, map_sum, map_smul]
  let q (e : E) := a e • p + ∑ i, b e i • x i
  have h := criticalComplexReferenceGraph_quarterTurn D z j w hcount q
  dsimp only [F]
  simp_rw [hroute]
  rw [show (∏ e, criticalComplexShells D z true (j e) (w e) (D.A.symm (R (q e)))) =
      Complex.I * ∏ e, criticalComplexShells D z true (j e) (w e) (D.A.symm (q e)) from h]
  ring

end TiltedIsing.Impl.RG
