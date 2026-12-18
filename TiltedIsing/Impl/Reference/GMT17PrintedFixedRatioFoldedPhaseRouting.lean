-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartPairing
public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticVertex
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickBranchSymbols
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticVertex
import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarrySymbol
import Mathlib.Tactic

/-! # Transport of the white-site phase through a signed Wick route -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG

/-- The external field factor paired with the white-site phase in the
folded covariance. A retained black slot contributes one. -/
@[expose] noncomputable def foldedTaylorLegPhase (α : Fin 4) (q : ℝ × ℝ) : ℂ :=
  if α.val % 2 = 1 then Complex.exp (-(((-chartCellMomentum q).1 : ℝ) : ℂ) * Complex.I) else 1

/-- The white-site phase on every folded line cancels the corresponding
incoming white-slot phase. The surviving phase is that of the ordered
retained word. The identity uses the original child words and the same
matching, so it holds before projection or summation over matchings
(Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem foldedTaylorPhase_prod_wickSlots
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ) (t : Fin q → ℝ × ℝ) :
    let b := Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) α
    let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
    (∏ e, Complex.exp (((-chartCellMomentum (t e)).1 : ℝ) * Complex.I)) *
      (∏ v, ∏ i, foldedTaylorLegPhase (b ((A.words v).get i)) (ℓ ((A.words v).get i))) =
      ∏ i, foldedTaylorLegPhase (α i) (u i) := by
  classical
  intro b ℓ
  let F (i : Fin (q + q + n)) := foldedTaylorLegPhase (b i) (ℓ i)
  have hprod : (∏ v, ∏ i, F ((A.words v).get i)) = ∏ i, F i := by
    rw [← A.wordSlotsEquiv.prod_comp F, Fintype.prod_sigma]
    rfl
  change _ * (∏ v, ∏ i, F ((A.words v).get i)) = _
  rw [hprod]
  have hb (v : Fin 2) (p : ℝ × ℝ) : foldedTaylorLegPhase (jetBlackLabel v) p = 1 := by
    fin_cases v <;> rfl
  have hw (v : Fin 2) (p : ℝ × ℝ) :
      foldedTaylorLegPhase (jetWhiteLabel v) p =
        Complex.exp (-(((-chartCellMomentum p).1 : ℝ) : ℂ) * Complex.I) := by
    fin_cases v <;> rfl
  simp only [F, b, ℓ, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Function.comp_apply, hb, hw, Finset.prod_const_one, one_mul]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  have hc (e : Fin q) :
      Complex.exp (((-chartCellMomentum (t e)).1 : ℝ) * Complex.I) *
        Complex.exp (-(((-chartCellMomentum (t e)).1 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  simp only [hc, Finset.prod_const_one, one_mul]

/-- The printed quartic already carries the external phase paired with
the folded Taylor line. This applies to the fresh local coefficient
and to the signed quartic subtracted at a receiver
(Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem preparedParentPrintedQuarticKernel_symbol_eq_foldedTaylorPhase
    (D : InfraredShellData) (j : ℕ) (hj : 1 ≤ j) (w : ℂ) (q : Fin 4 → Momentum)
    (hq : ∀ i, cutoffLift j (-chartCellMomentum (q i)) ≠ 0)
    (m : Position) (hm : (∑ i, jetLabelSign i • q i) = momentumShift m) :
    (preparedParentPrintedQuarticKernel D j w).symbol 3 id q =
      w / 2 * ∏ i, foldedTaylorLegPhase i (q i) := by
  have hcons := preparedParentQuartic_no_wrap D j q
    (fun i => (chartCellSampler_includes_euclidean_inner D hj (q i) (hq i)).le) m hm
  rw [preparedParentPrintedQuarticKernel_symbol_onActive D j hj w q hq m hm,
    preparedParentPrintedCarryStart_eq w 0 q hcons, preparedParentPrintedCarryStart_eq w e₁ q hcons]
  have hp : (∏ i, foldedTaylorLegPhase i (q i)) =
      Complex.exp ((preparedParentCarryPhase q : ℂ) * Complex.I) := by
    simp only [Fin.prod_univ_four, foldedTaylorLegPhase]
    norm_num [preparedParentCarryPhase, Prod.fst_neg]
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hp]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
