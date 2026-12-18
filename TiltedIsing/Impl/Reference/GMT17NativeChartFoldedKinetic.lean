-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartCutoffChecks
import TiltedIsing.Impl.RG.JetKernelQuadraticReversal
import Mathlib.Tactic

/-! # Native folded kinetic insertion as a kernel

The native checkerboard stencil is a genuine element of the same
JetKernel carrier as the endpoint and covariance. Its ordered symbol
and local readout give the data needed for an interface that admits a
choice of spatial kinetic insertion.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG
open scoped BigOperators

/-- The contribution of one chirality to the folded native kinetic subtraction. -/
noncomputable def chartFoldedKineticComponent (ω : Fin 2) (z : ℂ) :
    JetKernel chartCellFermi :=
  JetKernel.ofRelative chartCellFermi fun
    | 1, l, x => if l = jetQuadraticWord ω JetMultiIndex.zero then
        2 * chartCellKineticRow ω z (x.val 1)
      else 0
    | _, _, _ => 0

private theorem chartFoldedKineticComponent_value (w ω : Fin 2) (z : ℂ)
    (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Position) :
    (chartFoldedKineticComponent w z).value 2 (fun i => (jetQuadraticLabels ω i, m i)) x =
      if w = ω ∧ m = fun _ => JetMultiIndex.zero then chartCellKineticRow ω z (x 1 - x 0)
      else 0 := by
  classical
  let l : Fin 2 → JetLeg := fun i => (jetQuadraticLabels ω i, m i)
  let c := jetQuadraticWord w JetMultiIndex.zero
  have hor : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hlabel (σ : Equiv.Perm (Fin 2)) (h : l ∘ σ = c) : w = ω ∧ σ = 1 := by
    have he := congrArg (fun v : Fin 2 → JetLeg => (v 0).1) h
    change jetQuadraticLabels ω (σ 0) = jetBlackLabel w at he
    have h₀ : σ 0 = 0 := by
      rcases hor (σ 0) with h₀ | h₀
      · exact h₀
      · rw [h₀] at he
        fin_cases ω <;> fin_cases w <;>
          norm_num [jetQuadraticLabels, jetBlackLabel, jetWhiteLabel] at he
    rw [h₀] at he
    refine ⟨?_, ?_⟩
    · fin_cases ω <;> fin_cases w <;>
        (first | rfl | norm_num [jetQuadraticLabels, jetBlackLabel] at he)
    · apply Equiv.ext
      intro i
      fin_cases i
      · exact h₀
      · rcases hor (σ 1) with h₁ | h₁
        · exact False.elim ((by decide : (1 : Fin 2) ≠ 0)
            (σ.injective (h₁.trans h₀.symm)))
        · exact h₁
  have hl : l = c ↔ w = ω ∧ m = fun _ => JetMultiIndex.zero := by
    constructor
    · intro h
      refine ⟨(hlabel 1 (by simpa using h)).1, ?_⟩
      funext i
      fin_cases i <;> exact congrArg Prod.snd (congrFun h _)
    · rintro ⟨rfl, rfl⟩
      funext i
      fin_cases i <;> rfl
  change (chartFoldedKineticComponent w z).value 2 l x = _
  simp only [← hl]
  change jetAntisymmetrize _ 2 l x = _
  unfold jetAntisymmetrize
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 2))]
  · by_cases h : l = c
    · have hω := (hl.mp h).1
      subst w
      simp only [h, c, Equiv.Perm.coe_one, Function.comp_id, Equiv.Perm.sign_one, Units.val_one,
        Int.cast_one, one_mul, jetRestoreRelative, jetQuadraticWord_balanced, jetQuadraticWord_momentum,
        renormalizedLatticeCharacter, sourceMomentumDot, Prod.fst_zero, Prod.snd_zero,
        zero_mul, add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ite_true]
      norm_num
      ring
    · simp only [Equiv.Perm.coe_one, Function.comp_id, jetRestoreRelative, h, c] at *
      split_ifs <;> simp_all
  · intro σ _ hσ
    have hn : l ∘ σ ≠ c := fun h => hσ (hlabel σ h).2
    simp only [jetRestoreRelative, ← show c = jetQuadraticWord w JetMultiIndex.zero by rfl,
      hn, ite_false, zero_mul]
    split_ifs <;> ring
  · simp

/-- The phased, ordered checkerboard version of the GMT17 kinetic
subtraction in (6.10), (6.17), and (6.21). -/
noncomputable def chartFoldedKinetic (z : ℂ) : JetKernel chartCellFermi :=
  JetKernel.finSum fun ω : Fin 2 => chartFoldedKineticComponent ω z

theorem chartFoldedKinetic_value (ω : Fin 2) (z : ℂ)
    (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Position) :
    (chartFoldedKinetic z).value 2 (fun i => (jetQuadraticLabels ω i, m i)) x =
      if m = fun _ => JetMultiIndex.zero then chartCellKineticRow ω z (x 1 - x 0) else 0 := by
  classical
  simp only [chartFoldedKinetic, JetKernel.finSum, chartFoldedKineticComponent_value]
  by_cases hm : m = fun _ => JetMultiIndex.zero
  · subst m
    simp
  · simp [hm]

/-- Exact conserving Fourier symbol of the native folded insertion,
in the existing common readout convention. -/
theorem chartFoldedKinetic_symbol (ω : Fin 2) (z : ℂ) (q : ℝ × ℝ) :
    (chartFoldedKinetic z).symbol 1 (jetQuadraticLabels ω) (fun _ => q) =
      chartCellKineticSymbol ω z q := by
  classical
  unfold JetKernel.symbol
  rw [Finset.sum_eq_single (fun _ => JetMultiIndex.zero)]
  · simp only [jetWordMultiplier, jetLegMultiplier_zero, Finset.prod_const_one, mul_one]
    let F (x : Fin 2 → Position) :=
      (chartFoldedKinetic z).value 2 (fun i => (jetQuadraticLabels ω i, JetMultiIndex.zero)) x *
        Complex.exp (Complex.I * ∑ i, (jetLabelSign (jetQuadraticLabels ω i) : ℂ) *
          (momentumPairing q (rgIntegerDisplacement (x i)) : ℂ))
    change (∑' x : RGAnchoredPositionTuple 1, F x.val) = _
    rw [jetQuadratic_tsum_to_lattice, chartCellKineticSymbol]
    apply tsum_congr
    intro r
    unfold F positionCharacter
    rw [chartFoldedKinetic_value, ite_eq_left rfl]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero]
    congr 2
    fin_cases ω <;>
      simp [Fin.sum_univ_two, jetQuadraticLabels, jetBlackLabel, jetWhiteLabel, jetLabelSign,
        momentumPairing, rgIntegerDisplacement] <;> ring
  · intro m _ hm
    apply mul_eq_zero_of_left
    simp [chartFoldedKinetic_value, hm]
  · simp

/-- The common kinetic readout of the folded stencil gives the native
relative field ratio when paired with the folded kinetic unit. -/
theorem chartFoldedKinetic_readRatio (z : ℂ) (s : ℝ) :
    ((chartFoldedKinetic z).localReadout s).slope 0 0 / chartCellUnit 0 0 = z := by
  unfold JetKernel.localReadout
  simp only [chartFoldedKinetic_symbol]
  exact chartCellKinetic_ratio z

end TiltedIsing.Impl.Reference.GMT17Native
