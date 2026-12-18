-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartFirstRatio
import Mathlib.Tactic

/-! # The centered common stencil on conserving momenta

The two sites of the built-in `sineSlope` have opposite displacements.
Its ordered Fourier series is odd in either axis. This gives a
slow-momentum obstruction in addition to the missing lattice entry.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped BigOperators

private def chartCenteredAxis (a : Fin 2) : Position :=
  if a = 0 then (1, 0) else (0, 1)

private theorem chartCenteredAxis_ne_neg (a : Fin 2) :
    chartCenteredAxis a ≠ -chartCenteredAxis a := by fin_cases a <;> decide

private theorem chartSineSlope_ordered (p : Fin 2 → ℝ × ℝ) (w ω a : Fin 2)
    (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Position) :
    (sineSlope p w a).value 2 (fun i => (jetQuadraticLabels ω i, m i)) x =
      if w = ω ∧ m = fun _ => JetMultiIndex.zero then
        (2 : ℂ)⁻¹ *
          (if x 1 - x 0 = chartCenteredAxis a then Complex.I
           else if x 1 - x 0 = -chartCenteredAxis a then -Complex.I else 0)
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
    constructor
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
  change (sineSlope p w a).value 2 l x = _
  simp only [← hl]
  change jetAntisymmetrize _ 2 l x = _
  unfold jetAntisymmetrize
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 2))]
  · by_cases h : l = c
    · simp only [h, c, Equiv.Perm.coe_one, Function.comp_id, Equiv.Perm.sign_one, Units.val_one,
        Int.cast_one, one_mul, jetRestoreRelative, jetQuadraticWord_balanced, jetQuadraticWord_momentum,
        renormalizedLatticeCharacter, sourceMomentumDot, Prod.fst_zero, Prod.snd_zero,
        zero_mul, add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
        chartCenteredAxis, ite_true]
      norm_num
      split_ifs <;> ring
    · simp only [Equiv.Perm.coe_one, Function.comp_id, jetRestoreRelative, h, c] at *
      split_ifs <;> simp_all
  · intro σ _ hσ
    have hn : l ∘ σ ≠ c := fun h => hσ (hlabel σ h).2
    simp only [jetRestoreRelative, ← show c = jetQuadraticWord w JetMultiIndex.zero by rfl,
      hn, if_false, zero_mul, mul_zero]
    split_ifs <;> ring
  · simp

private theorem chartSineSlope_diagonal_hasSum (p : Fin 2 → ℝ × ℝ)
    (w ω a : Fin 2) (t : ℝ) :
    HasSum (fun r : Position =>
      (sineSlope p w a).value 2 (jetQuadraticWord ω JetMultiIndex.zero) ![0, r] *
        positionCharacter (-(t, t)) r)
      (if w = ω then (Real.sin t : ℂ) else 0) := by
  let d := chartCenteredAxis a
  have hd : d ≠ -d := chartCenteredAxis_ne_neg a
  let f (r : Position) := positionCharacter (-(t, t)) r
  have hv : jetQuadraticWord ω JetMultiIndex.zero =
      fun i => (jetQuadraticLabels ω i, JetMultiIndex.zero) := by
    funext i
    fin_cases i <;> rfl
  by_cases hw : w = ω
  · rw [if_pos hw]
    have hp : f d = Complex.exp ((-t : ℝ) * Complex.I) := by
      fin_cases a <;> simp [f, d, chartCenteredAxis, positionCharacter]
    have hm : f (-d) = Complex.exp ((t : ℝ) * Complex.I) := by
      fin_cases a <;> simp [f, d, chartCenteredAxis, positionCharacter]
    have hs := (((hasSum_ite_eq d (Complex.I * f d)).sub
      (hasSum_ite_eq (-d) (Complex.I * f (-d)))).mul_left ((2 : ℂ)⁻¹))
    have hsum : (2 : ℂ)⁻¹ * (Complex.I * f d - Complex.I * f (-d)) =
        (Real.sin t : ℂ) := by
      rw [hp, hm, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
        Real.cos_neg, Real.sin_neg]
      push_cast
      ring_nf
      norm_num [Complex.I_sq]
    rw [← hsum]
    apply hs.congr_fun
    intro r
    rw [hv, chartSineSlope_ordered, if_pos ⟨hw, rfl⟩]
    symm
    change (2 : ℂ)⁻¹ * ((if r = d then Complex.I * f d else 0) -
      (if r = -d then Complex.I * f (-d) else 0)) =
      (2 : ℂ)⁻¹ * (if r - 0 = d then Complex.I
        else if r - 0 = -d then -Complex.I else 0) * f r
    by_cases hr : r = d
    · subst r
      simp [hd, sub_zero, mul_assoc]
    · by_cases hr' : r = -d
      · subst r
        simp [hd.symm, sub_zero, mul_assoc]
      · simp [hr, hr', sub_zero]
  · rw [if_neg hw]
    apply hasSum_zero.congr_fun
    intro r
    rw [hv, chartSineSlope_ordered]
    simp [hw]

/-- The anchored black–white kinetic symbol along the diagonal,
which is a conserving choice of the two field momenta. -/
noncomputable def chartCenteredKineticDiagonal (D : KernelChart) (j : ℕ) (z : ℂ)
    (ω : Fin 2) (t : ℝ) : ℂ :=
  ∑' r : Position,
    (D.kin j z).value 2 (jetQuadraticWord ω JetMultiIndex.zero) ![0, r] *
      positionCharacter (-(t, t)) r

/-- The ordered Fourier sum of the live common chart's sine insertions
is exactly a scalar times `sin t`. -/
theorem chartCenteredKineticDiagonal_eq_of_sine (D : KernelChart) (hD : D.loc = .sine)
    (j : ℕ) (z : ℂ) (ω : Fin 2) (t : ℝ) :
    chartCenteredKineticDiagonal D j z ω t =
      z * (D.unitJet ω 0 + D.unitJet ω 1) * (Real.sin t : ℂ) := by
  have hlocal (r : Position) :
      (JetKernel.localize D.p (infraredScale D.shell j) ⟨fun _ => 0, fun _ _ => 0, 0⟩).value
        2 (jetQuadraticWord ω JetMultiIndex.zero) ![0, r] = 0 := by
    simp [JetKernel.localize, JetKernel.finSum, JetKernel.add, jetLocalQuadratic,
      jetLocalQuartic, JetKernel.onsite]
  let F (wa : Fin 2 × Fin 2) (r : Position) :=
    (z * D.unitJet wa.1 wa.2) *
      ((sineSlope D.p wa.1 wa.2).value 2 (jetQuadraticWord ω JetMultiIndex.zero) ![0, r] *
        positionCharacter (-(t, t)) r)
  have hs (wa : Fin 2 × Fin 2) := (chartSineSlope_diagonal_hasSum D.p wa.1 ω wa.2 t).mul_left
    (z * D.unitJet wa.1 wa.2)
  unfold chartCenteredKineticDiagonal
  calc
    _ = ∑' r, ∑ wa, F wa r := by
      apply tsum_congr
      intro r
      simp only [KernelChart.kin, KernelChart.embed, hD, JetKernel.add, JetKernel.finSum,
        JetKernel.smul, hlocal, zero_add, Finset.sum_mul, F, mul_assoc]
    _ = ∑ wa : Fin 2 × Fin 2,
        z * D.unitJet wa.1 wa.2 * (if wa.1 = ω then (Real.sin t : ℂ) else 0) := by
      rw [Summable.tsum_finsetSum (fun wa _ => (hs wa).summable)]
      exact Finset.sum_congr rfl (fun wa _ => (hs wa).tsum_eq)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      fin_cases ω <;> simp [Fin.sum_univ_two] <;> ring

/-- The actual fixed common sine embedding and the folded native
kinetic stencil differ already on the conserving slow-momentum germ. -/
theorem chartCenteredKineticDiagonal_ne_native_of_sine (D : KernelChart)
    (hD : D.loc = .sine) (j : ℕ) {z : ℂ} (hz : z ≠ 0) (ω : Fin 2) {d : ℝ} (hd : 0 < d) :
    ¬ ∀ t : ℝ, |t| < d →
      chartCellKineticSymbol ω z (t, t) = chartCenteredKineticDiagonal D j z ω t := by
  apply chartCellKineticSymbol_ne_odd_germ ω hz _ _ hd
  intro t
  simp only [chartCenteredKineticDiagonal_eq_of_sine D hD, Real.sin_neg,
    Complex.ofReal_neg, mul_neg]

end TiltedIsing.Impl.Reference.GMT17Native
