-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsCore
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Prod

import Mathlib.Tactic

/-!
# Free honeycomb pressure identities

The pressure and its Jensen evaluation are from §5.1 [`sec:fat-determinant`].
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- The logarithmic Kasteleyn-symbol integrand, including its zero-value convention
(§5.1 [`sec:fat-determinant`]). -/
noncomputable def pressureLogIntegrand (w : LiquidHoneycombWeights)
    (k : ℝ × ℝ) : ℝ := Real.log ‖kasteleynSymbol w k‖

/-- The integral of the logarithmic symbol over the momentum square before normalization
(§5.1 [`sec:fat-determinant`]). -/
noncomputable def pressureBoxIntegral (w : LiquidHoneycombWeights) : ℝ :=
  ∫ k in momentumSquare, pressureLogIntegrand w k ∂(volume.prod volume)

/-- The normalized free pressure is the logarithmic-symbol integral on the momentum square
(§5.1 [`sec:fat-determinant`]). -/
theorem freeDimerPressure_eq_pressureBoxIntegral (w : LiquidHoneycombWeights) :
    freeDimerPressure w = (((2 * Real.pi) ^ 2 : ℝ)⁻¹) * pressureBoxIntegral w := by
  classical
  have hfun : freeDimerPressureIntegrand w =
      Set.indicator momentumSquare (pressureLogIntegrand w) := by
    funext k
    by_cases hk : k ∈ momentumSquare
    · by_cases hμ : kasteleynSymbol w k = 0
      · simp [freeDimerPressureIntegrand, pressureLogIntegrand, hk, hμ]
      · simp [freeDimerPressureIntegrand, pressureLogIntegrand, hk, hμ]
    · simp [freeDimerPressureIntegrand, hk]
  have hsquare : MeasurableSet momentumSquare := by
    simpa [momentumSquare] using
      (isCompact_Icc.prod isCompact_Icc).measurableSet
  rw [freeDimerPressure, hfun, MeasureTheory.integral_indicator
    hsquare]
  rfl

/-- The two edge-weight transpositions generating all honeycomb weight relabelings. -/
def swapABLiquidWeights (w : LiquidHoneycombWeights) : LiquidHoneycombWeights where
  a := w.b
  b := w.a
  c := w.c
  a_pos := w.b_pos
  b_pos := w.a_pos
  c_pos := w.c_pos
  a_lt := by linarith [w.b_lt]
  b_lt := by linarith [w.a_lt]
  c_lt := by linarith [w.c_lt]
  max_eq_one := by simpa [max_comm, max_left_comm, max_assoc] using w.max_eq_one

/-- The second generating transposition, retaining positivity, liquidity, and normalization. -/
def swapBCLiquidWeights (w : LiquidHoneycombWeights) : LiquidHoneycombWeights where
  a := w.a
  b := w.c
  c := w.b
  a_pos := w.a_pos
  b_pos := w.c_pos
  c_pos := w.b_pos
  a_lt := by linarith [w.a_lt]
  b_lt := by linarith [w.c_lt]
  c_lt := by linarith [w.b_lt]
  max_eq_one := by simpa [max_comm, max_left_comm, max_assoc] using w.max_eq_one

/-- `pressureLogIntegrand` is `2π`-periodic in its second momentum coordinate. -/
private theorem pressureLogIntegrand_periodic_second (w : LiquidHoneycombWeights)
    (x : ℝ) : Function.Periodic (fun y => pressureLogIntegrand w (x, y)) (2 * Real.pi) := by
  intro y
  have hphase : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have harg : Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        (2 * Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [harg]
    exact Complex.exp_two_pi_mul_I
  have hexp : Complex.exp (Complex.I * ((y + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) := by
    rw [show Complex.I * ((y + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (y : ℂ) + Complex.I * ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add, hphase, mul_one]
  have hsymbol : kasteleynSymbol w (x, y + 2 * Real.pi) =
      kasteleynSymbol w (x, y) := by
    simp only [kasteleynSymbol, Prod.fst, Prod.snd]
    rw [hexp]
  change Real.log ‖kasteleynSymbol w (x, y + 2 * Real.pi)‖ =
    Real.log ‖kasteleynSymbol w (x, y)‖
  rw [hsymbol]

/-- Convert the square integral to two interval integrals with the same endpoint convention. -/
private theorem pressureBoxIntegral_eq_intervalIntegrals (w : LiquidHoneycombWeights) :
    pressureBoxIntegral w =
      ∫ x in -Real.pi..Real.pi, ∫ y in -Real.pi..Real.pi,
        pressureLogIntegrand w (x, y) := by
  unfold pressureBoxIntegral momentumSquare
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hprod : Integrable (pressureLogIntegrand w)
      ((volume.restrict (Set.Icc (-Real.pi) Real.pi)).prod
        (volume.restrict (Set.Icc (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact kasteleynLogNorm_integrableOn_momentumSquare w
  rw [← Measure.prod_restrict]
  rw [MeasureTheory.integral_prod (pressureLogIntegrand w) hprod]
  have hinner (x : ℝ) :
      (∫ y in Set.Icc (-Real.pi) Real.pi, pressureLogIntegrand w (x, y) ∂volume) =
        ∫ y in -Real.pi..Real.pi, pressureLogIntegrand w (x, y) := by
    rw [integral_Icc_eq_integral_Ioc]
    exact (intervalIntegral.integral_of_le hπ).symm
  rw [show (fun x => ∫ y in Set.Icc (-Real.pi) Real.pi,
      pressureLogIntegrand w (x, y) ∂volume) =
      fun x => ∫ y in -Real.pi..Real.pi, pressureLogIntegrand w (x, y) from funext hinner]
  rw [integral_Icc_eq_integral_Ioc]
  exact (intervalIntegral.integral_of_le hπ).symm

/-- Integrating a periodic slice over one full period is unchanged by translating its argument. -/
private theorem intervalIntegral_periodic_shift (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi)) (x : ℝ) :
    (∫ y in -Real.pi..Real.pi, f (y - x)) =
      ∫ y in -Real.pi..Real.pi, f y := by
  rw [intervalIntegral.integral_comp_sub_right]
  have hperiod := hf.intervalIntegral_add_eq (-Real.pi - x) (-Real.pi)
  have hleft : (-Real.pi - x) + 2 * Real.pi = Real.pi - x := by ring
  have hright : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hleft, hright] at hperiod
  exact hperiod

/-- A shear and reflection of the two momentum coordinates preserve the pressure box integral
for functions periodic in the second coordinate. This is the torus change of variables used for
the `a`/`b` edge relabeling in §5.1 [`sec:fat-determinant`]. -/
private theorem intervalBox_reflectShear (f : ℝ → ℝ → ℝ)
    (hper : ∀ x, Function.Periodic (fun y => f x y) (2 * Real.pi)) :
    (∫ x in -Real.pi..Real.pi, ∫ y in -Real.pi..Real.pi, f (-x) (y - x)) =
      ∫ x in -Real.pi..Real.pi, ∫ y in -Real.pi..Real.pi, f x y := by
  have hinner : ∀ x,
      (∫ y in -Real.pi..Real.pi, f (-x) (y - x)) =
        ∫ y in -Real.pi..Real.pi, f (-x) y := by
    intro x
    exact intervalIntegral_periodic_shift (fun y => f (-x) y) (hper (-x)) x
  let g : ℝ → ℝ := fun x => ∫ y in -Real.pi..Real.pi, f x y
  calc
    (∫ x in -Real.pi..Real.pi, ∫ y in -Real.pi..Real.pi, f (-x) (y - x))
        = ∫ x in -Real.pi..Real.pi, g (-x) := by
            apply intervalIntegral.integral_congr
            intro x hx
            exact hinner x
    _ = ∫ x in -Real.pi..Real.pi, g x := by
          rw [intervalIntegral.integral_comp_neg]
          simp only [neg_neg]
    _ = ∫ x in -Real.pi..Real.pi, ∫ y in -Real.pi..Real.pi, f x y := rfl

/-- Swapping the first two honeycomb edge weights is a measure-preserving shear of the momentum
torus, with a unimodular factor on the Kasteleyn symbol (§5.1 [`sec:fat-determinant`]). -/
theorem freeDimerPressure_swapAB (w : LiquidHoneycombWeights) :
    freeDimerPressure (swapABLiquidWeights w) = freeDimerPressure w := by
  rw [freeDimerPressure_eq_pressureBoxIntegral (swapABLiquidWeights w)]
  rw [freeDimerPressure_eq_pressureBoxIntegral w]
  rw [pressureBoxIntegral_eq_intervalIntegrals (swapABLiquidWeights w)]
  rw [pressureBoxIntegral_eq_intervalIntegrals w]
  have hpoint (x y : ℝ) :
      pressureLogIntegrand (swapABLiquidWeights w) (x, y) =
        pressureLogIntegrand w (-x, y - x) := by
    have hsymbol : kasteleynSymbol (swapABLiquidWeights w) (x, y) =
        Complex.exp (Complex.I * (x : ℂ)) *
          kasteleynSymbol w (-x, y - x) := by
      have hminus : Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) =
          (Complex.exp (Complex.I * (x : ℂ)))⁻¹ := by
        rw [show Complex.I * ((-x : ℝ) : ℂ) = -(Complex.I * (x : ℂ)) by
          push_cast; ring, Complex.exp_neg]
      have hdiff : Complex.exp (Complex.I * ((y - x : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (y : ℂ)) *
            (Complex.exp (Complex.I * (x : ℂ)))⁻¹ := by
        rw [show Complex.I * ((y - x : ℝ) : ℂ) =
          Complex.I * (y : ℂ) - Complex.I * (x : ℂ) by push_cast; ring,
          Complex.exp_sub, div_eq_mul_inv]
      simp only [kasteleynSymbol, swapABLiquidWeights, Prod.fst, Prod.snd]
      rw [hminus, hdiff]
      field_simp [Complex.exp_ne_zero]
      ring
    rw [pressureLogIntegrand, pressureLogIntegrand, hsymbol, norm_mul]
    have hnorm : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
      simpa using Complex.norm_exp_I_mul_ofReal x
    rw [hnorm, one_mul]
  have hin (x : ℝ) :
      (∫ y in -Real.pi..Real.pi,
        pressureLogIntegrand (swapABLiquidWeights w) (x, y)) =
      ∫ y in -Real.pi..Real.pi,
        pressureLogIntegrand w (-x, y - x) := by
    apply intervalIntegral.integral_congr
    intro y hy
    exact hpoint x y
  rw [show (∫ x in -Real.pi..Real.pi,
      ∫ y in -Real.pi..Real.pi,
        pressureLogIntegrand (swapABLiquidWeights w) (x, y)) =
      ∫ x in -Real.pi..Real.pi,
        ∫ y in -Real.pi..Real.pi,
          pressureLogIntegrand w (-x, y - x) from by
            apply intervalIntegral.integral_congr
            intro x hx
            exact hin x]
  exact congrArg (fun z : ℝ => (((2 * Real.pi) ^ 2 : ℝ)⁻¹) * z)
    (intervalBox_reflectShear (fun x y => pressureLogIntegrand w (x, y))
      (pressureLogIntegrand_periodic_second w))

/-- Swapping the second and third edge weights preserves the pressure by transposing the two
momentum coordinates on the square. This is the other generator of the weight permutations. -/
theorem freeDimerPressure_swapBC (w : LiquidHoneycombWeights) :
    freeDimerPressure (swapBCLiquidWeights w) = freeDimerPressure w := by
  have hbox : pressureBoxIntegral (swapBCLiquidWeights w) = pressureBoxIntegral w := by
    unfold pressureBoxIntegral
    have hpoint (x y : ℝ) :
        pressureLogIntegrand (swapBCLiquidWeights w) (x, y) =
          pressureLogIntegrand w (y, x) := by
      simp [pressureLogIntegrand, kasteleynSymbol, swapBCLiquidWeights,
        add_comm, add_left_comm, add_assoc]
    rw [show (fun k : ℝ × ℝ => pressureLogIntegrand (swapBCLiquidWeights w) k) =
        fun k => pressureLogIntegrand w k.swap from by
          funext k
          exact hpoint k.1 k.2]
    simpa [momentumSquare] using
      (MeasureTheory.setIntegral_prod_swap (Set.Icc (-Real.pi) Real.pi)
        (Set.Icc (-Real.pi) Real.pi) (pressureLogIntegrand w))
  calc
    freeDimerPressure (swapBCLiquidWeights w) =
        (((2 * Real.pi) ^ 2 : ℝ)⁻¹) * pressureBoxIntegral (swapBCLiquidWeights w) :=
      freeDimerPressure_eq_pressureBoxIntegral (swapBCLiquidWeights w)
    _ = (((2 * Real.pi) ^ 2 : ℝ)⁻¹) * pressureBoxIntegral w := congrArg _ hbox
    _ = freeDimerPressure w := (freeDimerPressure_eq_pressureBoxIntegral w).symm

private theorem pressureLogIntegrand_translate_second (w : LiquidHoneycombWeights)
    (x y s : ℝ) (hs : s = 2 * Real.pi ∨ s = -(2 * Real.pi)) :
    pressureLogIntegrand w (x, y + s) = pressureLogIntegrand w (x, y) := by
  rcases hs with hs | hs
  · subst s
    exact pressureLogIntegrand_periodic_second w x y
  · subst s
    have h := (pressureLogIntegrand_periodic_second w x (y - 2 * Real.pi)).symm
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h

/-- Translation of the second momentum coordinate by one period preserves integrability on the
translated momentum square. -/
private def pressureTranslateEquiv (s : ℝ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  MeasurableEquiv.addRight (0, s)

private theorem pressureLogIntegrableOn_translate (w : LiquidHoneycombWeights)
    (s : ℝ) (hs : s = 2 * Real.pi ∨ s = -(2 * Real.pi)) :
    IntegrableOn (pressureLogIntegrand w)
      (pressureTranslateEquiv s '' momentumSquare) (volume.prod volume) := by
  let e := pressureTranslateEquiv s
  have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
    change MeasurePreserving (fun k : ℝ × ℝ => k + (0, s))
      (volume.prod volume) (volume.prod volume)
    exact MeasureTheory.measurePreserving_add_right (volume.prod volume) (0, s)
  have hcomp : (pressureLogIntegrand w) ∘ e = pressureLogIntegrand w := by
    funext k
    have heval : e k = (k.1, k.2 + s) := by
      change k + (0, s) = (k.1, k.2 + s)
      ext <;> simp [add_comm]
    change pressureLogIntegrand w (e k) = pressureLogIntegrand w k
    rw [heval]
    exact pressureLogIntegrand_translate_second w k.1 k.2 s hs
  have himage :
      IntegrableOn (pressureLogIntegrand w) (e '' momentumSquare) (volume.prod volume) ↔
        IntegrableOn ((pressureLogIntegrand w) ∘ e) momentumSquare (volume.prod volume) :=
    hmp.integrableOn_image e.measurableEmbedding
  have hbase : IntegrableOn ((pressureLogIntegrand w) ∘ e)
      momentumSquare (volume.prod volume) := by
    rw [hcomp]
    exact kasteleynLogNorm_integrableOn_momentumSquare w
  change IntegrableOn (pressureLogIntegrand w) (e '' momentumSquare) (volume.prod volume)
  exact himage.mpr hbase

private def pressureBigBox : Set (ℝ × ℝ) :=
  Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-3 * Real.pi) (3 * Real.pi)

/-- The logarithmic symbol remains integrable on the three-period rectangle needed for the
torus shear. Periodicity reduces this to three translates of the source momentum square. -/
private theorem pressureLogIntegrableOn_pressureBigBox (w : LiquidHoneycombWeights) :
    IntegrableOn (pressureLogIntegrand w) (pressureBigBox) (volume.prod volume) := by
  let squarePlus := pressureTranslateEquiv (2 * Real.pi) '' momentumSquare
  let squareMinus := pressureTranslateEquiv (-(2 * Real.pi)) '' momentumSquare
  have hbase : IntegrableOn (pressureLogIntegrand w) momentumSquare (volume.prod volume) :=
    kasteleynLogNorm_integrableOn_momentumSquare w
  have hplus : IntegrableOn (pressureLogIntegrand w) squarePlus (volume.prod volume) := by
    simpa [squarePlus] using
      (pressureLogIntegrableOn_translate w (2 * Real.pi) (Or.inl rfl))
  have hminus : IntegrableOn (pressureLogIntegrand w) squareMinus (volume.prod volume) := by
    simpa [squareMinus] using
      (pressureLogIntegrableOn_translate w (-(2 * Real.pi)) (Or.inr rfl))
  have hunion : IntegrableOn (pressureLogIntegrand w)
      ((momentumSquare ∪ squarePlus) ∪ squareMinus) (volume.prod volume) := by
    exact integrableOn_union.mpr ⟨integrableOn_union.mpr ⟨hbase, hplus⟩, hminus⟩
  apply hunion.mono_set
  intro k hk
  rcases k with ⟨x, y⟩
  change x ∈ Set.Icc (-Real.pi) Real.pi ∧
    y ∈ Set.Icc (-3 * Real.pi) (3 * Real.pi) at hk
  rcases hk with ⟨hx, hy⟩
  rcases hy with ⟨hyl, hyr⟩
  have hπ : 0 < Real.pi := Real.pi_pos
  by_cases hlo : y < -Real.pi
  · right
    refine ⟨(x, y + 2 * Real.pi), ?_, ?_⟩
    · change x ∈ Set.Icc (-Real.pi) Real.pi ∧
        y + 2 * Real.pi ∈ Set.Icc (-Real.pi) Real.pi
      constructor
      · exact hx
      · exact ⟨by linarith, by linarith⟩
    · change pressureTranslateEquiv (-(2 * Real.pi)) (x, y + 2 * Real.pi) = (x, y)
      simp [pressureTranslateEquiv, MeasurableEquiv.addRight, sub_eq_add_neg,
        add_assoc, add_comm, add_left_comm]
  · by_cases hhi : Real.pi < y
    · left
      right
      refine ⟨(x, y - 2 * Real.pi), ?_, ?_⟩
      · change x ∈ Set.Icc (-Real.pi) Real.pi ∧
          y - 2 * Real.pi ∈ Set.Icc (-Real.pi) Real.pi
        constructor
        · exact hx
        · exact ⟨by linarith, by linarith⟩
      · change pressureTranslateEquiv (2 * Real.pi) (x, y - 2 * Real.pi) = (x, y)
        simp [pressureTranslateEquiv, MeasurableEquiv.addRight, sub_eq_add_neg,
          add_assoc, add_comm, add_left_comm]
    · left
      left
      change x ∈ Set.Icc (-Real.pi) Real.pi ∧ y ∈ Set.Icc (-Real.pi) Real.pi
      exact ⟨hx, ⟨le_of_not_gt hlo, le_of_not_gt hhi⟩⟩

/-- The shear `(x,t) ↦ (x,x+t)` preserves product Lebesgue measure. -/
private theorem pressureShearIntegrableOn_square (w : LiquidHoneycombWeights) :
    IntegrableOn (fun k : ℝ × ℝ => pressureLogIntegrand w (k.1, k.1 + k.2))
      momentumSquare (volume.prod volume) := by
  let shearEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.shearSubRight ℝ).symm
  let shear : ℝ × ℝ → ℝ × ℝ := fun k => (k.1, k.1 + k.2)
  have hshear_eq : shear = shearEquiv := by
    funext k
    simp [shear, shearEquiv, MeasurableEquiv.shearSubRight,
      Equiv.prodShear, Equiv.subRight]
    ring
  have hshear : MeasurePreserving shear (volume.prod volume) (volume.prod volume) := by
    simpa [shear] using
      (MeasureTheory.measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ))
  have hshearEmb : MeasurableEmbedding shear := by
    rw [hshear_eq]
    exact shearEquiv.measurableEmbedding
  have himage : shear '' momentumSquare ⊆ pressureBigBox := by
    intro p hp
    rcases p with ⟨x, y⟩
    rcases (Set.mem_image shear momentumSquare (x, y)).mp hp with ⟨q, hq, heq⟩
    rcases q with ⟨u, v⟩
    change u ∈ Set.Icc (-Real.pi) Real.pi ∧ v ∈ Set.Icc (-Real.pi) Real.pi at hq
    rcases hq with ⟨hu, hv⟩
    change -Real.pi ≤ u ∧ u ≤ Real.pi at hu
    change -Real.pi ≤ v ∧ v ≤ Real.pi at hv
    rcases hu with ⟨hul, huu⟩
    rcases hv with ⟨hvl, hvu⟩
    change (u, u + v) = (x, y) at heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    change u ∈ Set.Icc (-Real.pi) Real.pi ∧
      u + v ∈ Set.Icc (-3 * Real.pi) (3 * Real.pi)
    constructor
    · exact ⟨hul, huu⟩
    · constructor <;> linarith [Real.pi_pos]
  have hbig := (pressureLogIntegrableOn_pressureBigBox w).mono_set himage
  have hiff : IntegrableOn (pressureLogIntegrand w) (shear '' momentumSquare)
      (volume.prod volume) ↔
      IntegrableOn (pressureLogIntegrand w ∘ shear) momentumSquare
        (volume.prod volume) :=
    hshear.integrableOn_image hshearEmb (f := pressureLogIntegrand w)
  simpa [Function.comp_def, shear] using hiff.mp hbig

/-- Jensen's circle average for one liquid pressure slice, written on `[-π,π]`. -/
private theorem pressureSliceJensen (z : ℂ) :
    (∫ x in -Real.pi..Real.pi,
      Real.log ‖(1 : ℂ) + Complex.exp (Complex.I * (x : ℂ)) * z‖) =
      (2 * Real.pi) * Real.log (max 1 ‖z‖) := by
  let f : ℝ → ℝ := fun x =>
    Real.log ‖(1 : ℂ) + Complex.exp (Complex.I * (x : ℂ)) * z‖
  let g : ℝ → ℝ := fun x => Real.log ‖circleMap 0 1 x + z‖
  have hperiod : Function.Periodic g (2 * Real.pi) := by
    intro x
    change Real.log ‖circleMap 0 1 (x + 2 * Real.pi) + z‖ =
      Real.log ‖circleMap 0 1 x + z‖
    have hcircle : circleMap 0 1 (x + 2 * Real.pi) = circleMap 0 1 x := by
      simp only [circleMap, zero_add, one_mul]
      rw [show ((x + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (x : ℂ) * Complex.I + (2 * Real.pi : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hcircle]
  have hfactor (x : ℝ) : f x = g (-x) := by
    have hphase : Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) *
        ((1 : ℂ) + Complex.exp (Complex.I * (x : ℂ)) * z) =
        Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) + z := by
      have hprod : Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (x : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        have harg : Complex.I * ((-x : ℝ) : ℂ) + Complex.I * (x : ℂ) = 0 := by
          push_cast
          ring
        rw [harg, Complex.exp_zero]
      calc
        _ = Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) +
            (Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (x : ℂ))) * z := by ring
        _ = Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) + z := by rw [hprod]; simp
    have hnorm : ‖Complex.exp (Complex.I * ((-x : ℝ) : ℂ))‖ = 1 := by
      simpa using Complex.norm_exp_I_mul_ofReal (-x)
    change Real.log ‖(1 : ℂ) + Complex.exp (Complex.I * (x : ℂ)) * z‖ =
      Real.log ‖circleMap 0 1 (-x) + z‖
    have hcircle : circleMap (0 : ℂ) 1 (-x) =
        Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) := by
      simp only [circleMap, zero_add, one_mul]
      congr 1
      push_cast
      ring_nf
    rw [hcircle]
    congr 1
    calc
      ‖(1 : ℂ) + Complex.exp (Complex.I * (x : ℂ)) * z‖ =
          ‖Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) *
            ((1 : ℂ) + Complex.exp (Complex.I * (x : ℂ)) * z)‖ := by
              rw [norm_mul, hnorm, one_mul]
      _ = ‖Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) + z‖ := by rw [hphase]
  have hreflection : (∫ x in -Real.pi..Real.pi, f x) =
      ∫ x in -Real.pi..Real.pi, g x := by
    calc
      _ = ∫ x in -Real.pi..Real.pi, g (-x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact hfactor x
      _ = ∫ x in -Real.pi..Real.pi, g x := by
        rw [intervalIntegral.integral_comp_neg]
        simp only [neg_neg]
  have hshift := hperiod.intervalIntegral_add_eq (-Real.pi) 0
  have hshift' : (∫ x in -Real.pi..Real.pi, g x) =
      ∫ x in 0..2 * Real.pi, g x := by
    have hleft : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [hleft, zero_add] at hshift
    exact hshift
  have havg : Real.circleAverage (fun ζ : ℂ => Real.log ‖ζ + z‖) 0 1 =
      Real.log (max 1 ‖z‖) := by
    rw [circleAverage_log_norm_add_const_eq_posLog,
      Real.posLog_eq_log_max_one (norm_nonneg z)]
  have havg' : (2 * Real.pi)⁻¹ * (∫ x in 0..2 * Real.pi, g x) =
      Real.log (max 1 ‖z‖) := by
    simpa [Real.circleAverage_def, smul_eq_mul, g] using havg
  have htwo : 2 * Real.pi ≠ 0 := ne_of_gt (by positivity)
  calc
    (∫ x in -Real.pi..Real.pi, f x) = ∫ x in -Real.pi..Real.pi, g x := hreflection
    _ = ∫ x in 0..2 * Real.pi, g x := hshift'
    _ = (2 * Real.pi) * Real.log (max 1 ‖z‖) := by
      rw [← havg']
      field_simp [htwo]

/-- Put a normalized liquid weight triple into the source's convention `a = 1`, using the
coordinate transpositions of the honeycomb edge directions (§5.1 [`sec:fat-determinant`]). -/
noncomputable def pressureRelabelFirstMax (w : LiquidHoneycombWeights) :
    LiquidHoneycombWeights := by
  classical
  exact if w.a = 1 then w else if w.b = 1 then swapABLiquidWeights w
    else swapABLiquidWeights (swapBCLiquidWeights w)

private theorem pressureRelabelFirstMax_a (w : LiquidHoneycombWeights) :
    (pressureRelabelFirstMax w).a = 1 := by
  classical
  have ha_le : w.a ≤ 1 := by
    have h := le_max_left w.a (max w.b w.c)
    rw [w.max_eq_one] at h
    exact h
  have hb_le : w.b ≤ 1 := by
    have h := le_trans (le_max_left w.b w.c) (le_max_right w.a (max w.b w.c))
    rw [w.max_eq_one] at h
    exact h
  have hc_le : w.c ≤ 1 := by
    have h := le_trans (le_max_right w.b w.c) (le_max_right w.a (max w.b w.c))
    rw [w.max_eq_one] at h
    exact h
  by_cases ha : w.a = 1
  · simp [pressureRelabelFirstMax, ha]
  · by_cases hb : w.b = 1
    · simp [pressureRelabelFirstMax, ha, hb, swapABLiquidWeights]
    · have hc : w.c = 1 := by
        by_contra hc
        have h1 : w.a < 1 := lt_of_le_of_ne ha_le ha
        have h2 : w.b < 1 := lt_of_le_of_ne hb_le hb
        have h3 : w.c < 1 := lt_of_le_of_ne hc_le hc
        have hlt : max w.a (max w.b w.c) < 1 :=
          max_lt_iff.mpr ⟨h1, max_lt_iff.mpr ⟨h2, h3⟩⟩
        rw [w.max_eq_one] at hlt
        exact (lt_irrefl 1) hlt
      simp [pressureRelabelFirstMax, ha, hb, hc,
        swapABLiquidWeights, swapBCLiquidWeights]

private theorem pressure_free_invariant_relabel (w : LiquidHoneycombWeights) :
    freeDimerPressure (pressureRelabelFirstMax w) = freeDimerPressure w := by
  classical
  by_cases ha : w.a = 1
  · simp [pressureRelabelFirstMax, ha]
  · by_cases hb : w.b = 1
    · simpa [pressureRelabelFirstMax, ha, hb] using
        (freeDimerPressure_swapAB w)
    · simp only [pressureRelabelFirstMax, ha, hb, ↓reduceIte]
      rw [freeDimerPressure_swapAB, freeDimerPressure_swapBC]

private theorem pressureLogIntegrableOn_reflectShear (w : LiquidHoneycombWeights) :
    IntegrableOn (fun k : ℝ × ℝ => pressureLogIntegrand w (-k.1, k.2 - k.1))
      momentumSquare (volume.prod volume) := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.neg ℝ) (MeasurableEquiv.refl ℝ)
  let f : ℝ × ℝ → ℝ := fun k => pressureLogIntegrand w (k.1, k.1 + k.2)
  have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
    change MeasurePreserving (fun k : ℝ × ℝ => (-k.1, k.2))
      (volume.prod volume) (volume.prod volume)
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasureTheory.MeasurePreserving.id (volume : Measure ℝ))
  have himage : e '' momentumSquare = momentumSquare := by
    ext k
    rcases k with ⟨x, y⟩
    constructor
    · rintro ⟨q, hq, hqeq⟩
      rcases q with ⟨u, v⟩
      change u ∈ Set.Icc (-Real.pi) Real.pi ∧ v ∈ Set.Icc (-Real.pi) Real.pi at hq
      simp only [Set.mem_Icc] at hq
      change (-u, v) = (x, y) at hqeq
      simp only [Prod.mk.injEq] at hqeq
      rcases hqeq with ⟨rfl, rfl⟩
      simp only [momentumSquare, Set.mem_prod, Set.mem_Icc]
      change (-Real.pi ≤ -u ∧ -u ≤ Real.pi) ∧
        (-Real.pi ≤ v ∧ v ≤ Real.pi)
      rcases hq with ⟨⟨hul, huu⟩, ⟨hvl, hvu⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨hvl, hvu⟩⟩
    · intro hk
      simp only [momentumSquare, Set.mem_prod, Set.mem_Icc] at hk ⊢
      rcases hk with ⟨⟨hxl, hxu⟩, ⟨hyl, hyu⟩⟩
      refine ⟨(-x, y), ?_, ?_⟩
      · simp only [momentumSquare, Set.mem_prod, Set.mem_Icc]
        exact ⟨⟨by linarith, by linarith⟩, ⟨hyl, hyu⟩⟩
      · simp [e, MeasurableEquiv.prodCongr]
  have hiff : IntegrableOn f (e '' momentumSquare) (volume.prod volume) ↔
      IntegrableOn (f ∘ e) momentumSquare (volume.prod volume) :=
    hmp.integrableOn_image e.measurableEmbedding (f := f)
  have hbase : IntegrableOn f momentumSquare (volume.prod volume) := by
    simpa [f] using pressureShearIntegrableOn_square w
  have hcomp := hiff.mp (by simpa [himage] using hbase)
  have heval : (f ∘ e) = fun k : ℝ × ℝ =>
      pressureLogIntegrand w (-k.1, k.2 - k.1) := by
    funext k
    change pressureLogIntegrand w (-k.1, -k.1 + k.2) =
      pressureLogIntegrand w (-k.1, k.2 - k.1)
    apply congrArg (pressureLogIntegrand w)
    apply Prod.ext
    · rfl
    · ring
  rw [heval] at hcomp
  exact hcomp

/-- The source pressure polynomial integrated after the shear has an integrable reflected
integrand; this supplies Fubini's hypothesis for the two interval coordinates. -/
private theorem pressureReflectShear_interval_swap (w : LiquidHoneycombWeights) :
    (∫ x in -Real.pi..Real.pi, ∫ y in -Real.pi..Real.pi,
      pressureLogIntegrand w (-x, y - x)) =
    ∫ y in -Real.pi..Real.pi, ∫ x in -Real.pi..Real.pi,
      pressureLogIntegrand w (-x, y - x) := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hsub : Set.uIoc (-Real.pi) Real.pi ×ˢ Set.uIoc (-Real.pi) Real.pi ⊆
      momentumSquare := by
    intro k hk
    rcases k with ⟨x, y⟩
    change x ∈ Set.uIoc (-Real.pi) Real.pi ∧ y ∈ Set.uIoc (-Real.pi) Real.pi at hk
    rcases hk with ⟨hx, hy⟩
    have hx' : x ∈ Set.uIcc (-Real.pi) Real.pi := Set.uIoc_subset_uIcc hx
    have hy' : y ∈ Set.uIcc (-Real.pi) Real.pi := Set.uIoc_subset_uIcc hy
    change x ∈ Set.Icc (-Real.pi) Real.pi ∧ y ∈ Set.Icc (-Real.pi) Real.pi
    simpa [Set.uIcc_of_le hπ] using And.intro hx' hy'
  have hint : IntegrableOn (Function.uncurry (fun x y : ℝ =>
      pressureLogIntegrand w (-x, y - x)))
      (Set.uIoc (-Real.pi) Real.pi ×ˢ Set.uIoc (-Real.pi) Real.pi)
      (volume.prod volume) :=
    (pressureLogIntegrableOn_reflectShear w).mono_set hsub
  exact MeasureTheory.intervalIntegral_intervalIntegral_swap hint

private theorem pressureRelabeled_boxIntegral (w : LiquidHoneycombWeights)
    (ha : w.a = 1) :
    freeDimerPressure w = (2 * Real.pi)⁻¹ *
      (∫ t in -Real.pi..Real.pi,
        Real.log (max 1 ‖(w.b : ℂ) + (w.c : ℂ) *
          Complex.exp (Complex.I * (t : ℂ))‖)) := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hpoint (x t : ℝ) :
      pressureLogIntegrand w (-x, t - x) =
        Real.log ‖(1 : ℂ) + Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) *
          ((w.b : ℂ) + (w.c : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ := by
    have hexp : Complex.exp (Complex.I * ((t - x : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ)) *
          Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) := by
      rw [show Complex.I * ((t - x : ℝ) : ℂ) =
        Complex.I * (t : ℂ) + Complex.I * ((-x : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_add]
    have hsym : kasteleynSymbol w (-x, t - x) =
        (1 : ℂ) + Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) *
          ((w.b : ℂ) + (w.c : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by
      rw [kasteleynSymbol, ha]
      rw [hexp]
      push_cast
      ring
    rw [pressureLogIntegrand, hsym]
  have hperiod : ∀ x, Function.Periodic (fun y => pressureLogIntegrand w (x, y))
      (2 * Real.pi) := pressureLogIntegrand_periodic_second w
  have hdouble := intervalBox_reflectShear
      (fun x y => pressureLogIntegrand w (x, y)) hperiod
  have hswap := pressureReflectShear_interval_swap w
  have hjensen (t : ℝ) :
      (∫ x in -Real.pi..Real.pi,
        Real.log ‖(1 : ℂ) + Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) *
          ((w.b : ℂ) + (w.c : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖) =
      (2 * Real.pi) * Real.log (max 1 ‖(w.b : ℂ) + (w.c : ℂ) *
        Complex.exp (Complex.I * (t : ℂ))‖) := by
    have hreflect : (∫ x in -Real.pi..Real.pi,
        Real.log ‖(1 : ℂ) + Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) *
          ((w.b : ℂ) + (w.c : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖) =
      ∫ x in -Real.pi..Real.pi,
        Real.log ‖(1 : ℂ) + Complex.exp (Complex.I * (x : ℂ)) *
          ((w.b : ℂ) + (w.c : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ := by
      let q : ℝ → ℝ := fun x => Real.log ‖(1 : ℂ) +
        Complex.exp (Complex.I * (x : ℂ)) *
          ((w.b : ℂ) + (w.c : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖
      change (∫ x in -Real.pi..Real.pi, q (-x)) =
        ∫ x in -Real.pi..Real.pi, q x
      rw [intervalIntegral.integral_comp_neg]
      simp only [neg_neg]
    rw [hreflect]
    exact pressureSliceJensen
      ((w.b : ℂ) + (w.c : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
  have hinner : (∫ t in -Real.pi..Real.pi,
      Real.log (max 1 ‖(w.b : ℂ) + (w.c : ℂ) *
        Complex.exp (Complex.I * (t : ℂ))‖)) =
      (2 * Real.pi)⁻¹ *
        (∫ t in -Real.pi..Real.pi,
          (2 * Real.pi) * Real.log (max 1 ‖(w.b : ℂ) + (w.c : ℂ) *
            Complex.exp (Complex.I * (t : ℂ))‖)) := by
    rw [intervalIntegral.integral_const_mul]
    field_simp [ne_of_gt (by positivity : 0 < 2 * Real.pi)]
  rw [freeDimerPressure_eq_pressureBoxIntegral,
    pressureBoxIntegral_eq_intervalIntegrals]
  rw [← hdouble, hswap]
  have hreplace : (∫ t in -Real.pi..Real.pi, ∫ x in -Real.pi..Real.pi,
      pressureLogIntegrand w (-x, t - x)) =
      ∫ t in -Real.pi..Real.pi, ∫ x in -Real.pi..Real.pi,
        Real.log ‖(1 : ℂ) + Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) *
          ((w.b : ℂ) + (w.c : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ := by
    apply intervalIntegral.integral_congr
    intro t ht
    apply intervalIntegral.integral_congr
    intro x hx
    exact hpoint x t
  rw [hreplace]
  have hby_t : (∫ t in -Real.pi..Real.pi, ∫ x in -Real.pi..Real.pi,
      Real.log ‖(1 : ℂ) + Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) *
        ((w.b : ℂ) + (w.c : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖) =
      ∫ t in -Real.pi..Real.pi,
        (2 * Real.pi) * Real.log (max 1 ‖(w.b : ℂ) + (w.c : ℂ) *
          Complex.exp (Complex.I * (t : ℂ))‖) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact hjensen t
  rw [hby_t, hinner]
  have htwo : 2 * Real.pi ≠ 0 := ne_of_gt (by positivity)
  field_simp [htwo]

/-- Jensen's formula gives positive free pressure. The relabelled weights have `a=1`, and the
two generating transpositions preserve pressure (§5.1 [`sec:fat-determinant`]). -/
theorem fatPatternPositivePressure (w : LiquidHoneycombWeights) :
    let u := pressureRelabelFirstMax w
    freeDimerPressure w = (2 * Real.pi)⁻¹ *
      (∫ t in -Real.pi..Real.pi,
        Real.log (max 1 ‖(u.b : ℂ) + (u.c : ℂ) *
          Complex.exp (Complex.I * (t : ℂ))‖)) ∧
      0 < freeDimerPressure w := by
  classical
  let u := pressureRelabelFirstMax w
  have hu : u.a = 1 := pressureRelabelFirstMax_a w
  have hpressure : freeDimerPressure u = (2 * Real.pi)⁻¹ *
      (∫ t in -Real.pi..Real.pi,
        Real.log (max 1 ‖(u.b : ℂ) + (u.c : ℂ) *
          Complex.exp (Complex.I * (t : ℂ))‖)) :=
    pressureRelabeled_boxIntegral u hu
  have hinv : freeDimerPressure u = freeDimerPressure w :=
    pressure_free_invariant_relabel w
  refine ⟨?_, ?_⟩
  · simpa [u] using hinv.symm.trans hpressure
  · rw [← hinv, hpressure]
    let g : ℝ → ℝ := fun t => Real.log (max 1 ‖(u.b : ℂ) +
      (u.c : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖)
    have hcont : Continuous g := by
      have hnorm : Continuous (fun t : ℝ => ‖(u.b : ℂ) +
          (u.c : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖) := by fun_prop
      convert Real.continuous_posLog.comp hnorm using 1
      funext t
      exact (Real.posLog_eq_log_max_one (norm_nonneg _)).symm
    have hpositive : 1 < u.b + u.c := by
      simpa [hu] using u.a_lt
    have hzero : 0 < g 0 := by
      dsimp [g]
      have hnorm : ‖(u.b : ℂ) + (u.c : ℂ) * Complex.exp (Complex.I * (0 : ℝ))‖ =
          u.b + u.c := by
        calc
          _ = ‖((u.b + u.c : ℝ) : ℂ)‖ := by
            simp [Complex.ofReal_add]
          _ = u.b + u.c := by
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [u.b_pos, u.c_pos])]
      have hnorm' : ‖(u.b : ℂ) + (u.c : ℂ) * Complex.exp (Complex.I * 0)‖ =
          u.b + u.c := by simpa using hnorm
      rw [hnorm', max_eq_right hpositive.le]
      exact Real.log_pos hpositive
    have hint : 0 < ∫ t in -Real.pi..Real.pi, g t := by
      apply intervalIntegral.integral_pos (by linarith [Real.pi_pos])
        hcont.continuousOn
      · intro t ht
        exact Real.log_nonneg (le_max_left 1 _)
      · refine ⟨0, ?_, hzero⟩
        constructor <;> linarith [Real.pi_pos]
    have hscale : 0 < (2 * Real.pi)⁻¹ := by positivity
    exact mul_pos hscale hint

/-!
### Statement — `prop:fat_pattern#positive-pressure`

Lean statement, verbatim:

```lean
theorem fatPatternPositivePressure (w : LiquidHoneycombWeights) :
    let u := pressureRelabelFirstMax w
    freeDimerPressure w = (2 * Real.pi)⁻¹ *
      (∫ t in -Real.pi..Real.pi,
        Real.log (max 1 ‖(u.b : ℂ) + (u.c : ℂ) *
          Complex.exp (Complex.I * (t : ℂ))‖)) ∧
      0 < freeDimerPressure w
```

- Positive normalized liquid weights and strict triangle inequalities: encoded by the argument
  `w : LiquidHoneycombWeights`.
- `max(a,b,c)=1`: encoded by `w.max_eq_one` in the carrier.
- Relabel so `a=1`: `u` is `pressureRelabelFirstMax w`; `pressureRelabelFirstMax_a` proves `u.a=1`.
- Integrate over `t∈[-π,π]`: the interval integral in the first conjunct.
- Jensen identity: the equality in the first conjunct.
- Strict positivity: the second conjunct.
- Permutation symmetry used for relabeling: `freeDimerPressure_swapAB` and
  `freeDimerPressure_swapBC`.
- The factor `‖·‖` is the complex modulus, expressed using the norm on `ℂ`.
-/


end TiltedIsing.Impl.RG

end
