-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AllOrderReferencePeriodization
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! # Fourier coefficients of the genuine spectral periodization (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]) -/

@[expose] public section

namespace TiltedIsing.Impl.RG
open MeasureTheory Set
open scoped FourierTransform

/-- Central unit cell translated by the integer vector z. -/
def referenceSamplingCell (z : ℤ × ℤ) : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ Ioc ((z.1 : ℝ) - 1/2) ((z.1 : ℝ) + 1/2) ∧
    x 1 ∈ Ioc ((z.2 : ℝ) - 1/2) ((z.2 : ℝ) + 1/2)}

/-- The cells form a disjoint family, including their prescribed half-open faces. -/
theorem referenceSamplingCell_disjoint :
    Pairwise (Function.onFun Disjoint referenceSamplingCell) := by
  intro z w hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hne
  have hone (a b : ℤ) (t : ℝ)
      (ha : t ∈ Ioc ((a : ℝ)-1/2) ((a : ℝ)+1/2))
      (hb : t ∈ Ioc ((b : ℝ)-1/2) ((b : ℝ)+1/2)) : a = b := by
    have hab : (a : ℝ) < b + 1 := by linarith [ha.1, hb.2]
    have hba : (b : ℝ) < a + 1 := by linarith [hb.1, ha.2]
    have hab' : a < b + 1 := by exact_mod_cast hab
    have hba' : b < a + 1 := by exact_mod_cast hba
    omega
  exact Prod.ext (hone z.1 w.1 (x 0) hx.1 hy.1) (hone z.2 w.2 (x 1) hx.2 hy.2)

/-- Each unit cell is measurable. -/
theorem referenceSamplingCell_measurable (z : ℤ × ℤ) :
    MeasurableSet (referenceSamplingCell z) := by
  exact ((measurableSet_Ioc.preimage (measurable_pi_apply 0)).inter
    (measurableSet_Ioc.preimage (measurable_pi_apply 1)))

/-- The nine cells cover the open spectral cube (-1,1)². -/
theorem referenceSamplingCell_cover (x : Fin 2 → ℝ) (hx : ∀ i, |x i| < 1) :
    ∃ z ∈ ({-1,0,1} : Finset ℤ) ×ˢ ({-1,0,1} : Finset ℤ),
      x ∈ referenceSamplingCell z := by
  have hc (t : ℝ) (ht : |t| < 1) :
      ∃ a ∈ ({-1,0,1} : Finset ℤ), t ∈ Ioc ((a : ℝ)-1/2) ((a : ℝ)+1/2) := by
    rcases le_or_gt t (-(1/2 : ℝ)) with h | h
    · refine ⟨-1, by simp, ?_⟩
      simp only [Int.cast_neg, Int.cast_one, mem_Ioc]
      constructor <;> linarith [(abs_lt.mp ht).1]
    · rcases le_or_gt t (1/2 : ℝ) with h' | h'
      · exact ⟨0, by simp, by simpa using And.intro h h'⟩
      · refine ⟨1, by simp, ?_⟩
        simp only [Int.cast_one, mem_Ioc]
        constructor <;> linarith [(abs_lt.mp ht).2]
  obtain ⟨a, ha, hax⟩ := hc (x 0) (hx 0)
  obtain ⟨b, hb, hbx⟩ := hc (x 1) (hx 1)
  exact ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, hax,hbx⟩

private theorem referenceSamplingCell_shift (z : ℤ × ℤ) (x : Fin 2 → ℝ) :
    x + ![(z.1 : ℝ), (z.2 : ℝ)] ∈ referenceSamplingCell z ↔
      x ∈ referenceSamplingCell (0,0) := by
  simp only [referenceSamplingCell, Set.mem_setOf_eq, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Int.cast_zero, mem_Ioc]
  constructor <;> rintro ⟨⟨h0,h1⟩,h2,h3⟩ <;>
    constructor <;> constructor <;> linarith

/-- Translating the central-cell integral is an exact change of variables. -/
theorem referenceSamplingCell_integral_translate (z : ℤ × ℤ)
    (g : (Fin 2 → ℝ) → ℂ) :
    (∫ x in referenceSamplingCell (0,0), g (x + ![(z.1 : ℝ), (z.2 : ℝ)])) =
      ∫ x in referenceSamplingCell z, g x := by
  rw [← integral_indicator (referenceSamplingCell_measurable (0,0)),
    ← integral_indicator (referenceSamplingCell_measurable z)]
  have heq : (referenceSamplingCell (0,0)).indicator
      (fun x => g (x + ![(z.1 : ℝ), (z.2 : ℝ)])) =
      fun x => (referenceSamplingCell z).indicator g (x + ![(z.1 : ℝ), (z.2 : ℝ)]) := by
    funext x
    by_cases hx : x ∈ referenceSamplingCell (0,0)
    · rw [indicator_of_mem hx, indicator_of_mem ((referenceSamplingCell_shift z x).mpr hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt (referenceSamplingCell_shift z x).mp hx)]
  rw [heq]
  exact integral_add_right_eq_self _ _

/-- Integrating the nine translates of a supported symbol gives its full-space integral. -/
theorem referencePeriodize_integral {g : (Fin 2 → ℝ) → ℂ}
    (hg : Integrable g) (hz : ∀ x, (∃ i, 1 ≤ |x i|) → g x = 0) :
    (∫ x in referenceSamplingCell (0,0), referencePeriodize g x) = ∫ x, g x := by
  classical
  let S := ({-1,0,1} : Finset ℤ) ×ˢ ({-1,0,1} : Finset ℤ)
  have heq (x : Fin 2 → ℝ) : referencePeriodize g x =
      ∑ z ∈ S, g (x + ![(z.1 : ℝ), (z.2 : ℝ)]) := by
    simp only [referencePeriodize, S, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    congr 1
    ext i; fin_cases i <;> rfl
  simp_rw [heq]
  rw [integral_finset_sum]
  · simp_rw [referenceSamplingCell_integral_translate]
    rw [← integral_biUnion_finset S (fun z _ => referenceSamplingCell_measurable z)
      (fun z _ w _ hzw => referenceSamplingCell_disjoint hzw)
      (fun z _ => hg.integrableOn)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    apply hz
    by_contra h
    push Not at h
    have hsmall : ∀ i, |x i| < 1 := by simpa using h
    obtain ⟨z,hz,hx'⟩ := referenceSamplingCell_cover x hsmall
    exact hx (Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hz, hx'⟩⟩)
  · intro z hz
    exact (hg.comp_add_right _).integrableOn

private theorem referenceInteger_coe_zero (a : ℤ) : ((a : ℝ) : UnitAddCircle) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨a, by simp⟩

/-- The Fourier coefficients are the full-space Fourier integrals, also for support radii
between half a reciprocal spacing and one reciprocal spacing. -/
theorem referencePeriodizedTorus_fourierCoeff {f : (Fin 2 → ℝ) → ℂ}
    (hf : Continuous f) (hz : ∀ x, (∃ i, 1 ≤ |x i|) → f x = 0)
    (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (referencePeriodizedTorus f) n =
      ∫ x : Fin 2 → ℝ,
        UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) • f x := by
  let g : (Fin 2 → ℝ) → ℂ := fun x =>
    UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) • f x
  have hgc : Continuous g := by unfold g; fun_prop
  have hgz : ∀ x, (∃ i, 1 ≤ |x i|) → g x = 0 := by
    intro x hx
    simp [g, hz x hx]
  have hcompact : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact
      (Icc (fun _ : Fin 2 => (-1 : ℝ)) (fun _ => (1 : ℝ))))
    intro x hx
    by_contra hn
    have he : ∃ i, 1 ≤ |x i| := by
      by_contra h
      push Not at h
      apply hn
      constructor <;> intro i
      · exact (abs_lt.mp (h i)).1.le
      · exact (abs_lt.mp (h i)).2.le
    exact hx (hgz x he)
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ (fun _ => -(1/2 : ℝ))]
  have hcell : {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ)+1)} =
      referenceSamplingCell (0,0) := by
    ext x
    simp [referenceSamplingCell, Fin.forall_fin_two]
    constructor <;> grind
  rw [hcell]
  change (∫ x in referenceSamplingCell (0,0),
    UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) •
      referencePeriodizedTorus f (fun i => (x i : UnitAddCircle))) = ∫ x, g x
  rw [← referencePeriodize_integral (hgc.integrable_of_hasCompactSupport hcompact) hgz]
  apply setIntegral_congr_fun (referenceSamplingCell_measurable (0,0))
  intro x hx
  have hx' : ∀ i : Fin 2, x i ∈ Icc (-(1/2 : ℝ)) (1/2) := by
    intro i
    fin_cases i
    · exact ⟨by simpa [referenceSamplingCell] using hx.1.1.le,
        by simpa [referenceSamplingCell] using hx.1.2⟩
    · exact ⟨by simpa [referenceSamplingCell] using hx.2.1.le,
        by simpa [referenceSamplingCell] using hx.2.2⟩
  dsimp only
  rw [referencePeriodizedTorus_coe f hz x hx']
  simp only [referencePeriodize, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  unfold g
  congr 1
  congr 1
  funext i
  fin_cases i <;> simp [AddCircle.coe_add, referenceInteger_coe_zero]

end TiltedIsing.Impl.RG
