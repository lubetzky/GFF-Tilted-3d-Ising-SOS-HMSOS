-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.FreeLiquidLawExistence

public import TiltedIsing.External.Defs.IsDimerGibbsMeasure

public import TiltedIsing.External.Defs.PlaneMatchingLocalWeight

public import TiltedIsing.External.Defs.IsTranslationInvariant

public import TiltedIsing.External.Defs.TranslatePlaneMatching

public import TiltedIsing.External.Defs.IsFreeTorusLocalLimit
public import TiltedIsing.External.Defs.PlaneHoneycombMatching
public import TiltedIsing.External.Defs.SquareTorusOrientationMatching
public import TiltedIsing.External.Defs.SquareTorusOrientationMatchingToTorus
public import TiltedIsing.External.WeightedBulkLocalStatistics
public import TiltedIsing.External.Defs.FreeSquareTorusMeasure
public import TiltedIsing.External.Defs.FreeSquareTorusPMF
public import TiltedIsing.External.Defs.PeriodicMatchingToPlane
public import TiltedIsing.External.Defs.PlaneEdgeWeight
public import TiltedIsing.External.Defs.PlaneInverseKernel
public import TiltedIsing.External.Defs.PlaneOrientationWeight
public import TiltedIsing.External.Defs.SquareHoneycombPeriod
public import TiltedIsing.External.Defs.SquareHoneycombTorusFintype
public import TiltedIsing.External.Defs.SquareTorusConstantMatching
public import TiltedIsing.External.Defs.SquareTorusMatchingWeight
public import TiltedIsing.External.Defs.SquareTorusOrientationMatchingFintype
public import TiltedIsing.External.Defs.SquareTorusResidue

public import TiltedIsing.Impl.Lozenge.TorusHeight
public import TiltedIsing.Impl.RG.DefsCore
public import TiltedIsing.Impl.Dimers.ExternalAdaptersParity

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.RingTheory.ZMod
import Mathlib.Tactic
import Mathlib.Topology.Basic

/-!
# Adapters for the three dimer inputs

The coordinate conventions in this file translate the honeycomb and free Green kernel to
the conventions in KOS06, §2 and §3.1.2, Theorem 4.3 and equation (8), and Theorem 2.1. The torus
sign input is cited to KOS06, §3.1.2, Proposition 3.1, with the orientation convention of KSW16,
§2.3, Proposition 2.2.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory
open Filter
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG

/-- Compatibility lemma. -/
theorem squareTorusMatchingWeight_pos {n : ℕ} (w : LiquidHoneycombWeights)
    (M : SquareTorusOrientationMatching n) : 0 < squareTorusMatchingWeight w M := by
  unfold squareTorusMatchingWeight
  apply Finset.prod_pos
  · intro q hq
    have hpos : ∀ i : Fin 3, 0 < planeOrientationWeight w i := by
      intro i
      fin_cases i <;> simp [planeOrientationWeight, w.a_pos, w.b_pos, w.c_pos]
    exact hpos (M.val (q, true))

/-- Compatibility lemma. -/
theorem squareHoneycombNeighbor_injective (n : ℕ)
    (v : QuotientHexVertex (squareHoneycombPeriod n)) :
    Function.Injective (quotientNeighbor (squareHoneycombPeriod n) v) := by
  intro i j hij
  rcases v with ⟨q, color⟩
  cases color
  · have hq : q - QuotientAddGroup.mk (honeycombOffset i) =
        q - QuotientAddGroup.mk (honeycombOffset j) := by
      simpa [quotientNeighbor] using congrArg Prod.fst hij
    have hm : (QuotientAddGroup.mk (honeycombOffset i) :
        HexCoord ⧸ squareHoneycombPeriod n) =
        QuotientAddGroup.mk (honeycombOffset j) := by
      exact neg_injective (add_left_cancel (show q + -QuotientAddGroup.mk (honeycombOffset i) =
        q + -QuotientAddGroup.mk (honeycombOffset j) by simpa using hq))
    exact offsetClass_injective n i j hm
  · have hq : q + QuotientAddGroup.mk (honeycombOffset i) =
        q + QuotientAddGroup.mk (honeycombOffset j) := by
      simpa [quotientNeighbor] using congrArg Prod.fst hij
    exact offsetClass_injective n i j (add_left_cancel hq)
where
  offsetClass_injective (n : ℕ) (i j : Fin 3)
      (hm : (QuotientAddGroup.mk (honeycombOffset i) :
        HexCoord ⧸ squareHoneycombPeriod n) =
        QuotientAddGroup.mk (honeycombOffset j)) : i = j := by
    have hmem : honeycombOffset i - honeycombOffset j ∈ squareHoneycombPeriod n :=
      QuotientAddGroup.eq_iff_sub_mem.mp hm
    change squareTorusResidue n (honeycombOffset i - honeycombOffset j) = 0 at hmem
    have hx : ((honeycombOffset i).1 : ZMod (n+3)) =
        ((honeycombOffset j).1 : ZMod (n+3)) := by
      have hh := congrArg Prod.fst hmem
      exact sub_eq_zero.mp (by simpa [squareTorusResidue, Int.cast_sub] using hh)
    have hy : ((honeycombOffset i).2 : ZMod (n+3)) =
        ((honeycombOffset j).2 : ZMod (n+3)) := by
      have hh := congrArg Prod.snd hmem
      exact sub_eq_zero.mp (by simpa [squareTorusResidue, Int.cast_sub] using hh)
    fin_cases i <;> fin_cases j
    all_goals try rfl
    all_goals
      have hxmod := (ZMod.intCast_eq_intCast_iff _ _ _).mp hx
      have hymod := (ZMod.intCast_eq_intCast_iff _ _ _).mp hy
      have hdiv : ((n + 3 : ℕ) : ℤ) ∣ 1 := by
        first
        | exact Int.modEq_iff_dvd.mp hxmod
        | exact dvd_neg.mp (Int.modEq_iff_dvd.mp hxmod)
        | exact Int.modEq_iff_dvd.mp hymod
        | exact dvd_neg.mp (Int.modEq_iff_dvd.mp hymod)
      have hle := Int.le_of_dvd (by norm_num : (0:ℤ) < 1) hdiv
      omega

/-- Edge weights on the three orientation offsets in the source convention. -/
theorem planeEdgeWeight_neighbor (w : LiquidHoneycombWeights) (p : HexCoord) (i : Fin 3) :
    planeEdgeWeight w p (honeycombNeighborCoord p i) =
      ![w.c, w.b, w.a] i := by
  rcases p with ⟨x, y⟩
  fin_cases i <;> simp [planeEdgeWeight, honeycombNeighborCoord] <;> omega

/-- The reflected Fourier displacement of each honeycomb edge. -/
def planeFourierDisplacement (p : HexCoord) (i : Fin 3) : HexCoord :=
  ((honeycombNeighborCoord p i).1 - p.1, p.2 - (honeycombNeighborCoord p i).2)

/-- Coordinate verification of the reflected offsets used in the symbol check. -/
theorem planeFourierDisplacement_neighbor (p : HexCoord) (i : Fin 3) :
    planeFourierDisplacement p i = ![(0, 1), (1, 0), (0, 0)] i := by
  rcases p with ⟨x, y⟩
  fin_cases i <;> simp [planeFourierDisplacement, honeycombNeighborCoord] <;> ring

/-- The explicit coordinate check for the three edge monomials gives exactly the source symbol
`a + b e^(ik₁) + c e^(ik₂)` (§5.1 [`sec:fat-determinant`]). -/
theorem planeFourierSymbol_coordinateCheck (w : LiquidHoneycombWeights) (k : ℝ × ℝ)
    (p : HexCoord) :
    ∑ i : Fin 3,
      (planeEdgeWeight w p (honeycombNeighborCoord p i) : ℂ) *
        Complex.exp (Complex.I *
          ((planeFourierDisplacement p i).1 * k.1 +
            (planeFourierDisplacement p i).2 * k.2 : ℝ)) =
      kasteleynSymbol w k := by
  simp [planeEdgeWeight_neighbor, planeFourierDisplacement_neighbor,
    planeOrientationWeight, kasteleynSymbol, Fin.sum_univ_succ] <;> ring

/-- The adapted inverse kernel is definitionally the free Green kernel at the reflected
displacement. -/
theorem planeInverseKernel_eq_freeGreenKernel (w : LiquidHoneycombWeights) (q p : HexCoord) :
    planeInverseKernel w q p = freeGreenKernel w (q.1 - p.1, p.2 - q.2) := rfl

noncomputable def intervalFrequencyIntegrand (m : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((m : ℝ) * t : ℝ) : ℂ))

private theorem intervalIntegral_exp_int_frequency (m : ℤ) :
    ∫ t in -Real.pi..Real.pi, intervalFrequencyIntegrand m t =
        if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [intervalFrequencyIntegrand, intervalIntegral.integral_const]
    ring
  · let c : ℂ := (m : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
    have hexp (t : ℝ) :
        intervalFrequencyIntegrand m t = Complex.exp (c * t) := by
      change Complex.exp (Complex.I * (((m : ℝ) * t : ℝ) : ℂ)) =
        Complex.exp (c * (t : ℂ))
      apply congrArg Complex.exp
      dsimp [c]
      push_cast
      ring
    have hplus : Complex.exp (c * (Real.pi : ℂ)) = (-1 : ℂ) ^ m := by
      rw [show c * (Real.pi : ℂ) = (m : ℂ) * (Real.pi * Complex.I) by
        dsimp [c]; ring, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hminus : Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) = (-1 : ℂ) ^ m := by
      rw [show c * ((-Real.pi : ℝ) : ℂ) = (m : ℂ) * (-(Real.pi * Complex.I)) by
        dsimp [c]; push_cast; ring, Complex.exp_int_mul, Complex.exp_neg_pi_mul_I]
    calc
      ∫ t in -Real.pi..Real.pi, intervalFrequencyIntegrand m t =
          ∫ t in -Real.pi..Real.pi, Complex.exp (c * t) := by
            apply intervalIntegral.integral_congr
            intro t ht
            exact hexp t
      _ = (Complex.exp (c * (Real.pi : ℂ)) -
          Complex.exp (c * ((-Real.pi : ℝ) : ℂ))) / c := by
            exact integral_exp_mul_complex hc
      _ = 0 := by rw [hplus, hminus]; simp
      _ = (if m = 0 then (2 * Real.pi : ℂ) else 0) := by simp [hm]

private theorem integral_exp_int_frequency_Icc (m : ℤ) :
    ∫ t in Set.Icc (-Real.pi) Real.pi, intervalFrequencyIntegrand m t ∂volume =
        if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (μ := volume) (by linarith [Real.pi_pos])]
  exact intervalIntegral_exp_int_frequency m

noncomputable def normalizedFourierMonomialIntegrand (x : ℤ × ℤ) (k : ℝ × ℝ) : ℂ := by
  classical
  exact if k ∈ momentumSquare then
    Complex.exp (Complex.I *
      ((k.1 * (x.1 : ℝ) + k.2 * (x.2 : ℝ) : ℝ) : ℂ))
  else 0

private theorem normalizedFourierMonomial_integral (x : ℤ × ℤ) :
    (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      ∫ k : ℝ × ℝ, normalizedFourierMonomialIntegrand x k ∂(volume.prod volume) =
      if x = (0, 0) then 1 else 0 := by
  classical
  have hsquare : MeasurableSet momentumSquare := measurableSet_Icc.prod measurableSet_Icc
  have hindicator : normalizedFourierMonomialIntegrand x = momentumSquare.indicator (fun k : ℝ × ℝ =>
      Complex.exp (Complex.I *
        ((k.1 * (x.1 : ℝ) + k.2 * (x.2 : ℝ) : ℝ) : ℂ))) := by
    funext k
    simp [normalizedFourierMonomialIntegrand, Set.indicator]
  rw [hindicator, MeasureTheory.integral_indicator hsquare]
  have hfactor :
      ∫ k : ℝ × ℝ in momentumSquare,
        Complex.exp (Complex.I *
          ((k.1 * (x.1 : ℝ) + k.2 * (x.2 : ℝ) : ℝ) : ℂ))
          ∂(volume.prod volume) =
        (∫ t in Set.Icc (-Real.pi) Real.pi, intervalFrequencyIntegrand x.1 t ∂volume) *
        (∫ t in Set.Icc (-Real.pi) Real.pi, intervalFrequencyIntegrand x.2 t ∂volume) := by
    have hexp (k : ℝ × ℝ) :
        Complex.exp (Complex.I *
            ((k.1 * (x.1 : ℝ) + k.2 * (x.2 : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((x.1 : ℝ) * k.1 : ℂ)) *
            Complex.exp (Complex.I * ((x.2 : ℝ) * k.2 : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [show momentumSquare = Set.Icc (-Real.pi) Real.pi ×ˢ
        Set.Icc (-Real.pi) Real.pi by rfl]
    rw [show (fun k : ℝ × ℝ => Complex.exp (Complex.I *
        ((k.1 * (x.1 : ℝ) + k.2 * (x.2 : ℝ) : ℝ) : ℂ))) =
        (fun k => Complex.exp (Complex.I * ((x.1 : ℝ) * k.1 : ℂ)) *
          Complex.exp (Complex.I * ((x.2 : ℝ) * k.2 : ℂ))) by
            funext k; exact hexp k]
    simpa [intervalFrequencyIntegrand] using
      (setIntegral_prod_mul
        (fun t : ℝ => Complex.exp (Complex.I * ((x.1 : ℝ) * t : ℂ)))
        (fun t : ℝ => Complex.exp (Complex.I * ((x.2 : ℝ) * t : ℂ)))
        (Set.Icc (-Real.pi) Real.pi) (Set.Icc (-Real.pi) Real.pi))
  rw [hfactor]
  by_cases h₁ : x.1 = 0
  · by_cases h₂ : x.2 = 0
    · rw [integral_exp_int_frequency_Icc, integral_exp_int_frequency_Icc]
      have hx : x = (0, 0) := Prod.ext h₁ h₂
      simp only [if_pos h₁, if_pos h₂, hx]
      rw [Complex.real_smul]
      push_cast
      field_simp [Real.pi_ne_zero]
    · rw [integral_exp_int_frequency_Icc, integral_exp_int_frequency_Icc]
      have hx : x ≠ (0, 0) := by
        intro hx
        exact h₂ (congrArg Prod.snd hx)
      simp [h₁, h₂, hx]
  · by_cases h₂ : x.2 = 0
    · rw [integral_exp_int_frequency_Icc, integral_exp_int_frequency_Icc]
      have hx : x ≠ (0, 0) := by
        intro hx
        exact h₁ (congrArg Prod.fst hx)
      simp [h₁, h₂, hx]
    · rw [integral_exp_int_frequency_Icc, integral_exp_int_frequency_Icc]
      have hx : x ≠ (0, 0) := by
        intro hx
        exact h₁ (congrArg Prod.fst hx)
      simp [h₁, h₂, hx]

private theorem momentumSquare_symbol_ne_zero_ae (w : LiquidHoneycombWeights) :
    ∀ᵐ k ∂(volume.prod volume), k ∈ momentumSquare →
      kasteleynSymbol w k ≠ 0 := by
  apply ae_iff.mpr
  have hsubset :
      {k : ℝ × ℝ | k ∈ momentumSquare ∧ kasteleynSymbol w k = 0} ⊆
        {liquidRootPlus w} ∪ {liquidRootMinus w} := by
    intro k hk
    have hr := (kasteleynSymbol_zero_iff_liquidRoots w k hk.1).mp hk.2
    simpa [Set.mem_union, or_comm] using hr
  have hnull : (volume.prod volume) ({liquidRootPlus w} ∪ {liquidRootMinus w}) = 0 := by
    have hfinite : ({liquidRootPlus w} ∪ {liquidRootMinus w} : Set (ℝ × ℝ)).Finite := by
      simp
    exact hfinite.measure_zero (volume.prod volume)
  have hzero : (volume.prod volume)
      {k : ℝ × ℝ | k ∈ momentumSquare ∧ kasteleynSymbol w k = 0} = 0 :=
    measure_mono_null hsubset hnull
  simpa [not_imp] using hzero

private theorem planeFourierPhase_factorization (p p' : HexCoord)
    (k : ℝ × ℝ) (i : Fin 3) :
    Complex.exp (Complex.I *
      (k.1 * (((honeycombNeighborCoord p i).1 - p'.1 : ℤ) : ℝ) +
        k.2 * ((p'.2 - (honeycombNeighborCoord p i).2 : ℤ) : ℝ) : ℝ)) =
      Complex.exp (Complex.I *
        (k.1 * ((p.1 - p'.1 : ℤ) : ℝ) +
          k.2 * ((p'.2 - p.2 : ℤ) : ℝ) : ℝ)) *
      Complex.exp (Complex.I *
        (k.1 * (planeFourierDisplacement p i).1 +
          k.2 * (planeFourierDisplacement p i).2 : ℝ)) := by
  rw [← Complex.exp_add]
  congr 1
  dsimp [planeFourierDisplacement]
  push_cast
  ring

private theorem planeKernelConvolution_integrand_ae
    (w : LiquidHoneycombWeights) (p p' : HexCoord) :
    (fun k : ℝ × ℝ =>
      ∑ i : Fin 3,
        (planeEdgeWeight w p (honeycombNeighborCoord p i) : ℂ) *
          freeGreenKernelIntegrand w
            ((honeycombNeighborCoord p i).1 - p'.1,
              p'.2 - (honeycombNeighborCoord p i).2) k) =ᵐ[volume.prod volume]
      normalizedFourierMonomialIntegrand
        (p.1 - p'.1, p'.2 - p.2) := by
  classical
  filter_upwards [momentumSquare_symbol_ne_zero_ae w] with k hk
  by_cases hsq : k ∈ momentumSquare
  · have hμ : kasteleynSymbol w k ≠ 0 := hk hsq
    let coeff (i : Fin 3) : ℂ :=
      (planeEdgeWeight w p (honeycombNeighborCoord p i) : ℂ)
    let phase (i : Fin 3) : ℂ := Complex.exp (Complex.I *
      (k.1 * (planeFourierDisplacement p i).1 +
        k.2 * (planeFourierDisplacement p i).2 : ℝ))
    let basePhase : ℂ := Complex.exp (Complex.I *
      (k.1 * ((p.1 - p'.1 : ℤ) : ℝ) +
        k.2 * ((p'.2 - p.2 : ℤ) : ℝ) : ℝ))
    have hphase (i : Fin 3) :
        Complex.exp (Complex.I *
          (k.1 * (((honeycombNeighborCoord p i).1 - p'.1 : ℤ) : ℝ) +
            k.2 * ((p'.2 - (honeycombNeighborCoord p i).2 : ℤ) : ℝ) : ℝ)) =
          basePhase * phase i := by
      simpa [basePhase, phase] using planeFourierPhase_factorization p p' k i
    have hphase' (i : Fin 3) :
        Complex.exp (Complex.I *
          (k.1 * (((honeycombNeighborCoord p i).1 - p'.1 : ℤ) : ℝ) +
            k.2 * ((p'.2 - (honeycombNeighborCoord p i).2 : ℤ) : ℝ) : ℝ)) =
          basePhase * phase i := by
      convert hphase i using 1 <;> push_cast
    have hphase'' (i : Fin 3) :
        Complex.exp (Complex.I *
          (k.1 * (((honeycombNeighborCoord p i).1 - p'.1 : ℤ) : ℝ) +
            k.2 * ((p'.2 - (honeycombNeighborCoord p i).2 : ℤ) : ℝ) : ℝ)) =
          basePhase * phase i := by
      simpa only [Complex.ofReal_add, Complex.ofReal_mul] using hphase' i
    have hterms (i : Fin 3) :
        coeff i * freeGreenKernelIntegrand w
            ((honeycombNeighborCoord p i).1 - p'.1,
              p'.2 - (honeycombNeighborCoord p i).2) k =
          (coeff i * phase i) *
            ((kasteleynSymbol w k)⁻¹ * basePhase) := by
      simp only [freeGreenKernelIntegrand]
      rw [dif_pos hsq, dif_pos hμ, kasteleynReciprocal]
      rw [hphase'' i]
      ring
    have hsymbol : ∑ i : Fin 3, coeff i * phase i = kasteleynSymbol w k := by
      simpa [coeff, phase, mul_comm, mul_left_comm, mul_assoc] using
        planeFourierSymbol_coordinateCheck w k p
    calc
      _ = ∑ i : Fin 3,
            (coeff i * phase i) * ((kasteleynSymbol w k)⁻¹ * basePhase) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hterms i
      _ = (∑ i : Fin 3, coeff i * phase i) *
            ((kasteleynSymbol w k)⁻¹ * basePhase) := by rw [Finset.sum_mul]
      _ = basePhase := by
        rw [hsymbol]
        calc
          kasteleynSymbol w k * ((kasteleynSymbol w k)⁻¹ * basePhase) =
              (kasteleynSymbol w k * (kasteleynSymbol w k)⁻¹) * basePhase := by ring
          _ = basePhase := by rw [mul_inv_cancel₀ hμ]; simp
      _ = normalizedFourierMonomialIntegrand
            (p.1 - p'.1, p'.2 - p.2) k := by
              simp [normalizedFourierMonomialIntegrand, hsq, basePhase]
  · simp [freeGreenKernelIntegrand, normalizedFourierMonomialIntegrand, hsq]

private theorem sum_freeGreenKernel_integral
    (w : LiquidHoneycombWeights) (x : Fin 3 → ℤ × ℤ) (c : Fin 3 → ℂ) :
    ∑ i : Fin 3, c i * freeGreenKernel w (x i) =
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
        ∫ k : ℝ × ℝ,
          ∑ i : Fin 3, c i * freeGreenKernelIntegrand w (x i) k
          ∂(volume.prod volume) := by
  classical
  let r : ℝ := ((2 * Real.pi) ^ 2 : ℝ)⁻¹
  have hInt (i : Fin 3) : Integrable
      (fun k : ℝ × ℝ => c i * freeGreenKernelIntegrand w (x i) k)
      (volume.prod volume) := by
    simpa [mul_comm] using
      (freeGreenKernel_integrand_integrable w (x i)).const_mul (c i)
  calc
    ∑ i : Fin 3, c i * freeGreenKernel w (x i) =
        (r : ℂ) *
          ∑ i : Fin 3, c i *
            ∫ k : ℝ × ℝ, freeGreenKernelIntegrand w (x i) k
              ∂(volume.prod volume) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i hi
                change c i * (r •
                  ∫ k : ℝ × ℝ, freeGreenKernelIntegrand w (x i) k
                    ∂(volume.prod volume)) = _
                rw [Complex.real_smul]
                dsimp [r]
                field_simp [Real.pi_ne_zero]
    _ = (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
          ∫ k : ℝ × ℝ,
            ∑ i : Fin 3, c i * freeGreenKernelIntegrand w (x i) k
            ∂(volume.prod volume) := by
              change (r : ℂ) * _ = (r : ℂ) * _
              apply congrArg (fun z : ℂ => (r : ℂ) * z)
              calc
                ∑ i : Fin 3, c i *
                    ∫ k : ℝ × ℝ, freeGreenKernelIntegrand w (x i) k
                      ∂(volume.prod volume) =
                  ∑ i : Fin 3, ∫ k : ℝ × ℝ,
                    c i * freeGreenKernelIntegrand w (x i) k
                    ∂(volume.prod volume) := by
                      apply Finset.sum_congr rfl
                      intro i hi
                      rw [integral_const_mul]
                _ = ∫ k : ℝ × ℝ,
                    ∑ i : Fin 3, c i * freeGreenKernelIntegrand w (x i) k
                    ∂(volume.prod volume) := by
                      exact (integral_finsetSum Finset.univ
                        (fun i hi => hInt i)).symm

theorem planeKernelConvolution (w : LiquidHoneycombWeights) (p p' : HexCoord) :
    ∑ i : Fin 3,
      (planeEdgeWeight w p (honeycombNeighborCoord p i) : ℂ) *
        planeInverseKernel w (honeycombNeighborCoord p i) p' =
      if p = p' then 1 else 0 := by
  classical
  let x (i : Fin 3) : ℤ × ℤ :=
    ((honeycombNeighborCoord p i).1 - p'.1,
      p'.2 - (honeycombNeighborCoord p i).2)
  let c (i : Fin 3) : ℂ :=
    (planeEdgeWeight w p (honeycombNeighborCoord p i) : ℂ)
  let d : ℤ × ℤ := (p.1 - p'.1, p'.2 - p.2)
  calc
    ∑ i : Fin 3,
        (planeEdgeWeight w p (honeycombNeighborCoord p i) : ℂ) *
          planeInverseKernel w (honeycombNeighborCoord p i) p' =
      ∑ i : Fin 3, c i * freeGreenKernel w (x i) := by
        simp [c, x, planeInverseKernel]
    _ = (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
        ∫ k : ℝ × ℝ,
          ∑ i : Fin 3, c i * freeGreenKernelIntegrand w (x i) k
          ∂(volume.prod volume) := by
        exact sum_freeGreenKernel_integral w x c
    _ = (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
        ∫ k : ℝ × ℝ, normalizedFourierMonomialIntegrand d k
          ∂(volume.prod volume) := by
        congr 1
        apply integral_congr_ae
        simpa [c, x, d] using planeKernelConvolution_integrand_ae w p p'
    _ = (if d = (0, 0) then 1 else 0) := by
        simpa [d] using normalizedFourierMonomial_integral d
    _ = if p = p' then 1 else 0 := by
        by_cases h : p = p'
        · simp [d, h]
        · have hd : d ≠ (0, 0) := by
            intro hd
            have hd' : (p.1 - p'.1, p'.2 - p.2) = (0, 0) := by
              simpa [d] using hd
            have h₁ := sub_eq_zero.mp (congrArg Prod.fst hd')
            have h₂ := (sub_eq_zero.mp (congrArg Prod.snd hd')).symm
            exact h (Prod.ext h₁ h₂)
          simp [hd, h]

/-- The weighted Kasteleyn row summed against its planar inverse is the identity operator.
The proof factors the Fourier multiplier using the explicit coordinates checked above and uses
the integrability of `1/μ` at the two simple liquid zeros (§5.1 [`sec:fat-determinant`]). -/
theorem planeKernel_rowSum (w : LiquidHoneycombWeights) (p : HexCoord) :
    ∑ i : Fin 3,
      (planeEdgeWeight w p (honeycombNeighborCoord p i) : ℂ) *
        planeInverseKernel w (honeycombNeighborCoord p i) p = 1 := by
  simpa using planeKernelConvolution w p p

/-- Off the diagonal, the weighted Kasteleyn row annihilates the planar inverse kernel (§5.1 [`sec:fat-determinant`]). -/
theorem planeKernel_offDiagonal (w : LiquidHoneycombWeights) (p p' : HexCoord)
    (h : p' ≠ p) :
    ∑ i : Fin 3,
      (planeEdgeWeight w p (honeycombNeighborCoord p i) : ℂ) *
        planeInverseKernel w (honeycombNeighborCoord p i) p' = 0 := by
  have hp : p ≠ p' := Ne.symm h
  simpa [hp] using planeKernelConvolution w p p'

/-- The orientation weight of a honeycomb edge, extended by zero off the graph. -/
def planeEdgeWeightVertices (w : LiquidHoneycombWeights) (b v : HexVertex) : ℝ :=
  if hb : b.2 = true then
    if hv : v.2 = false then planeEdgeWeight w b.1 v.1 else 0
  else 0

/-- The one-edge consequence of the weighted bulk input: its kernel expression is the
probability of that edge, hence is real and lies in `[0,1]`. This uses the input itself and
probability positivity, not only the Fourier row-sum identity (KOS06, Theorem 4.3, p. 1039). -/
theorem weightedBulk_edgeFormula_mem_Icc_of_input
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (μ : Measure PlaneHoneycombMatching)
    (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
    (b u : HexCoord) (hadj : honeycomb.Adj (blackVertex b) (whiteVertex u)) :
    ∃ r : ℝ, r ∈ Set.Icc 0 1 ∧
      (planeEdgeWeight w b u : ℂ) * planeInverseKernel w u b = (r : ℂ) := by
  classical
  let E : Set PlaneHoneycombMatching :=
    {M | M.mate (blackVertex b) = whiteVertex u}
  have h₁ : Function.Injective (fun _ : Fin 1 => b) := by
    intro i j _
    exact Subsingleton.elim _ _
  have h₂ : Function.Injective (fun _ : Fin 1 => u) := by
    intro i j _
    exact Subsingleton.elim _ _
  have hstat := hbulk w μ hμ hlim 1 (fun _ => b) (fun _ => u) h₁ h₂
    (fun _ => hadj)
  let A : Matrix (Fin 1) (Fin 1) ℂ := fun i j =>
    planeInverseKernel w ((fun _ => u) j) ((fun _ => b) i)
  have hdet : Matrix.det A = planeInverseKernel w u b := by
    rw [Matrix.det_fin_one A]
  have hprob : 0 ≤ (μ E).toReal := measureReal_nonneg
  have hprob_le : (μ E).toReal ≤ 1 := by
    calc
      (μ E).toReal ≤ (μ Set.univ).toReal :=
        measureReal_mono (Set.subset_univ E)
      _ = 1 := by rw [hμ.measure_univ]; simp
  refine ⟨(μ E).toReal, ⟨hprob, hprob_le⟩, ?_⟩
  have hstat' : ((μ E).toReal : ℂ) =
      (planeEdgeWeight w b u : ℂ) * planeInverseKernel w u b := by
    have hstatA : ((μ E).toReal : ℂ) =
        (planeEdgeWeight w b u : ℂ) * Matrix.det A := by
      simpa [E, A] using hstat
    rw [hdet] at hstatA
    exact hstatA
  exact hstat'.symm

end TiltedIsing.Impl.Dimers

end
