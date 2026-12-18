-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVPositionWick
import Mathlib.Tactic

/-! # The position insertion on the common Fourier carrier

This compares the complete spatial insertion used by the anchored readout
with the finite Fourier density of the reference torus. The two endpoint
phases combine to a periodic transfer and the generator weights multiply
to the density normalization.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The normalized black and white position probes reconstruct exactly
the same density as the finite Fourier series. -/
theorem referenceDensityTorusDensity_eq_referenceUVPositionDensity
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    referenceDensityTorusDensity L hL N ω x =
      referenceUV_positionDensity L hL N ω x := by
  let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
  let a := referenceDensityTorusDecode L hL N
  unfold referenceDensityTorusDensity referenceDensityTorusDensityFourier bilinearForm
    referenceUV_positionDensity referenceUV_colourLinear
  simp only [Module.Basis.constr_apply_fintype, Pi.basisFun_repr, map_sum, map_smul]
  simp_rw [Finset.smul_sum, smul_smul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_smul_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let δ : ℤ × ℤ := (a i).2.val - (a j).2.val
  have hmem : δ ∈ referenceDensityTorusDifferenceSet L hL N :=
    Finset.mem_image.mpr ⟨((a i).2, (a j).2), Finset.mem_univ _, rfl⟩
  change (∑ p ∈ referenceDensityTorusDifferenceSet L hL N,
    (referenceDensityTorusDifferencePhase L x p *
      referenceDensityTorusDensityMatrix L hL N ω p i j) • pair i j) =
    (referenceUV_positionProbe L hL N ω x i *
      referenceUV_positionProbe L hL N ω (-x) j) • pair i j
  rw [Finset.sum_eq_single_of_mem δ hmem]
  · by_cases hc : (a i).1 = ω ∧ (a j).1 = ω
    · have hphase : referenceDensityTorusRawFourierPhase L (a i).2.val x +
          referenceDensityTorusRawFourierPhase L (a j).2.val (-x) =
          -Complex.I * (((2 * Real.pi / L * (δ.1 : ℝ) * x.1 : ℝ) : ℂ) +
            ((2 * Real.pi / L * (δ.2 : ℝ) * x.2 : ℝ) : ℂ)) := by
        simp only [referenceDensityTorusRawFourierPhase, referenceDensityShellMomentum_eq_physicalModeMomentum,
          referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate, δ, Prod.fst_sub,
          Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Int.cast_sub, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul]
        push_cast
        ring
      simp only [referenceDensityTorusDensityMatrix, referenceUV_positionProbe,
        show referenceDensityTorusDecode L hL N = a from rfl, hc.1, hc.2, δ, true_and,
        ite_true]
      congr 1
      rw [show δ = (a i).2.val - (a j).2.val from rfl] at hphase
      have hδ : ((a i).2.val.1 - (a j).2.val.1, (a i).2.val.2 - (a j).2.val.2) = δ := rfl
      simp only [hδ, ite_true, referenceDensityTorusDifferencePhase, ← hphase, Complex.exp_add]
      have hδ' : δ = (a i).2.val - (a j).2.val := rfl
      rw [ite_eq_left hδ']
      have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      field_simp [hL']
      <;> ring
    · have hz : referenceDensityTorusDensityMatrix L hL N ω δ i j = 0 := by
        simp only [referenceDensityTorusDensityMatrix]
        exact ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩)
      rw [hz, mul_zero, zero_smul]
      have hc' : (a i).1 ≠ ω ∨ (a j).1 ≠ ω := by tauto
      rcases hc' with hi | hj
      · simp [referenceUV_positionProbe, a, hi]
      · simp [referenceUV_positionProbe, a, hj]
  · intro p _ hp
    have hz : referenceDensityTorusDensityMatrix L hL N ω p i j = 0 := by
      simp only [referenceDensityTorusDensityMatrix]
      exact ite_eq_right (fun h => hp h.2.2.symm)
    simp [hz]

end TiltedIsing.Impl.RG
