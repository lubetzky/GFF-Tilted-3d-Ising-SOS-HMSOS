-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferUnit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
public import TiltedIsing.Impl.Reference.NativeRemainderRepresentation
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedAtom
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTransferReanchor
import all TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import Mathlib.Tactic

/-! # The moving local unit as a signed receiving word -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The coincidence atom of the native local source restores the unit at
its sampled transfer. The common Haar translation keeps the black and
white mode difference equal to the source index. -/
theorem finiteWindowTransferWord_nativeSourceUnitAtom
    (window : Window) (g : ℂ) (w : ℤˣ) (j : ℕ) (q : ℤ × ℤ) (α : ℂ) :
    finiteWindowTransferWord window (nativePositionLocalPairColors (decide (w = 1)))
      (fun _ => []) (fun _ : Fin 1 => q)
      (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
        (α * nativeSourceUnitAtomAmplitude window.D g j)) =
      α • nativeSourceUnitAtTransfer window.D g w window.L j q := by
  classical
  let D := window.D
  let L := window.L
  let c := packet7InitialRadius D
  let s := c/2
  let T := s*L
  have hs : 0 < s := packet7InitialRadius_half_pos D
  have hL : 0 < L := window.pos
  have hT : 0 < T := mul_pos hs hL
  let : Fact (0 < T) := ⟨hT⟩
  let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let γ := α * nativeSourceUnitAtomAmplitude D g j
  let β := nativePositionLocalPairColors (decide (w = 1))
  let Q := ReferenceUVSquareTorus T
  let X := (Fin 2 ⊕ Fin 1) → ℝ × ℝ
  let K := ((T : ℂ)^2)⁻¹ ^ 2 * a⁻¹ ^ 2
  let S := irModes c L
  let word (n k : ℤ × ℤ) := phiMode c L true n w * phiMode c L false k w
  refine (basis _).ext_elem fun u => ?_
  let read := (basis _).coord u
  let F (y : X) := nativeOrdinaryLabelledRetainedRead c L T a read β (fun _ => [])
    (y ∘ Sum.inl) * (∏ l : Fin 1, (finiteWindowTransferCharacter T (y (.inr l)) q)⁻¹)
  let μ := VectorMeasure.dirac (0 : X) γ
  have : IsFiniteMeasure μ.variation := by dsimp [μ]; infer_instance
  obtain ⟨hF, B, hB⟩ := finiteWindowTransferTest_measurable_bounded c L T a u β (fun _ => [])
    (fun _ : Fin 1 => q)
  change read (finiteWindowTransferWord window β (fun _ => []) (fun _ => q) μ) = _
  rw [show read = (basis _).coord u from rfl, finiteWindowTransferWord_coord]
  change (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T μ]) = _
  rw [referenceUV_restoreCoefficient_complexPair T μ F hF B hB]
  change (∫ᵛ y, _ ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.dirac (0 : X) γ]) = _
  rw [VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply']
  have hPhase (z : ℝ × ℝ) :
      (finiteWindowTransferCharacter T z q)⁻¹ =
        referenceUV_densityPhase T (-q) (referenceUV_toSquareTorus T z) := by
    rw [referenceUV_densityPhase_toSquareTorus, finiteWindowTransferCharacter_inv_eq_fourier]
    simp only [referenceDensityTorusDifferencePhase, packet7C3WardPeriodicMode, dot,
      Prod.fst_neg, Prod.snd_neg, Int.cast_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    push_cast
    congr 1
    ring
  have hRead (z : ℝ × ℝ) :
      nativeOrdinaryLabelledRetainedRead c L T a read β (fun _ => []) (fun _ => z) =
        K * ∑ n ∈ S, ∑ k ∈ S, read (word n k) *
          referenceUV_densityPhase T (k-n) (referenceUV_toSquareTorus T z) := by
    have hPair := congrArg read (retainedSourcePair_eq_modeSum c L T a w (z,z))
    simp only [ite_self, map_smul, map_sum, smul_eq_mul, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one] at hPair
    have hBilin (n k : ℤ × ℤ) :
        sourceBilinearPhase (adaptedMode T n) (adaptedMode T k) (z,z) =
          referenceUV_densityPhase T (k-n) (referenceUV_toSquareTorus T z) := by
      simpa only [Prod.fst_zero, Prod.snd_zero, zero_add, sourceBilinearPhase, momentumPairing,
        mul_zero, add_zero, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
        using sourceBilinearPhase_translate T n k (0,0) z
    have hFlip :
        nativeOrdinaryLabelledRetainedRead c L T a read β (fun _ => []) (fun _ => z) =
          -read (ExteriorAlgebra.ι ℂ (packet7C3RetainedPositionProbe c L T a (decide (w = 1), false) z) *
            ExteriorAlgebra.ι ℂ (packet7C3RetainedPositionProbe c L T a (decide (w = 1), true) z)) := by
      unfold nativeOrdinaryLabelledRetainedRead
      rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
        ExteriorAlgebra.ιMulti_zero_apply, mul_one]
      change read (ExteriorAlgebra.ι ℂ (nativeOrdinaryOccurrenceJet c L T a (decide (w = 1), true) [] z) *
        ExteriorAlgebra.ι ℂ (nativeOrdinaryOccurrenceJet c L T a (decide (w = 1), false) [] z)) = _
      rw [nativeOrdinaryOccurrenceJet_nil, nativeOrdinaryOccurrenceJet_nil,
        ← map_neg]
      exact congrArg read (eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _))
    rw [hFlip]
    change _ = _
    rw [show read (ExteriorAlgebra.ι ℂ
        (packet7C3RetainedPositionProbe c L T a (decide (w = 1), false) z) *
          ExteriorAlgebra.ι ℂ (packet7C3RetainedPositionProbe c L T a (decide (w = 1), true) z)) =
          -K * ∑ n ∈ S, ∑ k ∈ S,
            sourceBilinearPhase (adaptedMode T n) (adaptedMode T k) (z,z) * read (word n k) from by
      have h₀ : decide ((0 : Fin 2) = 1) = false := rfl
      have h₁ : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl
      simpa only [Matrix.vecTail, Function.comp_apply, h₀, h₁, decide_true, K, word, S, neg_mul]
        using hPair]
    simp only [hBilin, neg_mul, neg_neg, mul_comm (referenceUV_densityPhase _ _ _)]
  let H (n k : ℤ × ℤ) (v : Q) := read (word n k) * referenceUV_densityPhase T (k-n-q) v
  have hLift (v : Q) :
      F (referenceUV_restoreLift T (v,(0 : X))) *
        referenceUV_liftSign (referenceUV_restoreLiftImages T (v,(0 : X))) =
        K * ∑ n ∈ S, ∑ k ∈ S, H n k v := by
    let z := referenceUV_squareCellLift T v
    let p := referenceUV_restoreLiftImages T (v,(0 : X))
    have he : referenceUV_restoreLift T (v,(0 : X)) = fun l => z + referenceUV_imageDisplacement T (p l) := by
      funext l
      have hl := referenceUV_restoreLift_apply_eq_add_image T (v,(0 : X)) l
      change _ = (0 : X) l + z + referenceUV_imageDisplacement T (p l) at hl
      simpa only [show (0 : X) l = 0 from rfl, zero_add] using hl
    have hm := FiniteWindow.transferTest_image c L T hT a u β (fun _ => [])
      (fun _ : Fin 1 => q) (fun _ => z) p
    have hsign : (referenceUV_liftSign p)^2 = 1 := by
      simp only [referenceUV_liftSign, ← Finset.prod_pow]
      exact Finset.prod_eq_one fun l _ => referenceUV_imageSign_sq _
    change F (fun l => z + referenceUV_imageDisplacement T (p l)) =
      referenceUV_liftSign p * F (fun _ => z) at hm
    rw [he, hm, mul_right_comm, ← pow_two, hsign, one_mul]
    change nativeOrdinaryLabelledRetainedRead c L T a read β (fun _ => []) (fun _ => z) *
      _ = _
    simp only [Fin.prod_univ_one, hRead, hPhase, z, referenceUV_squareCellLift_quotient,
      mul_assoc, Finset.sum_mul]
    refine congrArg (K * ·) (Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_)
    simp only [H, densityPhase_indexAdd, sub_eq_add_neg]
  have hI (n k : ℤ × ℤ) : Integrable (H n k) :=
    ((continuous_densityPhase T (k-n-q)).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hTerm (n k : ℤ × ℤ) :
      (∫ v, H n k v) = if k = n+q then read (word n k) * (T : ℂ)^2 else 0 := by
    dsimp only [H]
    rw [integral_const_mul, referenceUV_densityPhase_integral]
    by_cases he : k = n+q
    · subst k
      simp
    · have hn : k-n-q ≠ 0 := by
        rw [sub_sub]
        exact fun h => he (sub_eq_zero.mp h)
      simp [he, hn]
  simp_rw [hLift, integral_const_mul]
  rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun k _ => hI n k))]
  simp_rw [integral_finsetSum _ (fun k _ => hI _ k), hTerm]
  have hSum (n : ℤ × ℤ) : (∑ k ∈ S, if k = n+q then read (word n k) * (T : ℂ)^2 else 0) =
      read (word n (n+q)) * (T : ℂ)^2 := by
    by_cases hn : n+q ∈ S
    · simp [Finset.sum_ite_eq', hn]
    · have hZero : phiMode c L false (n+q) w = 0 := dite_eq_right hn
      simp [Finset.sum_ite_eq', hn, word, hZero]
  simp_rw [hSum, ← Finset.sum_mul]
  change K * ((∑ n ∈ S, read (word n (n+q))) * (T : ℂ)^2) * γ =
    read (α • nativeSourceUnitAtTransfer D g w L j q)
  simp only [nativeSourceUnitAtTransfer, map_smul, map_sum, smul_eq_mul, word]
  have ha : a⁻¹^2 = ((s^3 * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ) := by
    simp only [a, inv_inv, ← Complex.ofReal_pow]
    rw [Real.sq_sqrt (mul_nonneg (pow_nonneg hs.le _) (packet7C3Parameters D).sqrtDisc_pos.le)]
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hΔ : ((packet7C3Parameters D).sqrtDisc : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (packet7C3Parameters D).sqrtDisc_pos.ne'
  have hγ : γ = α * (nativeDivisor D g j *
      ((s^3 * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)⁻¹ * (s : ℂ)^2) := by
    simp only [γ, nativeSourceUnitAtomAmplitude, s, c, Complex.ofReal_inv,
      Complex.ofReal_div, Complex.ofReal_ofNat]
  dsimp only [K]
  rw [show (T : ℂ) = (s : ℂ) * (L : ℂ) from Complex.ofReal_mul ..]
  rw [ha, hγ]
  push_cast
  field_simp
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
