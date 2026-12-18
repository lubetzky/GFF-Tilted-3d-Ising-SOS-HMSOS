-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumNativeImages
public import TiltedIsing.Impl.RG.CorrectGramMomentum
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumNativeImages
import TiltedIsing.Impl.RG.FirstIntegrationSelectedContraction
import Mathlib.Tactic

/-! # The original infinite-lattice stencil at both absorbed cutoffs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory Lozenge Weak51
open scoped InnerProductSpace ComplexConjugate

private theorem inverseFourier_latticeSeries (f : HexCoord → ℂ)
    (hf : Summable (fun z => ‖f z‖)) (x : HexCoord) :
    normalizedFourierInverse (fun k => ∑' z, f z * conj (correctGramCharacter z k)) x = f x := by
  classical
  rw [normalizedFourierInverse_eq_momentumIntegral]
  let g (z : HexCoord) (k : ℝ × ℝ) := f z * correctGramCharacter (x-z) k
  have hsum (k : ℝ × ℝ) :
      (∑' z, f z * conj (correctGramCharacter z k)) * correctGramCharacter x k =
        ∑' z, g z k := by
    rw [← tsum_mul_right]
    apply tsum_congr
    intro z
    have hc : conj (correctGramCharacter z k) = correctGramCharacter (-z) k := by
      rw [correctGramCharacter, ← Complex.exp_conj, correctGramCharacter]
      congr 1
      simp [Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hc, mul_assoc, ← selectedPatchCharacter_add]
    simp [g, sub_eq_add_neg, add_comm]
  change (∫ k, (∑' z, f z * conj (correctGramCharacter z k)) *
    correctGramCharacter x k ∂fatPatternMomentumMeasure) = _
  simp_rw [hsum]
  have hi (z : HexCoord) : Integrable (g z) fatPatternMomentumMeasure := by
    apply Integrable.const_mul _ (f z)
    apply Integrable.of_bound (by fun_prop [correctGramCharacter]) 1
    exact Filter.Eventually.of_forall (fun k => (correctGramCharacter_norm _ k).le)
  have hnorm (z : HexCoord) : (∫ k, ‖g z k‖ ∂fatPatternMomentumMeasure) = ‖f z‖ := by
    simp [g, correctGramCharacter_norm]
  rw [← integral_tsum_of_summable_integral_norm hi (by simpa only [hnorm] using hf)]
  have he (z : HexCoord) : (∫ k, g z k ∂fatPatternMomentumMeasure) =
      if z = x then f x else 0 := by
    have hconst := normalizedFourierInverse_one (x-z)
    rw [normalizedFourierInverse_eq_momentumIntegral] at hconst
    change (∫ k, 1 * correctGramCharacter (x-z) k ∂fatPatternMomentumMeasure) = _ at hconst
    simp only [one_mul] at hconst
    rw [show (∫ k, g z k ∂fatPatternMomentumMeasure) =
      f z * ∫ k, correctGramCharacter (x-z) k ∂fatPatternMomentumMeasure by
        exact integral_const_mul _ _, hconst]
    by_cases h : z = x
    · subst z
      simp [show (0 : HexCoord) = (0,0) from rfl]
    · have hz : x-z ≠ (0,0) := fun he => h ((sub_eq_zero.mp he).symm)
      simp [h, hz]
  simp_rw [he]
  simp

/-- The signed spatial covariance used by the selected regular lift is
the normalized lattice inverse of the actual absorbed multiplier. -/
theorem physicalVacuumFirstChange_nativeLatticeRow_eq_inverse_of_localDecay
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart F z O) (j : Fin 2)
    {R : ℝ} (hR : R < Real.pi)
    (hcont : ∀ w, Continuous (physicalTorusUVLocalCorrection (sourceFastSetup F z) O j w))
    (hzero : ∀ w k, R < momentumNorm k →
      physicalTorusUVLocalCorrection (sourceFastSetup F z) O j w k = 0)
    (hsum : ∀ w, Summable (fun x : HexCoord => ‖shellInverseFourierInterpolation
      (physicalTorusUVLocalCorrection (sourceFastSetup F z) O j w) (x.1,x.2)‖))
    (x : HexCoord) :
    physicalVacuumNativeLatticeRow F z O j x =
      normalizedFourierInverse (physicalTorusUVNativeFastSymbol (sourceFastSetup F z) O j) x := by
  obtain ⟨hf,hFourier⟩ := nativeLatticeRow_fourier_of_decay F z O hO j hR hcont hzero hsum
  rw [← show (fun k => ∑' z', physicalVacuumNativeLatticeRow F z O j z' *
      conj (correctGramCharacter z' k)) =
      physicalTorusUVNativeFastSymbol (sourceFastSetup F z) O j from by
        funext k
        simpa [correctGramCharacter, ← Complex.exp_conj, map_mul,
          Complex.conj_I, Complex.conj_ofReal, momentumPairing] using hFourier k]
  exact (inverseFourier_latticeSeries _ hf x).symm

/-- A complete stencil in the physical momentum coordinates gives the
delta plus the normalized inverse Fourier remainder. -/
theorem vacuumFirstChange_planarStencil_eq
    (w : LiquidHoneycombWeights) (m : ℝ × ℝ → ℂ)
    (hm : Integrable m fatPatternMomentumMeasure) (x y : HexCoord) :
    (∑ r : Fin 3, (fatPatternSymbolWeight w r : ℂ) *
      normalizedFourierInverse m (fatPatternSymbolNeighbor x r - y)) =
      (if x = y then 1 else 0) +
        normalizedFourierInverse (fun k => kasteleynSymbol w k * m k - 1) (x-y) := by
  classical
  let o : Fin 3 → HexCoord := ![(0,0),(1,0),(0,1)]
  let μ := fatPatternMomentumMeasure
  have hi (a : HexCoord) : Integrable (fun k => m k * correctGramCharacter a k) μ :=
    hm.mul_bdd (by fun_prop [correctGramCharacter])
      (Filter.Eventually.of_forall fun k => (correctGramCharacter_norm a k).le)
  have hphase (r : Fin 3) (k : ℝ × ℝ) :
      correctGramCharacter (fatPatternSymbolNeighbor x r - y) k =
        correctGramCharacter (x-y) k * correctGramCharacter (o r) k := by
    rw [show fatPatternSymbolNeighbor x r - y = (x-y) + o r by
      fin_cases r <;> simp [fatPatternSymbolNeighbor,o] <;> abel, selectedPatchCharacter_add]
  have hK (k : ℝ × ℝ) : (∑ r : Fin 3, (fatPatternSymbolWeight w r : ℂ) *
      (m k * correctGramCharacter (fatPatternSymbolNeighbor x r - y) k)) =
      (kasteleynSymbol w k * m k) * correctGramCharacter (x-y) k := by
    simp_rw [hphase, ← selectedPatchCharacter_symbol w k]
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun r _ => by dsimp only [o]; ring)
  have hKi : Integrable (fun k => (kasteleynSymbol w k * m k) *
      correctGramCharacter (x-y) k) μ := by
    simp_rw [← hK]
    exact integrable_finsetSum _ (fun r _ => (hi _).const_mul _)
  simp_rw [normalizedFourierInverse_eq_momentumIntegral]
  change (∑ r : Fin 3, (fatPatternSymbolWeight w r : ℂ) *
      ∫ k, m k * correctGramCharacter (fatPatternSymbolNeighbor x r - y) k ∂μ) =
      _ + ∫ k, (kasteleynSymbol w k * m k - 1) * correctGramCharacter (x-y) k ∂μ
  simp_rw [← integral_const_mul, ← integral_finsetSum _ (fun r _ => (hi _).const_mul _), hK]
  have hd := normalizedFourierInverse_one (x-y)
  rw [normalizedFourierInverse_eq_momentumIntegral] at hd
  change (∫ k, 1 * correctGramCharacter (x-y) k ∂μ) = _ at hd
  rw [show (fun k => (kasteleynSymbol w k * m k - 1) * correctGramCharacter (x-y) k) =
      fun k => (kasteleynSymbol w k * m k) * correctGramCharacter (x-y) k -
        1 * correctGramCharacter (x-y) k from funext (fun k => sub_mul _ _ _),
      integral_sub hKi (by
        simpa only [one_mul] using (integrable_const (1 : ℂ)).mul_bdd
          (by fun_prop [correctGramCharacter])
          (Filter.Eventually.of_forall fun k => (correctGramCharacter_norm (x-y) k).le)),
      hd]
  by_cases h : x = y
  · subst y
    simp [show (0 : HexCoord) = (0,0) from rfl]
  · have hn : x-y ≠ (0,0) := fun he => h (sub_eq_zero.mp he)
    simp [h,hn]

/-- Complete planar stencils have a Gram remainder with squared
norm equal to its normalized spectral mass. -/
theorem vacuumFirstChange_planarStencil_gram_of_spectralMass
    (w : LiquidHoneycombWeights) (m : ℝ × ℝ → ℂ)
    (hm : Integrable m fatPatternMomentumMeasure) (B : ℝ) :
    let μ := fatPatternMomentumMeasure
    let r k := kasteleynSymbol w k * m k - 1
    Integrable r μ → (∫ k, ‖r k‖ ∂μ) ≤ B →
    ∃ U W : HexCoord → Lp ℂ 2 μ,
      (∀ x, ‖U x‖ ≤ Real.sqrt B) ∧ (∀ y, ‖W y‖ ≤ Real.sqrt B) ∧
      ∀ x y, (∑ d : Fin 3, (fatPatternSymbolWeight w d : ℂ) *
        normalizedFourierInverse m (fatPatternSymbolNeighbor x d - y)) =
        (if x = y then 1 else 0) + ⟪U x,W y⟫_ℂ := by
  classical
  intro μ r hr hB
  obtain ⟨U,W,hUW,hU,hW⟩ := infraredGram_representation hr
  let coord (x : HexCoord) : ℝ × ℝ := (x.1,x.2)
  refine ⟨U ∘ coord,W ∘ coord,fun x => ?_,fun y => ?_,fun x y => ?_⟩
  · change ‖U (coord x)‖ ≤ Real.sqrt B
    rw [← Real.sqrt_sq (norm_nonneg (U (coord x)))]
    exact Real.sqrt_le_sqrt ((hU (coord x)).le.trans hB)
  · change ‖W (coord y)‖ ≤ Real.sqrt B
    rw [← Real.sqrt_sq (norm_nonneg (W (coord y)))]
    exact Real.sqrt_le_sqrt ((hW (coord y)).le.trans hB)
  rw [vacuumFirstChange_planarStencil_eq w m hm x y, Function.comp_apply, Function.comp_apply,
    ← hUW, normalizedFourierInverse_eq_momentumIntegral]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with k
  simp [momentumPairing,coord,r,Prod.fst_sub,Prod.snd_sub]

end TiltedIsing.Impl.RG.Packet3

