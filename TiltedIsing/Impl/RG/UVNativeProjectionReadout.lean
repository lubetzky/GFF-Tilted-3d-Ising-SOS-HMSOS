-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVNativeHaarMass
public import TiltedIsing.Impl.RG.UVNativeCellFourier
import TiltedIsing.Impl.RG.UVNativeFourierProjection
import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing
import Mathlib.Tactic

/-! # The full-cell readout of a signed UV projection -/

public section

open MeasureTheory Set
open scoped BigOperators
open TiltedIsing.Impl.Reference.GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51

/-- The full-cell native test reads the projection of the very same
signed measure transported to the cell. The restored native area
is divided out before the physical Haar and field factors are applied. -/
theorem projectionV2_nativeCellMeasure_eq_restored_pair {f m : ℕ}
    (hf : Even f) (h : 0 < f + m) {L T : ℝ} (hL : 0 < L) (hT : 0 < T) [Fact (0 < T)]
    (n : Fin f → ℤ × ℤ) (b : Fin f → Bool) (v : Fin m → ℤ × ℤ)
    (μ : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ x ∂μ.variation, x (packet8UVNativeAnchor h) = 0) :
    let q (P : ℝ) := fun i => if b i then adaptedMode P (n i) else -adaptedMode P (n i)
    let p (P : ℝ) : Fin m → ℝ × ℝ := fun i => (2*Real.pi/P*(v i).1, 2*Real.pi/P*(v i).2)
    let k := Sum.elim (q T) (p T)
    let phase := fun x : (Fin f ⊕ Fin m) → ℝ × ℝ => Complex.exp
      (Complex.I * ((∑ i, ((k i).1 * (x i).1 + (k i).2 * (x i).2)) : ℝ))
    projectionV2 L (q L) (p L) (packet9UVNativeCellMeasure L (L/T) μ) =
      ((f.factorial : ℂ) * (L : ℂ)^2 / ((L : ℂ)^(2*f) * (T : ℂ)^2)) *
        ∫ᵛ x, phase x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T μ] := by
  intro q p k phase
  let s := L/T
  have hs : s ≠ 0 := div_ne_zero hL.ne' hT.ne'
  have hdiv : s * (2*Real.pi/L) = 2*Real.pi/T := by
    dsimp [s]
    field_simp
  have hq (i : Fin f) : s • q L i = q T i := by
    have ha : s • adaptedMode L (n i) = adaptedMode T (n i) := by
      simp only [adaptedMode, Prod.smul_mk, smul_eq_mul, ← mul_assoc, hdiv]
    by_cases hb : b i <;> simp [q, hb, ha, smul_neg]
  have hp (i : Fin m) : s • p L i = p T i := by
    simp only [p, Prod.smul_mk, smul_eq_mul, ← mul_assoc, hdiv]
  have hmass : (∑ i, q L i) + (∑ j, p L j) = 0 ↔
      (∑ i, q T i) + (∑ j, p T j) = 0 := by
    have ht : s • ((∑ i, q L i) + (∑ j, p L j)) =
        (∑ i, q T i) + (∑ j, p T j) := by simp [smul_add, Finset.smul_sum, hq, hp]
    rw [← ht, smul_eq_zero]
    simp [hs]
  have hk (i : Fin f ⊕ Fin m) : s • Sum.elim (q L) (p L) i = k i := by
    cases i with
    | inl i => exact hq i
    | inr i => exact hp i
  have hphase (x : (Fin f ⊕ Fin m) → ℝ × ℝ) :
      Complex.exp (Complex.I * ((∑ i, ((Sum.elim (q L) (p L) i).1 * (s * (x i).1) +
          (Sum.elim (q L) (p L) i).2 * (s * (x i).2))) : ℝ)) = phase x := by
    unfold phase
    apply congrArg (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)))
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hk i]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hμ : μ.variation univ < ⊤ := measure_lt_top _ _
  have hpint : μ.Integrable phase := by
    have hcont : Continuous phase := by unfold phase; fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    unfold phase
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hr : μ.Integrable (fun x => (phase x).re) := Complex.reCLM.integrable_comp hpint
  have hi : μ.Integrable (fun x => (phase x).im) := Complex.imCLM.integrable_comp hpint
  have hre : μ.Integrable (fun x => ((phase x).re : ℂ)) := Complex.ofRealCLM.integrable_comp hr
  have him' : μ.Integrable (fun x => ((phase x).im : ℂ)) := Complex.ofRealCLM.integrable_comp hi
  have him := him'.const_mul Complex.I
  have hcomplex :
      (∫ᵛ x, phase x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
        (∫ᵛ x, (phase x).re ∂•μ) + Complex.I * (∫ᵛ x, (phase x).im ∂•μ) := by
    let B := ContinuousLinearMap.mul ℝ ℂ
    have heq : phase = fun x => ((phase x).re : ℂ) + Complex.I * ((phase x).im : ℂ) := by
      funext x
      rw [mul_comm Complex.I, Complex.re_add_im]
    calc
      _ = (∫ᵛ x, (((phase x).re : ℂ) + Complex.I * ((phase x).im : ℂ)) ∂[B; μ]) :=
        congrArg (fun F => ∫ᵛ x, F x ∂[B; μ]) heq
      _ = _ := by
        rw [VectorMeasure.integral_fun_add hre him, referenceUV_pair_ofReal μ _ hr,
          referenceUV_pair_const_mul μ _ him',
          referenceUV_pair_ofReal μ _ hi]
  rw [projectionV2_nativeCellMeasure h hL s n b v μ hμ hpin,
    projectionV2_map_nativePinned h L s (q L) (p L) μ hμ hpin]
  dsimp only
  simp_rw [hphase]
  simp only [hmass]
  rw [← hcomplex, packet9UV_restoredFourierPair_eq_haar_mul_pinned T hT n b v μ,
    packet9UV_haarFourierMean_eq hf T hT n b v]
  dsimp only
  split
  · have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp [pow_ne_zero _ hL', hT']
    simp only [phase, k, q, p, div_mul_eq_mul_div]
  · simp

end TiltedIsing.Impl.RG.Weak51
