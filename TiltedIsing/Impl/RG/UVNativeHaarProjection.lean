-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
public import TiltedIsing.Impl.Reference.GMT20FiniteModelParameters
import all TiltedIsing.Impl.RG.UVNativeCellFourier
import Mathlib.Tactic

/-! # Restoring the translation in an ordered UV Fourier test -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference.GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51

private theorem character_add_position (k x y : ℝ × ℝ) :
    character k (x + y) = character k x * character k y := by
  unfold character
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

/-- The signed Haar restoration multiplies the pinned ordered test by
the Haar integral for the total momentum of all fermion and source slots. -/
theorem packet9UV_restoredFourierPair_eq_haar_mul_pinned {f m : ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (n : Fin f → ℤ × ℤ) (b : Fin f → Bool) (v : Fin m → ℤ × ℤ)
    (μ : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let q := fun i => if b i then adaptedMode L (n i) else -adaptedMode L (n i)
    let p : Fin m → ℝ × ℝ := fun i => (2*Real.pi/L*(v i).1, 2*Real.pi/L*(v i).2)
    let k := Sum.elim q p
    let phase := fun x : (Fin f ⊕ Fin m) → ℝ × ℝ => Complex.exp
      (Complex.I * ((∑ i, ((k i).1 * (x i).1 + (k i).2 * (x i).2) : ℝ) : ℂ))
    let B := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ x, phase x ∂[B; referenceUV_restoreCoefficient L μ]) =
      (∫ t : ReferenceUVSquareTorus L,
        phase (fun _ => referenceUV_squareCellLift L t)) * ∫ᵛ x, phase x ∂[B; μ] := by
  intro q p k phase B
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  have hprod (x : X) : phase x = ∏ i, character (k i) (x i) := by
    unfold phase character
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  have hm : Measurable phase := by
    apply Continuous.measurable
    unfold phase
    fun_prop
  have hn (x : X) : ‖phase x‖ = 1 := by
    unfold phase
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [referenceUV_restoreCoefficient_complexPair L μ phase hm 1 (fun x => (hn x).le)]
  have htest (x : X) (t : ReferenceUVSquareTorus L) :
      phase (referenceUV_restoreLift L (t,x)) * referenceUV_liftSign
        (referenceUV_restoreLiftImages L (t,x)) =
        phase x * phase (fun _ => referenceUV_squareCellLift L t) := by
    let η := referenceUV_restoreLiftImages L (t,x)
    let y := referenceUV_squareCellLift L t
    have hLift : referenceUV_restoreLift L (t,x) =
        fun i => x i + y + referenceUV_imageDisplacement L (η i) :=
      funext (referenceUV_restoreLift_apply_eq_add_image L (t,x))
    have hphase : phase (referenceUV_restoreLift L (t,x)) =
        referenceUV_liftSign η * (phase x * phase (fun _ => y)) := by
      simp only [hprod, hLift, Fintype.prod_sum_type]
      have hf (i : Fin f) : character (k (.inl i))
          (x (.inl i) + y + referenceUV_imageDisplacement L (η (.inl i))) =
          referenceDensityTorusImageSign (η (.inl i)) *
            character (k (.inl i)) (x (.inl i) + y) :=
        field_shift L hL (n i) _ (b i) _
      have hs (i : Fin m) : character (k (.inr i))
          (x (.inr i) + y + referenceUV_imageDisplacement L (η (.inr i))) =
          character (k (.inr i)) (x (.inr i) + y) :=
        source_shift L hL (v i) _ _
      simp_rw [hf, hs, character_add_position, Finset.prod_mul_distrib]
      unfold referenceUV_liftSign
      ring
    have hSign : referenceUV_liftSign η ^ 2 = 1 := by
      simp [referenceUV_liftSign, ← Finset.prod_pow, referenceUV_imageSign_sq]
    change phase (referenceUV_restoreLift L (t,x)) * referenceUV_liftSign η = _
    rw [hphase, show ∀ a z : ℂ, a * z * a = a^2 * z by intros; ring, hSign, one_mul]
  simp_rw [htest, integral_const_mul]
  let A := ∫ t : ReferenceUVSquareTorus L, phase (fun _ => referenceUV_squareCellLift L t)
  change (∫ᵛ x, phase x * A ∂[B; μ]) = _
  simp_rw [mul_comm (phase _) A]
  exact referenceUV_pair_const_mul μ phase
    (Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => (hn x).le)) A

end TiltedIsing.Impl.RG.Weak51
