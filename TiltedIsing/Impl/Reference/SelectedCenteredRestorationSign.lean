-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredPairPhase
import all TiltedIsing.Impl.Reference.SelectedCenteredPairPhase
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.GMT20UVKineticCoefficient
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoreLift
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import Mathlib.Tactic

/-! # Cancellation of the restoration sign on the actual incoming fields -/

public section

open scoped BigOperators

open Filter

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- An image shift of either actual retained field is multiplication by
the antiperiodic sign of that same image. -/
theorem nativeCenteredRetainedProbe_add_image
    (c L T : ℝ) (hT : 0 < T) (a : ℂ) (β : Bool × Bool) (y : ℝ × ℝ) (n : ℤ × ℤ) :
    packet7C3RetainedPositionProbe c L T a β (y + referenceUV_imageDisplacement T n) =
      referenceDensityTorusImageSign n • packet7C3RetainedPositionProbe c L T a β y := by
  unfold packet7C3RetainedPositionProbe
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hphase :
      Complex.exp (referenceDensityTorusRawFourierPhase T k.1.val
        (if β.2 then y + referenceUV_imageDisplacement T n else
          -(y + referenceUV_imageDisplacement T n))) =
        referenceDensityTorusImageSign n *
          Complex.exp (referenceDensityTorusRawFourierPhase T k.1.val (if β.2 then y else -y)) := by
    by_cases hb : β.2
    · simpa only [hb, ite_true, referenceUV_imageDisplacement] using
        referenceTorus_rawPhase_add_image T hT k.1.val n y
    · have hneg : -referenceUV_imageDisplacement T n =
          referenceUV_imageDisplacement T (-n) := by
        simp [referenceUV_imageDisplacement]
      have hy : -(y + referenceUV_imageDisplacement T n) =
          -y + referenceUV_imageDisplacement T (-n) := by
        rw [← hneg]
        abel
      rw [ite_eq_right hb, ite_eq_right hb, hy]
      simpa only [referenceUV_imageDisplacement, referenceDensityTorusImageSign_neg] using
        referenceTorus_rawPhase_add_image T hT k.1.val (-n) (-y)
  rw [hphase]
  by_cases h : decide (k.2 = 1) = β.1
  · simp only [ite_eq_left h, smul_smul]
    congr 1
    ring
  · simp [h]

/-- Translating an entire even incoming block by a period leaves its
ordered exterior word unchanged. -/
theorem nativeCenteredRetainedWord_add_image_of_even
    {f : ℕ} (hf : Even f) (c L T : ℝ) (hT : 0 < T) (a : ℂ)
    (β : Fin f → Bool × Bool) (y : Fin f → ℝ × ℝ) (n : ℤ × ℤ) :
    ExteriorAlgebra.ιMulti ℂ f (fun i =>
        packet7C3RetainedPositionProbe c L T a (β i) (y i + referenceUV_imageDisplacement T n)) =
      ExteriorAlgebra.ιMulti ℂ f (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y i)) := by
  simp_rw [nativeCenteredRetainedProbe_add_image c L T hT a]
  rw [AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨m, hm⟩ := hf
  have h : referenceDensityTorusImageSign n ^ f = 1 := by
    rw [show f = 2*m by omega, pow_mul, referenceUV_imageSign_sq, one_pow]
  rw [h, one_smul]

/-- The sign multiplying the restored complex measure cancels the
actual field phases from wrapping its incoming word. The resulting
word uses the same translated positions with their original order. -/
theorem nativeCenteredRetainedWord_restore_sign
    {f : ℕ} (c L T : ℝ) [Fact (0 < T)] (hT : 0 < T) (a : ℂ)
    (β : Fin f → Bool × Bool)
    (p : ReferenceUVSquareTorus T × ((Fin f ⊕ Fin 0) → ℝ × ℝ)) :
    referenceUV_liftSign (referenceUV_restoreLiftImages T p) •
        ExteriorAlgebra.ιMulti ℂ f (fun i =>
          packet7C3RetainedPositionProbe c L T a (β i) (referenceUV_restoreLift T p (.inl i))) =
      ExteriorAlgebra.ιMulti ℂ f (fun i =>
        packet7C3RetainedPositionProbe c L T a (β i)
          (p.2 (.inl i) + referenceUV_squareCellLift T p.1)) := by
  simp_rw [referenceUV_restoreLift_apply_eq_add_image T p,
    nativeCenteredRetainedProbe_add_image c L T hT a]
  rw [AlternatingMap.map_smul_univ, smul_smul]
  have hs : (referenceUV_liftSign (referenceUV_restoreLiftImages T p))^2 = 1 := by
    rw [referenceUV_liftSign, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => referenceUV_imageSign_sq _
  change (referenceUV_liftSign (referenceUV_restoreLiftImages T p) *
    referenceUV_liftSign (referenceUV_restoreLiftImages T p)) • _ = _
  rw [← pow_two, hs, one_smul]

/-- Both signed orders of the selected outgoing pair are invariant under
a common translation. The two retained legs are evaluated at the same
antiperiodic mode with opposite phases. -/
theorem nativeOutgoingProbe_retainedPair_translate
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (j : ℕ) (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (β : Fin 2 → Bool × Bool) (y : Fin 2 → ℝ × ℝ) (z : ℝ × ℝ) :
    let Q := packet7C3Parameters D
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * Q.sqrtDisc) : ℂ)⁻¹
    nativeOutgoingProbe D g w L (j+1) (ExteriorAlgebra.ιMulti ℂ 2
      (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y i+z))) =
    nativeOutgoingProbe D g w L (j+1) (ExteriorAlgebra.ιMulti ℂ 2
      (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y i))) := by
  classical
  intro Q c s T a
  let k := irEquiv c L (⟨(0,0),hn⟩,w)
  let e := phiIdx k false
  let f := phiIdx k true
  let Probe (i : Fin 2) (y : ℝ × ℝ) := packet7C3RetainedPositionProbe c L T a (β i) y
  let θ := referenceDensityTorusRawFourierPhase T (0,0)
  let phase (p : Bool) := Complex.exp (θ (if p then -z else z))
  have hT : 0 < T := mul_pos (half_pos (packet7Radius_pos D)) hL
  have hT₂ : (T : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hT.ne')
  have hθ (u v : ℝ × ℝ) : θ (u+v) = θ u + θ v := by
    simp only [θ, referenceDensityTorusRawFourierPhase, Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  have hc (i : Fin 2) (p : Bool) :
      Probe i (y i+z) (phiIdx k p) = phase p * Probe i (y i) (phiIdx k p) := by
    apply mul_left_cancel₀ hT₂
    rw [mul_left_comm _ (phase p)]
    have h₁ := retainedProbe_scaled_at_mode c L T hT a w (0,0) hn (β i) (y i+z) p
    have h₀ := retainedProbe_scaled_at_mode c L T hT a w (0,0) hn (β i) (y i) p
    change (T : ℂ)^2 * Probe i (y i+z) (phiIdx k p) = phase p * ((T : ℂ)^2 * Probe i (y i) (phiIdx k p))
    rw [h₁, h₀]
    by_cases he : decide (w = 1) = (β i).1 ∧ p = !(β i).2
    · simp only [if_pos he]
      have hsigned :
          (if (β i).2 then y i+z else -(y i+z)) =
          (if (β i).2 then y i else -(y i)) + (if p then -z else z) := by
        rw [he.2]
        cases hb : (β i).2 <;> simp [hb, neg_add] <;> abel
      change _ * Complex.exp (θ (if (β i).2 then y i+z else -(y i+z))) = _
      rw [hsigned, hθ, Complex.exp_add]
      dsimp only [phase]
      ac_rfl
    · simp only [if_neg he, mul_zero]
  have hphase : phase false * phase true = 1 := by
    change Complex.exp (θ z) * Complex.exp (θ (-z)) = 1
    rw [← Complex.exp_add, ← hθ, add_neg_cancel]
    simp [θ, referenceDensityTorusRawFourierPhase]
  have hpair (Y : Fin 2 → Gen (irDim c L)) :
      (basis (irDim c L)).coord {f,e} (ExteriorAlgebra.ιMulti ℂ 2 Y) =
        Y 0 e * Y 1 f - Y 0 f * Y 1 e := by
    rw [show ({f,e} : Finset _) = {e,f} by simp [Finset.pair_comm],
      ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    exact nativeExteriorCoord_pair k (Y 0) (Y 1)
  have hread (Z : Alg (irDim c L)) :
      nativeOutgoingProbe D g w L (j+1) Z =
        (nativeCarry D j g) * ((L : ℂ)^2 * (-1) * ((basis _).coord {f,e} Z)) := by
    simp only [nativeOutgoingProbe, nativeSourceProbe, dite_eq_left hn, nativeCarry,
      LinearMap.smul_apply, smul_eq_mul]
    change (nativeDivisor D g (j+1))⁻¹ *
      (((L : ℂ)^2 * (if f < e then 1 else -1)) * (basis _).coord {f,e} Z) = _
    rw [ite_eq_right (not_lt_of_ge (phiIdx_false_lt_true k).le)]
  change nativeOutgoingProbe D g w L (j+1) (ExteriorAlgebra.ιMulti ℂ 2
      (fun i => Probe i (y i+z))) =
    nativeOutgoingProbe D g w L (j+1) (ExteriorAlgebra.ιMulti ℂ 2 (fun i => Probe i (y i)))
  simp only [hread, hpair, e, f, hc]
  congr 1
  congr 1
  calc
    _ = (phase false * phase true) *
        (Probe 0 (y 0) e * Probe 1 (y 1) f - Probe 0 (y 0) f * Probe 1 (y 1) e) := by ring
    _ = _ := by rw [hphase, one_mul]

end TiltedIsing.Impl.Reference.Packet7R1
