-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearModeReadout
public import TiltedIsing.Impl.RG.ReferencePlanarWidthBilinearSelectionPair
import all TiltedIsing.Impl.RG.ReferencePlanarWidthBilinearProbeLimit
import Mathlib.Tactic

/-! # Fixed-cutoff limit of the signed pinned two-leg readout -/

public section

open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace TiltedIsing.Impl.RG

/-- The zero-momentum planar readout is the signed sum over retained
words, with one fixed source pin. -/
@[expose] noncomputable def referencePlanar_widthBilinearModeMass {r q : ℕ}
    (w : ℝ) (h : ℤ) (n : ℕ) (χ : ReferenceUVBilinearChiralities q)
    (j : Fin q) (ω ω' : Bool) : ℂ :=
  ∑ s : {s // s ∈ referenceUV_bareSelections r q 2},
    let α := referenceUV_bilinearRetainedWord χ s
    let μ := referencePlanar_widthBilinearSelectedLog w χ s (.inr j) h n
    (if α 0 = (ω,true) ∧ α 1 = (ω',false) then μ univ else 0) -
      (if α 1 = (ω,true) ∧ α 0 = (ω',false) then μ univ else 0)

private theorem widthBilinearSelection_phase_tendsto {r q : ℕ} [Nonempty (Fin (r+q))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M)
    (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q 2}) (j : Fin q)
    (k : ℤ × ℤ) (i i' : Fin 2) :
    Tendsto (fun l : ℝ =>
      let T := referencePlanar_bilinearSide l / w
      let hT := div_pos (referencePlanar_bilinearSide_pos l) hw
      let L := w*T
      let v := referencePlanar_widthTorusPotential T w hT hw
      ∫ᵛ x, referenceUV_bilinearPhase L k i i' x ∂[ContinuousLinearMap.mul ℝ ℂ;
        (referenceUV_bilinearSelectedCoefficient L v χ s (.inr j)).anchoredLog L (mul_pos hw hT) M h n (.inr j)])
      atTop (𝓝 (referencePlanar_widthBilinearSelectedLog w χ s (.inr j) h n univ)) := by
  have H := referencePlanar_widthBilinearSelection_pair_tendsto w hw M h n hM χ s (.inr j)
    (fun l => referenceUV_bilinearPhase (referencePlanar_bilinearSide l) k i i')
    (fun l => (referenceUV_bilinearPhase_continuous _ _ _ _).measurable)
    (fun l x => (referenceUV_bilinearPhase_norm _ _ _ _ x).le)
    (bilinearPhaseTest_tendsto k i i')
  refine H.congr fun l => ?_
  dsimp only
  have he := congrArg (fun L => referenceUV_bilinearPhase (q := q) L k i i')
    (mul_div_cancel₀ (referencePlanar_bilinearSide l) hw.ne')
  exact congrArg (fun F => ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; _]) he.symm

private theorem widthBilinearSelection_word_tendsto {r q : ℕ} [Nonempty (Fin (r+q))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M)
    (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q 2}) (j : Fin q)
    (ω ω' : Bool) (k : ℤ × ℤ) :
    let α := referenceUV_bilinearRetainedWord χ s
    let μ := referencePlanar_widthBilinearSelectedLog w χ s (.inr j) h n
    Tendsto (fun l : ℝ =>
      let T := referencePlanar_bilinearSide l / w
      let hT := div_pos (referencePlanar_bilinearSide_pos l) hw
      let L := w*T
      let v := referencePlanar_widthTorusPotential T w hT hw
      ∫ᵛ x, referenceUV_bilinearWordPhase L k ω ω' α x ∂[ContinuousLinearMap.mul ℝ ℂ;
        (referenceUV_bilinearSelectedCoefficient L v χ s (.inr j)).anchoredLog L (mul_pos hw hT) M h n (.inr j)])
      atTop (𝓝 ((if α 0 = (ω,true) ∧ α 1 = (ω',false) then μ univ else 0) -
        (if α 1 = (ω,true) ∧ α 0 = (ω',false) then μ univ else 0))) := by
  intro α μ
  have hp := widthBilinearSelection_phase_tendsto w hw M h n hM χ s j k
  by_cases h01 : α 0 = (ω,true) ∧ α 1 = (ω',false)
  · have h10 : ¬(α 1 = (ω,true) ∧ α 0 = (ω',false)) := fun h10 => by
      have he := congrArg Prod.snd (h01.1.symm.trans h10.2)
      simp at he
    rw [ite_eq_left h01, ite_eq_right h10, sub_zero]
    refine (hp 0 1).congr fun l => ?_
    dsimp only
    have he (L : ℝ) : referenceUV_bilinearWordPhase (q := q) L k ω ω' α =
        referenceUV_bilinearPhase L k 0 1 := by
      funext x
      rw [referenceUV_bilinearWordPhase, ite_eq_left h01, ite_eq_right h10, sub_zero]
    rw [he]
  · by_cases h10 : α 1 = (ω,true) ∧ α 0 = (ω',false)
    · rw [ite_eq_right h01, ite_eq_left h10, zero_sub]
      refine (hp 1 0).neg.congr fun l => ?_
      dsimp only
      have he (L : ℝ) : referenceUV_bilinearWordPhase (q := q) L k ω ω' α =
          -referenceUV_bilinearPhase L k 1 0 := by
        funext x
        rw [referenceUV_bilinearWordPhase, ite_eq_right h01, ite_eq_left h10, zero_sub]
        rfl
      rw [he, VectorMeasure.integral_neg]
    · have hz (L : ℝ) : referenceUV_bilinearWordPhase (q := q) L k ω ω' α = 0 := by
        funext x
        rw [referenceUV_bilinearWordPhase, ite_eq_right h01, ite_eq_right h10, sub_self]
        rfl
      rw [ite_eq_right h01, ite_eq_right h10, sub_self]
      simp only [hz, Pi.zero_apply, VectorMeasure.integral_zero]
      exact tendsto_const_nhds

theorem referencePlanar_widthBilinearPinnedWordPairings_tendsto {r q : ℕ}
    [Nonempty (Fin (r+q))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M)
    (χ : ReferenceUVBilinearChiralities q) (j : Fin q) (ω ω' : Bool) (k : ℤ × ℤ) :
    Tendsto (fun l : ℝ =>
      let T := referencePlanar_bilinearSide l / w
      let hT := div_pos (referencePlanar_bilinearSide_pos l) hw
      let L := w*T
      referenceUV_bilinearPinnedWordPairings (r := r) L (mul_pos hw hT) M h n
        (referencePlanar_widthTorusPotential T w hT hw) χ j ω ω' k)
      atTop (𝓝 (referencePlanar_widthBilinearModeMass (r := r) w h n χ j ω ω')) := by
  unfold referenceUV_bilinearPinnedWordPairings referencePlanar_widthBilinearModeMass
  exact tendsto_finset_sum _ fun s _ =>
    widthBilinearSelection_word_tendsto w hw M h n hM χ s j ω ω' k

end TiltedIsing.Impl.RG
