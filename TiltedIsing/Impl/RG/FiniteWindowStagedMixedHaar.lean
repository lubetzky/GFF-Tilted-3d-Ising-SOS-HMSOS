-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedIntegral
public import TiltedIsing.Impl.RG.ReferencePlanarRestoredProductPair
import all TiltedIsing.Impl.RG.ReferencePlanarIncomingProductPair

/-! # Haar translations of the ordinary slots of a mixed cumulant -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- Pairing a bounded function against the mixed vertex measure integrates Haar
translations of the ordinary vertices. The direction at slot zero enters the
same test at its original positions. -/
theorem stagedMixedVertexMeasure_pair_eq_haar (w : Window) {r : ℕ}
    (t₀ : StagedTerm w) (τ : Fin r → StagedTerm w)
    (F : (∀ i, Pos ((Fin.cons t₀ τ : Fin (r + 1) → StagedTerm w) i).f 0) → ℂ)
    (hF : Measurable F) (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B) :
    let tt : Fin (r + 1) → StagedTerm w := Fin.cons t₀ τ
    let T := stagedTorus w
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let e := (MeasurableEquiv.piFinSuccAbove (fun i => Pos (tt i).f 0) 0).symm
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_coefficientProduct (stagedMixedVertexMeasure t₀ τ)]) =
      ∫ᵛ x, (∫ z : Fin r → ReferenceUVSquareTorus T,
        F (e (x 0, fun i => referenceUV_restoreLift T (z i, x i.succ))) *
          ∏ i, referenceUV_liftSign (referenceUV_restoreLiftImages T (z i, x i.succ)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct (fun i => (tt i).kernel)] := by
  classical
  intro tt T e
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let μ := stagedMixedVertexMeasure t₀ τ
  let K (i : Fin (r + 1)) := (tt i).kernel
  let (i : Fin (r + 1)) : IsFiniteMeasure (K i).variation := (tt i).finite_variation
  let (i : Fin (r + 1)) : IsFiniteMeasure (μ i).variation :=
    stagedMixedVertexMeasure_finite t₀ τ i
  let Y := ∀ i, Pos (tt i).f 0
  let Z := Fin r → ReferenceUVSquareTorus T
  let L (p : Y × Z) :=
    F (e (p.1 0, fun i => referenceUV_restoreLift T (p.2 i, p.1 i.succ))) *
      ∏ i, referenceUV_liftSign (referenceUV_restoreLiftImages T (p.2 i, p.1 i.succ))
  let G (x : Y) := ∫ z : Z, L (x,z)
  have hL : Measurable L := by
    apply Measurable.mul
    · apply hF.comp (e.measurable.comp ?_)
      exact ((measurable_pi_apply 0).comp measurable_fst).prodMk
        (Measurable.of_eval fun i => (referenceUV_restoreLift_measurable T).comp
          (((measurable_pi_apply i).comp measurable_snd).prodMk
            ((measurable_pi_apply i.succ).comp measurable_fst)))
    · exact Finset.measurable_prod _ fun i _ =>
        ((measurable_of_countable referenceUV_liftSign).comp
          (referenceUV_restoreLiftImages_measurable T)).comp
          (((measurable_pi_apply i).comp measurable_snd).prodMk
            ((measurable_pi_apply i.succ).comp measurable_fst))
  have hG : Measurable G :=
    (hL.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Z))).measurable
  have hBound (x : ∀ i, Pos (tt i).f 0) :
      ‖G x‖ ≤ B * (volume : Measure (Fin r → ReferenceUVSquareTorus T)).real Set.univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards with z
    change ‖L (x,z)‖ ≤ B
    dsimp only [L]
    rw [norm_mul, norm_prod, Finset.prod_eq_one (fun i _ => ?_), mul_one]
    · exact hB _
    · simpa only [toReal_enorm, ENNReal.toReal_one] using
        congrArg ENNReal.toReal (referenceUV_liftSign_enorm (referenceUV_restoreLiftImages T (z i, x i.succ)))
  rw [coefficientProduct_pair_succ_of_bounded μ F hF B hB,
    coefficientProduct_pair_succ_of_bounded K G hG _ hBound]
  apply VectorMeasure.integral_congr_ae
  filter_upwards with x
  let F₀ (y : ∀ i : Fin r, Pos (τ i).f 0) := F (e (x,y))
  have hF₀ : Measurable F₀ := hF.comp (e.measurable.comp (measurable_const.prodMk measurable_id))
  let hOrdinary (i : Fin r) : IsFiniteMeasure (τ i).kernel.variation := (τ i).finite_variation
  have h := referencePlanar_restoredCoefficientProduct_complexPair T
    (fun i => (τ i).kernel) F₀ hF₀ B (fun _ => hB _)
  have h0 (y : ∀ i : Fin r, Pos (τ i).f 0) : e (x,y) 0 = x := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
    exact @Fin.insertNth_apply_same r (fun i => Pos (tt i).f 0) 0 x y
  have hs (y : ∀ i : Fin r, Pos (τ i).f 0) (i : Fin r) : e (x,y) i.succ = y i := by
    change e (x,y) ((0 : Fin (r + 1)).succAbove i) = y i
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
    exact @Fin.insertNth_apply_succAbove r (fun i => Pos (tt i).f 0) 0 x y i
  simp only [G, L, h0, hs]
  exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
