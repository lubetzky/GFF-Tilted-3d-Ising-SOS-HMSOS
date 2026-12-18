-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticSlowProbeMass
public import TiltedIsing.Impl.Reference.GMT17PureLocalGradLimit
import all TiltedIsing.Impl.Reference.C3QuarticSlowProbeMass
import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import Mathlib.Tactic

/-! # The slow Fourier entries of an occupied row in volume units -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- The coefficient of a retained probe at a chirality and colour,
with the common inverse area taken out. -/
@[expose] noncomputable def packet7C3OccupiedSlowAmplitude (a : ℂ)
    (β : Bool × Bool) (w : ℤˣ) (p : Bool) : ℂ :=
  if decide (w = 1) = β.1 ∧ p = !β.2 then (if β.2 then -a⁻¹ else a⁻¹) else 0

/-- Removing the inverse area from each surviving probe leaves its
chirality and signed colour amplitude times its exact plane wave. -/
theorem packet7C3OccupiedSlowProbe_area_mul_coord
    (c L T : ℝ) (hT : T ≠ 0) (a : ℂ) (β : Bool × Bool) (x : ℝ × ℝ)
    (i : Fin (irDim c L)) (p : Bool) :
    let q := (irEquiv c L).symm i
    (T : ℂ)^2 * phiGen (shiftGen (packet7C3RetainedPositionProbe c L T a β x)) (phiIdx' i p) =
      packet7C3OccupiedSlowAmplitude a β q.2 p *
        Complex.exp (referenceDensityTorusRawFourierPhase T q.1.val (if β.2 then x else -x)) := by
  classical
  intro q
  have hφ (k : Fin (irDim c L)) (b : Bool) :
      phiGen (shiftGen (Pi.single (phiIdx k b) 1)) = phiPart (phiIdx k b) := by
    rw [← phiGen_single]
    exact congrArg Prod.snd (split_shift_phiIdx k b)
  unfold packet7C3RetainedPositionProbe
  simp only [map_sum, map_smul, hφ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    phiPart_phiIdx_apply]
  rw [Finset.sum_eq_single q]
  · have hIdx : (phiIdx' i p).val = (phiIdx i (!β.2)).val ↔ p = !β.2 := by
      change (phiIdx i p).val = (phiIdx i (!β.2)).val ↔ _
      exact ⟨fun h => (phiIdx_inj.mp (Fin.ext h)).2, congrArg (fun b => (phiIdx i b).val)⟩
    rw [show irEquiv c L q = i from (irEquiv c L).apply_symm_apply i]
    simp only [hIdx]
    unfold packet7C3OccupiedSlowAmplitude
    by_cases hc : decide (q.2 = 1) = β.1 <;> by_cases hp : p = !β.2 <;>
      simp only [hc, hp, true_and, false_and, ite_true, ite_false, mul_zero, zero_mul, mul_one]
    have hTc := Complex.ofReal_ne_zero.mpr hT
    field_simp
  · intro k _ hk
    have hIdx : (phiIdx' i p).val ≠ (phiIdx (irEquiv c L k) (!β.2)).val := by
      intro he
      change (phiIdx i p).val = _ at he
      exact hk ((irEquiv c L).injective ((phiIdx_inj.mp (Fin.ext he)).1.symm.trans
        ((irEquiv c L).apply_symm_apply i).symm))
    simp only [ite_eq_right hIdx, mul_zero]
  · simp

/-- For fixed integer momentum labels the retained plane wave tends to
one as the transported period tends to infinity. -/
theorem packet7C3OccupiedSlowPhase_tendsto_one (k : ℤ × ℤ)
    {x : ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun T : ℝ => Complex.exp (referenceDensityTorusRawFourierPhase T k (x T)))
      atTop (𝓝 1) := by
  have hMode : Tendsto (fun T : ℝ => referenceDensityShellMomentum T k) atTop (𝓝 0) :=
    tendsto_adaptedMode k
  have h₁ := ((continuous_fst.tendsto _).comp hMode).mul ((continuous_fst.tendsto _).comp hx)
  have h₂ := ((continuous_snd.tendsto _).comp hMode).mul ((continuous_snd.tendsto _).comp hx)
  have h : Tendsto (fun T : ℝ => referenceDensityTorusRawFourierPhase T k (x T)) atTop (𝓝 0) := by
    simpa only [referenceDensityTorusRawFourierPhase, Prod.fst_zero, Prod.snd_zero,
      zero_mul, add_zero, Complex.ofReal_zero, mul_zero, Function.comp_apply] using
      ((Complex.continuous_ofReal.tendsto _).comp (h₁.add h₂)).const_mul (-Complex.I)
  change Tendsto (Complex.exp ∘ fun T => referenceDensityTorusRawFourierPhase T k (x T)) atTop (𝓝 1)
  rw [← Complex.exp_zero]
  exact (Complex.continuous_exp.tendsto 0).comp h

/-- The coefficient of the linear term of a fixed labelled plane wave
in inverse period. The sign uses the same raw phase as the actual probe. -/
theorem packet7C3OccupiedSlowPhase_firstVariation (k : ℤ × ℤ)
    {x : ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun T : ℝ =>
      (T : ℂ) * (Complex.exp (referenceDensityTorusRawFourierPhase T k (x T)) - 1))
      atTop (𝓝 (referenceDensityTorusRawFourierPhase 1 k x₀)) := by
  let a := -(referenceDensityShellMomentum 1 k).1
  let b := -(referenceDensityShellMomentum 1 k).2
  have h : Tendsto (fun T : ℝ => a * (x T).1 + b * (x T).2) atTop (𝓝 (a * x₀.1 + b * x₀.2)) :=
    (((continuous_fst.tendsto _).comp hx).const_mul a).add
      (((continuous_snd.tendsto _).comp hx).const_mul b)
  have hLim : Complex.I * ((a * x₀.1 + b * x₀.2 : ℝ) : ℂ) =
      referenceDensityTorusRawFourierPhase 1 k x₀ := by
    simp only [a, b, referenceDensityTorusRawFourierPhase, neg_mul, ← neg_add, Complex.ofReal_neg]
    ring
  rw [← hLim]
  refine (tendsto_mul_exp_sub_one h).congr' (Filter.Eventually.of_forall fun T => ?_)
  have h₁ : (referenceDensityShellMomentum T k).1 = (referenceDensityShellMomentum 1 k).1 / T := by
    change (adaptedMode T k).1 = (adaptedMode 1 k).1 / T
    simp only [adaptedMode, div_one]
    ring
  have h₂ : (referenceDensityShellMomentum T k).2 = (referenceDensityShellMomentum 1 k).2 / T := by
    change (adaptedMode T k).2 = (adaptedMode 1 k).2 / T
    simp only [adaptedMode, div_one]
    ring
  congr 3
  simp only [referenceDensityTorusRawFourierPhase, h₁, h₂, a, b]
  push_cast
  ring

/-- Area normalization of the whole surviving exterior coordinate.
Columns stay in the order of the actual finite exterior basis. -/
theorem packet7C3OccupiedSlowWedge_area_pow_mul_coord
    (c L T : ℝ) (hT : T ≠ 0) (a : ℂ) (u : Finset (Fin (2*irDim c L)))
    (β : Fin u.card → Bool × Bool) (x : Fin u.card → ℝ × ℝ)
    (i : Fin u.card → Fin (irDim c L)) (p : Fin u.card → Bool)
    (hu : ∀ k, u.orderEmbOfFin rfl k = phiIdx' (i k) (p k)) :
    let mode k := (irEquiv c L).symm (i k)
    let E r := phiGen (shiftGen (packet7C3RetainedPositionProbe c L T a (β r) (x r)))
    ((T : ℂ)^2)^u.card * (monomialBasis _).coord u (ExteriorAlgebra.ιMulti ℂ u.card E) =
      (Matrix.of fun r k =>
        packet7C3OccupiedSlowAmplitude a (β r) (mode k).2 (p k) *
          Complex.exp (referenceDensityTorusRawFourierPhase T (mode k).1.val
            (if (β r).2 then x r else -x r)) : Matrix (Fin u.card) (Fin u.card) ℂ).det := by
  intro mode E
  rw [occupiedExterior_coord_eq_det]
  let M : Matrix (Fin u.card) (Fin u.card) ℂ := Matrix.of fun r k => E r (u.orderEmbOfFin rfl k)
  change ((T : ℂ)^2)^u.card * M.det = _
  rw [show ((T : ℂ)^2)^u.card = ∏ _r : Fin u.card, (T : ℂ)^2 from by simp,
    ← Matrix.det_mul_column]
  congr 1
  ext r k
  simp only [Matrix.of_apply, M, hu]
  exact packet7C3OccupiedSlowProbe_area_mul_coord c L T hT a (β r) (x r) (i k) (p k)

/-- The four-mode kinetic difference of the raw two-slot phase costs
only one moment of the displacement in the selected direction. -/
theorem packet7C3OccupiedSlow_gradPhase_norm_le
    (c : Bool) (T : ℝ) (hT : 0 < T) (d : ℝ × ℝ) :
    ‖((T : ℂ) / (4 * Real.pi)) *
        gradCombo c (fun k => Complex.exp (referenceDensityTorusRawFourierPhase T k d))‖ ≤
      |crd c d| := by
  have he (k : ℤ × ℤ) :
      Complex.exp (referenceDensityTorusRawFourierPhase T k d) = phaseExp (adaptedMode T k) (-d) := by
    have hk : referenceDensityShellMomentum T k = adaptedMode T k := rfl
    unfold referenceDensityTorusRawFourierPhase phaseExp momentumPairing
    rw [hk]
    simp only [Prod.fst_neg, Prod.snd_neg]
    congr 1
    push_cast
    ring
  simp_rw [he]
  change ‖gradPhaseC c T (-d)‖ ≤ |crd c d|
  have hAbs : |crd c (-d)| = |crd c d| := by
    cases c <;> simp [crd]
  exact (norm_gradPhaseC_le c hT (-d)).trans_eq hAbs

end TiltedIsing.Impl.Reference
