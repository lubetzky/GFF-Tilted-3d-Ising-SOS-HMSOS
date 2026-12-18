-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledInput
import all TiltedIsing.Impl.Reference.SelectedOrdinaryCumulantJet
import TiltedIsing.Impl.Reference.SelectedCenteredRestorationSign
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! # Taylor trim with derivatives already present on native fields -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A partially evaluated ordered native word, as a linear functional
of the field at the moving occurrence. -/
@[expose] noncomputable def nativeOrdinaryOccurrenceRead {c L : ℝ} {f : ℕ}
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) (Y : Fin f → Gen (irDim c L)) (i : Fin f) :
    Gen (irDim c L) →ₗ[ℂ] ℂ :=
  read.comp ((ExteriorAlgebra.ιMulti ℂ f).toMultilinearMap.toLinearMap Y i)

/-- Differentiating a single moving leg of the ordered exterior word
adds its displacement direction to precisely that leg. -/
theorem nativeOrdinaryOccurrenceJet_word_hasDerivAt {f : ℕ}
    (c L T : ℝ) (a : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (Y : Fin f → Gen (irDim c L)) (i : Fin f) (β : Bool × Bool)
    (dirs : List (ℝ × ℝ)) (x v : ℝ × ℝ) (t : ℝ) :
    let F (D : List (ℝ × ℝ)) (u : ℝ) :=
      read (ExteriorAlgebra.ιMulti ℂ f
        (Function.update Y i (nativeOrdinaryOccurrenceJet c L T a β D (x + u • v))))
    HasDerivAt (F dirs) (F (v :: dirs) t) t := by
  simpa only [nativeOrdinaryOccurrenceRead, LinearMap.comp_apply, MultilinearMap.toLinearMap_apply,
    AlternatingMap.coe_multilinearMap]
    using hasDerivAt_occurrenceJet_read c L T a β (nativeOrdinaryOccurrenceRead read Y i) dirs x v t

/-- The Taylor difference on a moving occurrence adds a derivative to
that occurrence. The preexisting derivatives stay attached to it. For
a quadratic of order one the first formula supplies the second derivative;
for a quadratic of order zero the second formula supplies both derivatives. -/
theorem nativeOrdinaryOccurrenceJet_affine_taylor
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (dirs : List (ℝ × ℝ))
    (K : Gen (irDim c L) →ₗ[ℂ] ℂ) (x v : ℝ × ℝ) :
    let F (D : List (ℝ × ℝ)) (t : ℝ) :=
      K (nativeOrdinaryOccurrenceJet c L T a β D (x + t • v))
    F dirs 1 - F dirs 0 = (∫ t in (0 : ℝ)..1, F (v :: dirs) t) ∧
      F dirs 1 - F dirs 0 - F (v :: dirs) 0 =
        ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * F (v :: v :: dirs) t := by
  intro F
  have hD (D : List (ℝ × ℝ)) (t : ℝ) :
      HasDerivAt (F D) (F (v :: D) t) t :=
    hasDerivAt_occurrenceJet_read c L T a β K D x v t
  have hC (D : List (ℝ × ℝ)) : Continuous (F D) :=
    continuous_iff_continuousAt.mpr fun t => (hD D t).continuousAt
  have hInt (D : List (ℝ × ℝ)) : IntervalIntegrable (F D) volume 0 1 :=
    (hC D).intervalIntegrable _ _
  have hOne : (∫ t in (0 : ℝ)..1, F (v :: dirs) t) = F dirs 1 - F dirs 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD dirs t) (hInt (v :: dirs))
  refine ⟨hOne.symm, ?_⟩
  let u (t : ℝ) : ℂ := 1 - (t : ℂ)
  have hu (t : ℝ) : HasDerivAt u (-1) t := by
    simpa [u] using Complex.ofRealCLM.hasDerivAt.const_sub (1 : ℂ)
  have hcu : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := (1 : ℝ)) hcu.continuousOn (hC (v :: dirs)).continuousOn
    (fun t _ => hu t) (fun t _ => hD (v :: dirs) t) (intervalIntegrable_const (c := (-1 : ℂ)))
    (hInt (v :: v :: dirs))
  change (∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * F (v :: v :: dirs) t) = _ at hParts
  rw [show u 1 = 0 by simp [u], show u 0 = 1 by simp [u]] at hParts
  simp only [zero_mul, one_mul, zero_sub, neg_one_mul, intervalIntegral.integral_neg] at hParts
  rw [hParts, hOne]
  abel

/-- A full antiperiod gives an exact first-derivative representation
of an untrimmed contact readout. The displacement is the physical
period, so estimating a finite-to-limit contact correction by this
identity must also pay that displacement. -/
theorem nativeOrdinaryOccurrenceJet_contact_eq_period_integral
    (c L T : ℝ) (hT : 0 < T) (a : ℂ) (β : Bool × Bool)
    (K : Gen (irDim c L) →ₗ[ℂ] ℂ) (x : ℝ × ℝ) :
    let v := referenceUV_imageDisplacement T (1,0)
    K (nativeOrdinaryOccurrenceJet c L T a β [] x) =
      (-1/2 : ℂ) * ∫ t in (0 : ℝ)..1,
        K (nativeOrdinaryOccurrenceJet c L T a β [v] (x + t • v)) := by
  intro v
  have h := (nativeOrdinaryOccurrenceJet_affine_taylor c L T a β [] K x v).1
  dsimp only at h
  simp only [one_smul, zero_smul, add_zero, nativeOrdinaryOccurrenceJet_nil,
    show v = referenceUV_imageDisplacement T (1,0) from rfl,
    nativeCenteredRetainedProbe_add_image c L T hT, map_smul, smul_eq_mul] at h
  have hsign : referenceDensityTorusImageSign (1,0) = -1 := by
    norm_num [referenceDensityTorusImageSign, Int.even_iff]
  rw [hsign, neg_one_mul] at h
  rw [← h, nativeOrdinaryOccurrenceJet_nil]
  ring

/-- The period interpolation of a contact uses a unit horizontal
derivative and puts the full period in the coefficient density. -/
theorem nativeOrdinaryOccurrenceJet_contact_eq_unit_period_integral
    (c L T : ℝ) (hT : 0 < T) (a : ℂ) (β : Bool × Bool)
    (K : Gen (irDim c L) →ₗ[ℂ] ℂ) (x : ℝ × ℝ) :
    K (nativeOrdinaryOccurrenceJet c L T a β [] x) =
      (-(T : ℂ)/2) * ∫ t in (0 : ℝ)..1,
        K (nativeOrdinaryOccurrenceJet c L T a β [(1,0)] (x + t • (T,0))) := by
  have h := nativeOrdinaryOccurrenceJet_contact_eq_period_integral c L T hT a β K x
  have hv : referenceUV_imageDisplacement T (1,0) = (T,0) := by
    simp [referenceUV_imageDisplacement]
  dsimp only at h
  rw [hv] at h
  have hscale (y : ℝ × ℝ) :
      nativeOrdinaryOccurrenceJet c L T a β [(T,0)] y =
        (T : ℂ) • nativeOrdinaryOccurrenceJet c L T a β [(1,0)] y := by
    unfold nativeOrdinaryOccurrenceJet
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hp : referenceDensityTorusRawFourierPhase T j.1.val
        (if β.2 then (T,0) else -(T,0)) =
        (T : ℂ) * referenceDensityTorusRawFourierPhase T j.1.val
          (if β.2 then (1,0) else -(1,0)) := by
      simp only [← retainedPhaseCLM_apply]
      have hx : (T,0) = T • ((1,0) : ℝ × ℝ) := by simp
      rw [hx, map_smul, Complex.real_smul]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hp, smul_smul]
    split_ifs <;> ring_nf
  simp_rw [hscale, map_smul, smul_eq_mul, intervalIntegral.integral_const_mul] at h
  rw [h]
  ring

end TiltedIsing.Impl.Reference.Packet7R1
