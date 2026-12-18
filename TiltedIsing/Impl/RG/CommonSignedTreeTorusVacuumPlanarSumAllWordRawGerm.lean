-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledSubword
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialRawTaylor
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import Mathlib.Tactic

/-! # The finite corrected coefficient table as a source polynomial -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped FirstSourceGaussianBanach

/-- A raw input that realizes the prescribed corrected words on
independent labelled amplitudes. The factorial converts each
Taylor-normalized row back to a derivative. -/
@[expose] noncomputable def allWordRawGerm {m : ℕ}
    (U : SourceWord → Raw) (w : Fin m → CoefficientRgEdge) (t : Fin m → ℂ) : Raw :=
  fun n a z => allWordLabelledPolynomial m
    (allWordLabelledTable m fun mask =>
      ((allWordSubwordLength m mask).factorial : ℂ) *
        U (List.ofFn (allWordSubword m mask w)) n a z) t

/-- The finite corrected germ is analytic in all labelled variables. -/
theorem allWordRawGerm_analyticAt {m : ℕ}
    (U : SourceWord → Raw) (w : Fin m → CoefficientRgEdge) (t : Fin m → ℂ)
    (n : ℕ) (a : Fin n → JetLeg) (z : Fin n → Pt) :
    AnalyticAt ℂ (fun u => allWordRawGerm U w u n a z) t :=
  allWordLabelledPolynomial_analyticAt m _ t

/-- Any injective list of auxiliary edge labels selects the independent
coordinate direction of that occurrence. The labels are used only
for the finite Taylor readout. -/
noncomputable def allWordRawGermDirection {m : ℕ}
    (labels : Fin m → CoefficientRgEdge) (e : CoefficientRgEdge) : Fin m → ℂ :=
  ∑ i, if labels i = e then allWordCoordinateDirection m i else 0

private theorem allWordRawGermDirection_apply_label {m : ℕ}
    (labels : Fin m → CoefficientRgEdge) (h : Function.Injective labels) (i : Fin m) :
    allWordRawGermDirection labels (labels i) = allWordCoordinateDirection m i := by
  classical
  unfold allWordRawGermDirection
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right (fun he => hj (h he))
  · simp

/-- The Taylor readout of the synthetic coordinates is exactly the
original raw input for that labelled subword, retaining its factorial
even when the physical edges repeat. -/
theorem allWordRawGerm_taylor_subword {m : ℕ}
    (U : SourceWord → Raw) (w labels : Fin m → CoefficientRgEdge)
    (h : Function.Injective labels) (mask : Fin m → Bool) :
    vacuumPlanarSpatialTaylorInput (allWordRawGerm U w)
      (allWordRawGermDirection labels) 0 (List.ofFn (allWordSubword m mask labels)) =
      U (List.ofFn (allWordSubword m mask w)) := by
  funext n a z
  let b := allWordSubwordLength m mask
  let v := allWordSubword m mask (allWordCoordinateDirection m)
  let c := allWordLabelledTable m fun mask =>
    ((allWordSubwordLength m mask).factorial : ℂ) * U (List.ofFn (allWordSubword m mask w)) n a z
  let f := allWordLabelledPolynomial m c
  have hf : AnalyticAt ℂ f 0 := allWordLabelledPolynomial_analyticAt m c 0
  have hAxis : allWordRawGermDirection labels ∘ allWordSubword m mask labels = v := by
    rw [← allWordSubword_comp]
    congr 1
    funext i
    exact allWordRawGermDirection_apply_label labels h i
  have hJet := allWordLabelledJet_polynomial m c
  have hD := allWordLabelledJet_coeff_eq_iteratedFDeriv 0 m (allWordCoordinateDirection m) mask f hf
  rw [hJet,allWordLabelledTable_coeff] at hD
  unfold vacuumPlanarSpatialTaylorInput
  simp only [List.length_ofFn]
  rw [List.map_ofFn,hAxis]
  change (b.factorial : ℂ)⁻¹ * sourceDirectionalDerivative (List.ofFn v) f 0 = _
  rw [sourceDirectionalDerivative_ofFn hf]
  change (b.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ b f 0 v = _
  rw [← hD,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero b),one_mul]

/-- A coordinate which vanishes on every corrected input word stays
zero throughout its finite polynomial realization. -/
theorem allWordRawGerm_eq_zero_of_coordinates {m : ℕ}
    (U : SourceWord → Raw) (w : Fin m → CoefficientRgEdge)
    (n : ℕ) (a : Fin n → JetLeg) (z : Fin n → Pt)
    (h : ∀ e, U e n a z = 0) (t : Fin m → ℂ) : allWordRawGerm U w t n a z = 0 := by
  have h₀ : ∀ (m : ℕ) (t : Fin m → ℂ), allWordLabelledPolynomial m (0 : AllWordLabelledJet ℂ m) t = 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro t
      change allWordLabelledPolynomial m 0 (Fin.init t) +
        t (Fin.last m) • allWordLabelledPolynomial m 0 (Fin.init t) = 0
      simp only [ih,smul_zero,add_zero]
  have hTable (m : ℕ) :
      allWordLabelledTable m (fun _ => (0 : ℂ)) = (0 : AllWordLabelledJet ℂ m) := by
    induction m with
    | zero => rfl
    | succ m ih => exact TrivSqZeroExt.ext ih ih
  unfold allWordRawGerm
  simp only [h,mul_zero,hTable,h₀]

end TiltedIsing.Impl.RG.Packet3

