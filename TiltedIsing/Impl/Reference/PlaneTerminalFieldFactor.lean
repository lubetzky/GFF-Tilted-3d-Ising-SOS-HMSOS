-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMarkedContactRows
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import Mathlib.Tactic

/-! # The marked incoming field conversion of each terminal contact -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem markedContactAmplitude_smul {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 1 dirs) (β : Fin f → Bool × Bool)
    (μ : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) (c : ℂ) (l : NativePositionLocalLabel 1) :
    nativePositionContactAmplitude trim nativePositionTrimGeometryP β 1 (c • μ) l =
      c * nativePositionContactAmplitude trim nativePositionTrimGeometryP β 1 μ l := by
  unfold nativePositionContactAmplitude
  by_cases hf : f = 2
  · subst f
    simp only [dite_eq_left (show 2 = nativePositionLocalWordLabels.degree 1 l from rfl)]
    cases trim with
    | keep => simp [NativePositionTrim.contactAmplitudes]
    | quadratic _ hm _ => omega
    | slope _ hm _ => omega
    | quartic _ hm _ => omega
    | marked _ _ _ =>
      simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, nativePositionTrimFirstContact, nativePositionTrimGeometryP,
        AddMonoidHom.id_apply, smul_apply, smul_eq_mul]
      ring
  · simp [show nativePositionLocalWordLabels.degree 1 l = 2 from rfl, hf]

/-- Only the marked root contributes an incoming field factor to a
terminal row. The power is fixed by its degree on the common labels. -/
theorem nativePositionPlaneMarkedContactRow_incoming_factor
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (G : NativePositionShellGeometry) (U : NativePositionWords labels) (l : NativePositionLocalLabel 1)
    (τ : NativePositionPlaneMarkedContactIndex labels) :
    ∃ p : I 1, ∀ x : ℂ,
      nativePositionPlaneMarkedContactRow labels G x U l τ =
        x⁻¹^(labels.degree 1 p/2) * nativePositionPlaneMarkedContactRow labels G 1 U l τ := by
  rcases τ with ((p | ⟨p,K⟩) | ⟨n,t,K⟩)
  · refine ⟨p, ?_⟩
    intro x
    simp only [nativePositionPlaneMarkedContactRow, inv_one, one_pow, one_smul]
    exact markedContactAmplitude_smul _ _ _ _ _
  · refine ⟨p, ?_⟩
    intro x
    simp only [nativePositionPlaneMarkedContactRow, inv_one]
    conv_lhs => rw [NativePositionRetainedSubset.coefficient_eq_smul_unit]
    have hProd : (∏ _ : Fin (0+1), x⁻¹^(labels.degree 1 p/2)) = x⁻¹^(labels.degree 1 p/2) :=
      Fin.prod_univ_one _
    simp only [one_mul, hProd]
    exact markedContactAmplitude_smul _ _ _ _ _
  · refine ⟨t 0, ?_⟩
    intro x
    simp only [nativePositionPlaneMarkedContactRow, inv_one, ite_self]
    conv_lhs => rw [NativePositionRetainedSubset.coefficient_eq_smul_unit]
    simp only [one_mul, Fin.prod_univ_succ, nativePositionTupleSector, Fin.cases_zero, Fin.cases_succ,
      show (1 : Fin 2) ≠ 0 by decide, ite_false, ite_true, one_pow, Finset.prod_const_one, mul_one]
    exact markedContactAmplitude_smul _ _ _ _ _

end TiltedIsing.Impl.Reference.Packet7R1
