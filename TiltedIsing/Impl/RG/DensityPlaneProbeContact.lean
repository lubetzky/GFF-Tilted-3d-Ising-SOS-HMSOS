-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityPlaneProbeMass
public import TiltedIsing.Impl.Reference.PositionShellContacts

import TiltedIsing.Impl.Reference.PositionContactAtomReadout

/-! # The plane density probe in marked Taylor contact units -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.RG

/-- A derivative-free quadratic plane term gives the ordered marked
Taylor contact divided by the outgoing unit amplitude. The same sign
applies to both orders of the retained fields. -/
private theorem planeOutgoingProbe_eq_quadraticMarkedContact
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (β : Fin 2 → Bool × Bool)
    (V : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure V.variation]
    (trim : NativePositionTrim 2 1 (fun _ => [])) :
    let s := packet7InitialRadius D / 2
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let label := nativePositionLocalPairColors (decide (w = 1))
    routeBPlaneOutgoingProbe D g w j a β (fun _ => []) V =
      nativePositionContactAmplitude (m := 1) trim nativePositionTrimGeometryP β 1 V label /
        nativeSourceUnitAtomAmplitude D g j := by
  classical
  intro s a label
  cases trim with
  | keep h => norm_num [ordinaryJetOrder] at h
  | quadratic _ hm _ => omega
  | slope _ hm _ => omega
  | quartic hf _ _ => omega
  | marked hf hm ho =>
    have hContact : nativePositionContactAmplitude (m := 1) (.marked hf hm ho)
        nativePositionTrimGeometryP β 1 V label =
        nativePositionQuadraticContactSign β label (fun _ => []) (fun _ => []) * V Set.univ := by
      unfold nativePositionContactAmplitude
      rw [dite_eq_left (show 2 = nativePositionLocalWordLabels.degree 1 label from rfl)]
      simp only [inv_one, one_pow, one_mul, NativePositionTrim.contactAmplitudes,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rfl
    have hOrder : nativePositionLocalColorIndex (label 0) < nativePositionLocalColorIndex (label 1) := by
      change nativePositionLocalColorIndex (nativePositionLocalPairColors (decide (w = 1)) 0) <
        nativePositionLocalColorIndex (nativePositionLocalPairColors (decide (w = 1)) 1)
      cases decide (w = 1) <;> decide
    have hForward : (β = label) ↔
        (β 0).1 = decide (w = 1) ∧ (β 1).1 = decide (w = 1) ∧
          (β 0).2 = true ∧ (β 1).2 = false := by
      simp only [funext_iff, Fin.forall_fin_two, label, nativePositionLocalPairColors, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.ext_iff]
      tauto
    have hBackward : ((fun i => β (Equiv.swap 0 1 i)) = label) ↔
        (β 0).1 = decide (w = 1) ∧ (β 1).1 = decide (w = 1) ∧
          (β 0).2 = false ∧ (β 1).2 = true := by
      simp only [funext_iff, Fin.forall_fin_two, Equiv.swap_apply_left, Equiv.swap_apply_right,
        label, nativePositionLocalPairColors, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.ext_iff]
      tauto
    rw [hContact, nativePositionQuadraticContactSign_bare, ite_eq_left hOrder,
      if_congr hForward rfl (if_congr hBackward rfl rfl)]
    exact packet8Density_planeOutgoingProbe_eq_signedMass D g w j β V

/-- Each retained one-source term tests the same signed contact as the
plane Taylor extraction, in outgoing unit normalization. Both tests
vanish away from the derivative-free quadratic sector. -/
theorem packet8Density_planeOutgoingProbe_eq_markedContact
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (V : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure V.variation]
    (trim : NativePositionTrim f 1 dirs) :
    let s := packet7InitialRadius D / 2
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let label := nativePositionLocalPairColors (decide (w = 1))
    routeBPlaneOutgoingProbe D g w j a β dirs V =
      nativePositionContactAmplitude (m := 1) trim nativePositionTrimGeometryP β 1 V label /
        nativeSourceUnitAtomAmplitude D g j := by
  classical
  intro s a label
  by_cases hf : f = 2
  · subst f
    by_cases hd : ordinaryJetOrder dirs = 0
    · have he : dirs = fun _ => [] := funext ((ordinaryJetOrder_eq_zero_iff dirs).mp hd)
      subst dirs
      exact planeOutgoingProbe_eq_quadraticMarkedContact D g w j β V trim
    · rw [routeBPlaneOutgoingProbe, dite_eq_left rfl, ite_eq_right hd]
      have hContact : nativePositionContactAmplitude (m := 1) trim nativePositionTrimGeometryP β 1 V label = 0 := by
        cases trim with
        | keep _ =>
          unfold nativePositionContactAmplitude
          rw [dite_eq_left (show 2 = nativePositionLocalWordLabels.degree 1 label from rfl)]
          simp only [NativePositionTrim.contactAmplitudes, List.map_nil, List.sum_nil, mul_zero]
        | quadratic _ hm _ => omega
        | slope _ hm _ => omega
        | quartic h _ _ => omega
        | marked _ _ h => exact False.elim (hd h)
      rw [hContact, zero_div]
  · rw [routeBPlaneOutgoingProbe, dite_eq_right hf]
    unfold nativePositionContactAmplitude
    rw [dite_eq_right (show f ≠ nativePositionLocalWordLabels.degree 1 label from hf), zero_div]

end TiltedIsing.Impl.Reference.Packet7R1
