-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusAllocation
import TiltedIsing.Impl.RG.TorusFirstTreesSpatialActivity
import Mathlib.Tactic

/-! # Thin, fat, and free endpoint factors for the allocated torus vacuum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical

/-- The positive thin and fat contributions at the labelled torus input.
A free source contributes its original edge coefficient. -/
@[expose] noncomputable def vacuumTorusEndpointSplitMass
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {J : Finset (RGTorusEdgeOrbit T)}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fat : Bool) :
    TorusFirstTreesInput T J → ℝ
  | .inl P => if fat then ‖rgTorusLabelledFatCoefficient D β hβ ξ hξ hT Q w y P‖
      else ‖rgTorusLabelledThinCoefficient D β hβ ξ hξ hT Q w y P‖
  | .inr e => if fat then 0 else ‖rgBerezinEdgeCoefficient T w y e.val‖

private theorem vacuumTorusInputBaseScalar_norm_le_split
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {J : Finset (RGTorusEdgeOrbit T)}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (p : TorusFirstTreesInput T J) :
    ‖torusFirstTreesInputBaseScalar D β ξ hT w y p‖ ≤
      ∑ fat, vacuumTorusEndpointSplitMass Q hT w y fat p := by
  cases p with
  | inl P =>
    have h : rgTorusLabelledCoefficient D β ξ hT w y P =
        rgTorusLabelledThinCoefficient D β hβ ξ hξ hT Q w y P +
          rgTorusLabelledFatCoefficient D β hβ ξ hξ hT Q w y P := by
      unfold rgTorusLabelledCoefficient rgTorusLabelledThinCoefficient rgTorusLabelledFatCoefficient
      rw [Q.torus_fat_part_definition T hT P, Q.torus_thin_part_definition T hT P]
      simp [rgSplitFatCoefficient]
      ring
    rw [Fintype.sum_bool]
    change ‖rgTorusLabelledCoefficient D β ξ hT w y P‖ ≤ _
    rw [h]
    simpa [vacuumTorusEndpointSplitMass, add_comm] using
      norm_add_le (rgTorusLabelledThinCoefficient D β hβ ξ hξ hT Q w y P)
        (rgTorusLabelledFatCoefficient D β hβ ξ hξ hT Q w y P)
  | inr e =>
    simp [vacuumTorusEndpointSplitMass, torusFirstTreesInputBaseScalar]

/-- The actual allocated torus amplitudes spend one free-endpoint budget
for each occupied free vertex. The number of occupied free vertices is
at most the number of labelled sources, including repeated labels. -/
theorem physicalVacuumAllocatedAmplitude_prod_le_split_of_freeReserve
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin m → E) (owner : Fin m → Fin k)
    (p : Fin k → TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)))
    (hi : VacuumTorusAllocationIncident e owner p) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    let amp v := sourceDirectionalDerivative (sourceAllocatedDirections owner (fun j => Pi.single (e j) 1) v)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut y (torusFirstStepProjectSources T E X) (p v)) 0
    let charge v := if (p v).isRight then a else 1
    a^m * (∏ v, ‖amp v‖) ≤ ∏ v, charge v * ∑ fat, vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights y fat (p v) := by
  intro amp charge
  let J := Finset.univ.filter fun v : Fin k => (p v).isRight
  have hJ : J ⊆ Finset.univ.image owner := by
    intro v hv
    have hp : torusFirstTreesPureSource (p v) := by
      have h := (Finset.mem_filter.mp hv).2
      cases hv' : p v <;> simp_all [torusFirstTreesPureSource]
    obtain ⟨j,hj⟩ := hi.2 v hp
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ j,hj⟩
  have hn : J.card ≤ m := (Finset.card_le_card hJ).trans
    (by simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := owner)))
  have he : (∏ v, charge v) = a^J.card := by
    dsimp only [charge,J]
    rw [← Finset.prod_filter, Finset.prod_const]
  have hcharge (v : Fin k) : 0 ≤ charge v := by unfold charge; split <;> positivity
  have hamp (v : Fin k) : ‖amp v‖ ≤ ∑ fat, vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights y fat (p v) := by
    dsimp only [amp]
    rw [physicalVacuumAllocatedAmplitude_eq_base_of_incident D β ξ hT cut y e owner p hi v]
    simp only [norm_mul, torusFirstTreesPatchInputSign, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact vacuumTorusInputBaseScalar_norm_le_split Q hT cut.cutoff.weights y (p v)
  calc
    _ ≤ (∏ v, charge v) * (∏ v, ‖amp v‖) := by
      rw [he]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha.le ha₁ hn)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun v _ => mul_nonneg (hcharge v) (norm_nonneg _))
        (fun v _ => mul_le_mul_of_nonneg_left (hamp v) (hcharge v))

end TiltedIsing.Impl.RG.Packet3

