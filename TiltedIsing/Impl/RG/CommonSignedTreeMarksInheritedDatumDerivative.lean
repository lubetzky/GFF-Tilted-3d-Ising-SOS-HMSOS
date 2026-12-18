-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelConcreteTrimmed
public import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart
public import TiltedIsing.Impl.RG.JetKernelTreeFullChart

import TiltedIsing.Impl.RG.JetKernelPropagatorMarksCanonicalEnvelope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic

/-! # Differentiation in the inherited child of a canonical datum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

private theorem datumInputMass_le_norm
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (Q : JetKernelTreeNormParameters)
    (d : JetKernelOneStepColorDatum (r + 1))
    (K : Fin (r + 1) → JetKernelFiniteInputSpace p Q) (i : Fin (r + 1)) :
    d.inputMass (fun i => (K i).val) Q.κ Q.s (fun i =>
      ((Q.ρ ^ (d.degree i + 2) * (Real.sqrt Q.s) ^ (d.degree i + 2) : ℝ) : ℂ)) i ≤ ‖K i‖ := by
  let a := Q.ρ ^ (d.degree i + 2) * Q.s ^ (((d.degree i + 2 : ℕ) : ℝ) / 2 - 2)
  have ha : 0 ≤ a := by dsimp only [a]; positivity [Q.rho_pos, Q.scale_pos]
  unfold JetKernelOneStepColorDatum.inputMass
  rw [jetKernelOneStep_input_engineering _ (d.even i) Q.ρ Q.s Q.rho_pos Q.scale_pos]
  change a * _ ≤ _
  rw [← ENNReal.toReal_ofReal ha, ← ENNReal.toReal_mul]
  change _ ≤ ((K i).val.normAt Q.κ Q.ρ Q.s).toReal
  apply ENNReal.toReal_mono (K i).property.ne
  have hd := (K i).val.maskedDegreeNorm_le Q.κ Q.s (d.degree i)
    (fun α => d.mask i (fun j => α (Fin.cast (d.length i) j)))
  have hterm := ENNReal.le_tsum (f := fun n : ℕ => ENNReal.ofReal (Q.ρ ^ (n + 2) *
      Q.s ^ ((n + 2 : ℝ) / 2 - 2)) * (K i).val.degreeNorm Q.κ Q.s n) (d.degree i)
  exact (mul_le_mul_right hd (ENNReal.ofReal a)).trans (by dsimp only [a]; push_cast; exact hterm)

/-- A single canonical selected datum is a continuous multilinear map
of the incoming kernels in the full pretrim norm at the next scale. The bound
uses only the primitive line and Gram data and the datum's degrees. -/
theorem exists_continuousFullDatum
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (ζ : ℂ) (hζ : ζ ≠ 0) :
    let P := coefficientRgPretrimParameters Q
    ∃ M : ContinuousMultilinearMap ℂ (fun _ : Fin (r + 1) => JetKernelFiniteInputSpace p Q)
        (JetKernelTreeFullSpace p P),
      ∀ K, (M K).val = S.vertexNormalized Q d ζ K := by
  intro P
  let A := jetPropagatorMarkDatumEnvelope (fun i => d.degree i + 2) d.retained
    (fun _ => 1) (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / Q.ρ) (c₁ / cΓ)
  have hA : 0 ≤ A := by
    dsimp only [A, jetPropagatorMarkDatumEnvelope]
    positivity [Q.rho_pos, S.line_pos, S.gram_pos]
  let G := S.vertexNormalized Q d ζ
  have hG (K : Fin (r + 1) → JetKernelFiniteInputSpace p Q) :
      (G K).pretrimNorm Q.κ Q.ρ Q.s ≤ ENNReal.ofReal (A * ∏ i, ‖K i‖) := by
    change (S.vertexNormalized Q d ζ K).pretrimNorm Q.κ Q.ρ Q.s ≤ _
    rw [S.vertexNormalized_apply Q d ζ K]
    refine (jetPropagatorMarkCanonicalEnvelope_pretrim_bound d g Q.κ Q.ρ Q.s c₁ cΓ ζ
      S Q.rho_pos hζ (fun i => (K i).val) (fun i => (K i).property)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have he : jetPropagatorMarkCanonicalEnvelope d (fun i => (K i).val) Q.κ Q.ρ Q.s c₁ cΓ ζ =
        A * ∏ i, d.inputMass (fun i => (K i).val) Q.κ Q.s (fun i =>
          ((Q.ρ ^ (d.degree i + 2) * (Real.sqrt Q.s) ^ (d.degree i + 2) : ℝ) : ℂ)) i := by
      simp [jetPropagatorMarkCanonicalEnvelope, A, jetPropagatorMarkDatumEnvelope]
    exact he.trans_le (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun i _ => by unfold JetKernelOneStepColorDatum.inputMass; positivity)
      (fun i _ => datumInputMass_le_norm Q d K i)) hA)
  have hn (K : Fin (r + 1) → JetKernelFiniteInputSpace p Q) :
      (G K).normAt P.κ P.ρ P.s ≤ ENNReal.ofReal (A * ∏ i, ‖K i‖) := by
    change (G K).normAt (Real.sqrt 2 * Q.κ) Q.ρ (Q.s / 2) ≤ _
    rw [← JetKernel.pretrimNorm_eq_normAt_sqrt_two]
    exact hG K
  let M : MultilinearMap ℂ (fun _ : Fin (r + 1) => JetKernelFiniteInputSpace p Q)
      (JetKernelTreeFullSpace p P) :=
    { toFun := fun K => ⟨G K, (hn K).trans_lt ENNReal.ofReal_lt_top⟩
      map_update_add' := fun K i X Y => Subtype.ext (G.map_update_add K i X Y)
      map_update_smul' := fun K i c X => Subtype.ext (G.map_update_smul K i c X) }
  refine ⟨M.mkContinuous A (fun K => ?_), fun _ => rfl⟩
  change ((G K).normAt P.κ P.ρ P.s).toReal ≤ _
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hn K)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- At fixed covariance, arbitrary differentiable incoming paths pass
through the complete selected datum. The differential replaces one
actual child slot at a time, including slots of equal kernel value. -/
theorem inheritedDatum_hasFDerivAt_signedChildren
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (ζ : ℂ) (hζ : ζ ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : E → Fin (r + 1) → JetKernelFiniteInputSpace p Q)
    (x : E) (dK : E →L[ℂ] (Fin (r + 1) → JetKernelFiniteInputSpace p Q))
    (hK : HasFDerivAt K dK x) :
    let P := coefficientRgPretrimParameters Q
    ∃ (F : E → JetKernelTreeFullSpace p P) (dF : E →L[ℂ] JetKernelTreeFullSpace p P),
      (∀ y, (F y).val = S.vertexNormalized Q d ζ (K y)) ∧
      HasFDerivAt F dF x ∧ ∀ v,
        (dF v).val = ∑ i, S.vertexNormalized Q d ζ (Function.update (K x) i (dK v i)) := by
  classical
  intro P
  obtain ⟨M, hM⟩ := exists_continuousFullDatum Q S d ζ hζ
  refine ⟨fun y => M (K y), (M.linearDeriv (K x)).comp dK, fun y => hM (K y),
    (M.hasFDerivAt (x := K x)).comp x hK, ?_⟩
  intro v
  change (M.linearDeriv (K x) (dK v)).val = _
  rw [ContinuousMultilinearMap.linearDeriv_apply, Submodule.coe_sum]
  exact Finset.sum_congr rfl (fun i _ => hM _)

end TiltedIsing.Impl.RG.Packet3
