-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionRetainedReanchor
public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingMass
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFieldChannel
import Mathlib.Tactic

/-! # Rooted spatial mass of the absolute cutoff correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

/-- Majorize a selected correction history on its complete, field-rooted
configuration. The input child bounds can be absolute outer envelopes.
Only the chosen tree's integrated line factors and the residual Gram
factor appear, and the output factorial cancels the datum normalization. -/
theorem vacuumPlanar_correctionRootedHistory_mass_le_of_childMasses
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Cint Cgram Cpoint : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Cint Cgram Cpoint)
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r+1)) (pivot : (i : Fin (r+1)) → Fin (a.words i).length)
    (pin : Fin n) (hpin : (a.words root).get (pivot root) = sourceRetainedBlock q n pin)
    (owner : Fin m → Fin (r+1)) (typ : Fin m → Fin 3)
    (K : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) → (Fin (a.words i).length → Pt) →
      ({j : Fin m // owner j = i} → CoefficientRgEdge) → ℂ)
    (hK : ∀ i α x v (t : Pt), ‖K i α (fun j => x j + t)
      (fun j => ((v j).1 + selectedPatchFourierCoord t, (v j).2))‖ = ‖K i α x v‖)
    (N : Fin (r+1) → ℝ)
    (hChild : ∀ i,
      let P := {y : Fin (a.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}
      let F (v : P × ({j : Fin m // owner j = i} → Pt)) :=
        let α := Prod.fst ∘ v.1.val
        let x := Prod.snd ∘ v.1.val
        let X := Set.range (rgIntegerDisplacement ∘ x) ∪ Set.range (rgIntegerDisplacement ∘ v.2)
        ‖(s : ℂ)^jetWordOrder α * K i α x
          (fun j => (selectedPatchFourierCoord (v.2 j), typ j.val))‖ *
          Real.exp (κ * Real.sqrt (s * Metric.diam X))
      Summable F ∧ (∑' v, F v) ≤ ((a.words i).length.factorial : ℝ) * N i) :
    let K' (v : Fin m → Pt) (i : Fin (r+1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → Pt) :=
      K i α x (fun j => (selectedPatchFourierCoord (v j.val), typ j.val))
    let row (z : CorrectionCompleteWord q pin m) := correctionRootedHistoryMass a g.value K' κ s pin (z,h)
    Summable row ∧ (∑' z, row z) ≤
      (Cgram * s)^(q - h.1.val.toList.length) *
        (∏ _ : {i : Fin (r+1) // i ≠ root}, Cint * s) * (∏ i, N i) / (s^2)^r := by
  intro K' row
  let U (i : Fin (r+1)) (α : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → Pt)
      (v : {j : Fin m // owner j = i} → CoefficientRgEdge) :=
    (s : ℂ)^jetWordOrder α * K i α x v
  have hU (i) (α) (x) (v) (t : Pt) : ‖U i α (fun j => x j + t)
      (fun j => ((v j).1 + selectedPatchFourierCoord t, (v j).2))‖ = ‖U i α x v‖ := by
    simp only [U, norm_mul, hK]
  let F : ℝ := ∏ i : Fin (r+1), ((a.words i).length.factorial : ℝ)
  have hF : 0 < F := Finset.prod_pos fun _ _ => by positivity
  have hs := G.scale_pos
  have hnorm : ‖jetKernelOneStepDatumNormalization a‖ / (n.factorial : ℝ) = F⁻¹ := by
    simpa only [F, mul_one, norm_one, one_div] using
      jetKernelOneStep_datum_normalization_norm a (1 : ℂ)
  have hOut := jetKernelOneStep_outgoingAllocation_sum_le_of_childMasses G a h root pivot owner typ U hU
    (fun i => ((a.words i).length.factorial : ℝ) * N i) hChild
  rw [hpin] at hOut
  dsimp only at hOut
  let mass (z : CorrectionCompleteWord q pin m) :=
    let v := z.1.val
    let X := Set.range (fun j => rgIntegerDisplacement (v (sourceRetainedBlock q n j)).2) ∪
      Set.range (fun j => rgIntegerDisplacement (z.2 j))
    let C := jetKernelOneStepCovariance (sourceRGRescaledPairing g s).value (fun j => v (Fin.castAdd n j))
    (s^2)^r * Real.exp (κ * Real.sqrt (s * Metric.diam X)) *
      ‖jetKernelOneStepInputProduct a
        (fun i α x => (s : ℂ)^jetWordOrder α * K' z.2 i α x) v *
        renormalizedVertexBBFChannel a C h.1.val h.2.val‖
  have hmass : Summable mass ∧ (∑' z, mass z) ≤
      (Cgram * s)^(q - h.1.val.toList.length) *
        (∏ _ : {i : Fin (r+1) // i ≠ root}, Cint * s) * (F * ∏ i, N i) := by
    rw [← Finset.prod_mul_distrib]
    exact hOut
  let c := (s^2)^r
  have hc : 0 < c := by unfold c; positivity
  have hrow (z) : row z = (F * c)⁻¹ * mass z := by
    unfold row
    rw [correctionRootedHistoryMass_complete]
    dsimp only [mass]
    have hz := sourceRGFieldChannel_norm_eq_rescaled g hs a h z.1.val (K' z.2)
    dsimp only at hz
    rw [hz, norm_mul]
    change _ = (F * c)⁻¹ * (c * _ * (_ * _))
    have hCancel (x : ℝ) : (F * c)⁻¹ * (c * x) = F⁻¹ * x := by
      field_simp [hF.ne', hc.ne']
    rw [mul_assoc c, hCancel, ← hnorm]
    simp only [Function.comp_def, div_eq_mul_inv]
    ring
  rw [show row = fun z => (F * c)⁻¹ * mass z from funext hrow, tsum_mul_left]
  refine ⟨hmass.1.mul_left _, (mul_le_mul_of_nonneg_left hmass.2 (by positivity)).trans_eq ?_⟩
  change (F * c)⁻¹ * _ = _ / c
  field_simp [hF.ne', hc.ne'] <;> ring

end TiltedIsing.Impl.RG.Packet3

