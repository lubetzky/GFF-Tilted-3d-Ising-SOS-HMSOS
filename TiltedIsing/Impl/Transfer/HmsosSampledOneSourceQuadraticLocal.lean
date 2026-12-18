-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticColumn
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMatchedLocalization
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearPosition
import Mathlib.Tactic

/-! # The local readout of a centered quadratic source column -/

public section

namespace TiltedIsing.Impl.RG

open scoped Classical

/-- On a shell with the common displacement and selected-line bounds,
the zero-jet quadratic subtraction has a signed local readout with
the same `2 / b ^ 2` gain for both mixed-color orderings. In particular
`b` is any positive number. Here the norm is taken after summing the
positions of each signed datum (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawCenteredQuadraticLocal_le_of_rows
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s c₁ cΓ C b R L : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    (hC : 0 ≤ C) (hb : 0 < b) (hR : 0 ≤ R) (hL : 0 ≤ L) (hRL : R ≤ L * s)
    (hD : G.HasDisplacementBound R)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (order : Fin 2 ≃ Fin (d.family.words root).length)
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    (V : SourceRGRawKernel) (ρ : ℝ) (i : SourceRGRawSourceIndex)
    (hi : jetWordOrder i.2.1 = 0) (N : Fin (r + 1) → ℝ)
    (label : Fin d.external → Fin 4) :
    let U := Function.update (fun _ => V) root (sourceRGRawWeightedCoordinateKernel κ ρ s i)
    let a := d.family
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let Y (v : Fin (r + 1)) := {y : Fin (a.words v).length → JetLeg × (ℤ × ℤ) //
      (y (pivot v)).2 = 0}
    CoefficientRgCenteredColorInputs d root pivot κ s b U N →
    (∀ (h : H) (y : (v : Fin (r + 1)) → Y v) (v : {v : Fin (r + 1) // v ≠ root}),
      ∀ (black : Bool) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow (sourceRGRescaledPairing g s) κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) black u
      Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    let F := jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external) a g.value
      (Function.update (sourceRGRawMaskedInput a d.mask U) root
        (sourceRGRawPhysicalBilinearWord d root order U))
    let α : Fin d.external → JetLeg := fun t => (label t, JetMultiIndex.zero)
    Summable (F α) ∧
      ‖∑' x, F α x‖ / (d.external.factorial : ℝ) ≤
        2 * (s ^ 2 * sourceRGLocalizedDatumBound d s L c₁ cΓ C b N) := by
  intro U a H Y hU hrow F α
  let rev := (Equiv.swap 0 1).trans order
  let J (e : Fin 2 ≃ Fin (a.words root).length) :=
    jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external) a g.value (sourceRGRawLocalizedBilinearInput d root e U) α
  have hJ (e : Fin 2 ≃ Fin (a.words root).length) :
      Summable (J e) ∧ ‖∑' x, J e x‖ / (d.external.factorial : ℝ) ≤
        s ^ 2 * sourceRGLocalizedDatumBound d s L c₁ cΓ C b N := by
    have hmass := sourceRGCenteredColorMass_le_of_inputs G hC hb d root pivot
      (e 0) (e 1) (0 : Fin d.external → ℂ) le_rfl hR hL
      (fun j => by simp) (mul_nonneg hL G.scale_pos.le) hRL hD U N hU hrow
    refine d.localizedZeroMomentumReadout_of_centeredMass g G hs₁ root e U pivot hb.le hU label ?_
    simpa only [sourceRGLocalizedDatumBound, d.capacity, d.length] using hmass
  have he : (F α) = jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external) a g.value
      (Function.update (sourceRGRawMaskedInput a d.mask U) root
        (sourceRGRawMixedBilinearWord d root order U)) α := by
    dsimp only [F]
    rw [sourceRGRawPhysicalBilinearWord_eq_mixed_of_zeroJetColumn d root order κ ρ s i hi V]
  have hsplit := d.localizedBilinearReadout_split_of_centeredInputs g G hs₁ root order U pivot hb.le hU α
  change Summable _ ∧ (∑' x, _) = (∑' x, J order x) + ∑' x, J rev x at hsplit
  rw [he]
  refine ⟨hsplit.1, ?_⟩
  rw [hsplit.2]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (Nat.cast_nonneg _)).trans ?_
  rw [add_div]
  simpa only [two_mul] using add_le_add (hJ order).2 (hJ rev).2

end TiltedIsing.Impl.RG
