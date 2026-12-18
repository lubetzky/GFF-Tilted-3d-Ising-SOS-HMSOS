-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticColumn
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingBlock
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRetainedDatumUniform
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOutgoingRemainder
import Mathlib.Tactic

/-! # Uniform outgoing centered remainder of the zero-jet quadratic column -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- The normalized outgoing representative of a zero-jet quadratic
column keeps the signed marked contraction on adapted low tests.
Both contributions to the mass carry `2 / b ^ 2` for any positive
`b`. This permits taking that reserve from the displacement of the
particular column. The sampling constant and the exponent cap are
chosen before the adapted chart (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawCenteredQuadraticRemainder_of_rows_uniform
    {M J : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∃ Csample κ₀ : ℝ, 0 < Csample ∧ 0 < κ₀ ∧
    ∀ {κ : ℝ}, 0 < κ → κ ≤ κ₀ → ∃ Cmoment : ℝ, 0 < Cmoment ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
    ∀ (j : ℕ) {c₁ cΓ C b ρ : ℝ} {g : JetKernelOneStepPairingData D.shell.p},
    let s := infraredScale D.shell j
    ∀ (hs₁ : s ≤ 1) (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hC : 0 ≤ C)
      (hb : 0 < b) (hρ : 0 ≤ ρ)
      {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hRL : R ≤ L * s) (hD : G.HasDisplacementBound R)
      {r : ℕ} (hr : 0 < r) (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
      (k : ℕ) (hn : d.external = 2 * k + 2)
      (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
      (order : Fin 2 ≃ Fin (d.family.words root).length)
      (V : SourceRGRawKernel) (i : SourceRGRawSourceIndex)
      (hi : jetWordOrder i.2.1 = 0) (N : Fin (r + 1) → ℝ) (ζ : ℂ),
    let U := Function.update (fun _ => V) root (sourceRGRawWeightedCoordinateKernel κ ρ s i)
    let a := d.family
    let q := d.pairs
    let n := d.external
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let Y (v : Fin (r + 1)) := {y : Fin (a.words v).length → JetLeg × (ℤ × ℤ) //
      (y (pivot v)).2 = 0}
    CoefficientRgCenteredColorInputs d root pivot κ s b U N →
    (∀ (h : H) (y : (v : Fin (r + 1)) → Y v) (v : {v : Fin (r + 1) // v ≠ root}),
      ∀ (black : Bool) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow (sourceRGRescaledPairing g s) κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) black u
      Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees
      (fun v => Nat.card {f : Fin q ⊕ Fin q //
        Sum.elim a.blackVertex a.whiteVertex f = v}))
    let contracted := count * ((cΓ * s) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) *
      (∏ v ∈ Finset.univ.erase root, N v) * (max C c₁ * s) ^ r))
    let sampled := count * ((cΓ * s) ^ (q - r) * (Csample * (2 / b ^ 2) *
      (∏ v ∈ Finset.univ.erase root, N v) * (c₁ * s) ^ r))
    ∃ raw : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ,
      SourceRGBilinearOutgoingRepresents D j g d root order U raw ∧
      Summable (sourceRGBilinearOutgoingTerm raw ζ κ ρ s k) ∧
      (∑' y, sourceRGBilinearOutgoingTerm raw ζ κ ρ s k y) ≤ (Cmoment * (s / 2)) *
        ((8 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
          (((r + 1).factorial : ℝ)⁻¹ / (∏ v, ((a.words v).length.factorial : ℝ))) *
          (contracted * N root + sampled * N root)) := by
  obtain ⟨Csample, κ₀, hCsample, hκ₀, hStep⟩ := sourceRGMixedBilinear_halfScale_of_rows_uniform hM hJ
  refine ⟨Csample, κ₀, hCsample, hκ₀, ?_⟩
  intro κ hκ hcap
  obtain ⟨Cmoment, hCmoment, hMoment⟩ := sourceRGOutgoingRemainder_le_of_spatialReserve
    (κ := 0) (κa := κ) le_rfl (by simpa only [zero_add] using hκ)
  refine ⟨Cmoment, hCmoment, ?_⟩
  intro D hDM hDJ hCutoff j c₁ cΓ C b ρ g s hs₁ G hC hb hρ R L hR hL hRL hD r hr
    d root k hn pivot order V i hi N ζ U a q n H Y hU hrow count contracted sampled
  have hn₂ : 2 ≤ d.external := by omega
  obtain ⟨raw, hMass, hTest⟩ := hStep D hDM hDJ hCutoff j hs₁ G hC hb hρ hcap hR hL hRL hD hr d root hn₂
    pivot order U N ζ hU hrow
  refine ⟨raw, ?_, ?_⟩
  · unfold SourceRGBilinearOutgoingRepresents
    rw [sourceRGRawPhysicalBilinearWord_eq_mixed_of_zeroJetColumn d root order κ ρ s i hi V]
    exact hTest
  · let K := sourceRGRawNormalize ζ (sourceRGRawSector raw)
    let mass (m : ℕ) (y : (Fin m → JetLeg) × (Fin m → ℤ × ℤ)) :=
      (ρ * Real.sqrt (s / 2)) ^ m * (4 * sourceAnchoredAreaWeight κ s 0 y.2) *
        (s / 2) ^ jetWordOrder y.1 * ‖K m y.1 y.2‖ / (m.factorial : ℝ)
    let B := (8 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
      (((r + 1).factorial : ℝ)⁻¹ / (∏ v, ((a.words v).length.factorial : ℝ))) *
      (contracted * N root + sampled * N root)
    let P (m : ℕ) : Prop := Summable (mass m) ∧ (∑' y, mass m y) ≤ B
    have h' : P (2 * k + 2) := Eq.mp (congrArg P hn) hMass
    obtain ⟨hsum, hle⟩ := hMoment hρ G.scale_pos k
      (fun y => K (2 * k + 2) y.1 y.2) (fun _ => 0) (fun _ hn => (hn rfl).elim)
      (by simpa only [zero_add] using h'.1)
    have hscale : 0 ≤ Cmoment * (s / 2) := by positivity [G.scale_pos]
    simp only [sub_zero, zero_add] at hsum hle
    change Summable (sourceRGBilinearOutgoingTerm raw ζ κ ρ s k) at hsum
    have hle' : (∑' y, sourceRGBilinearOutgoingTerm raw ζ κ ρ s k y) ≤
        (Cmoment * (s / 2)) * ∑' y, mass (2 * k + 2) y := hle
    exact ⟨hsum, hle'.trans (mul_le_mul_of_nonneg_left h'.2 hscale)⟩

end TiltedIsing.Impl.RG
