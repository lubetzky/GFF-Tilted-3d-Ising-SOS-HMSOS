-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredColor
import Mathlib.Tactic

/-! # Spatial mass of a centered canonical color term -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The positive unpinned mass of one signed centered occurrence term of
a canonical color datum. The child mask is the same mask used by
`sourceRGRawColorContraction`. The output norm divides by the external
factorial, so the datum normalization leaves the input factorials
(eq. (5.13) [`eq:infrared-endpoint-norm`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] noncomputable def sourceRGCenteredColorMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (κ s : ℝ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (i l : Fin (d.family.words root).length) (k : Fin d.external → ℂ)
    (K : Fin (r + 1) → SourceRGRawKernel)
    (z : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) : ℝ :=
  let a := d.family
  let j := jetWordOrder (fun f => (z (sourceRetainedBlock d.pairs d.external f)).1)
  sourceAnchoredAreaWeight κ s 0 (fun f => (z (sourceRetainedBlock d.pairs d.external f)).2) *
    s ^ j *
    (‖jetKernelOneStepDatumNormalization (q := d.pairs) (n := d.external) a *
      (sourceRGCenteredVertexCumulant (q := d.pairs) (n := d.external) g a z ((a.words root).get i) ((a.words root).get l) 0 k *
        jetKernelOneStepInputProduct a (sourceRGRawMaskedInput a d.mask K) z)‖ /
      (d.external.factorial : ℝ))

/-- The ordinary and marked child masses needed to sum one canonical
color datum. The ordinary children are translation invariant in modulus.
All masses use the input jets at scale `s`; the marked one is unpinned and
uses an enlarged source-centered spatial weight (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
structure CoefficientRgCenteredColorInputs {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (pivot : (j : Fin (r + 1)) → Fin (d.family.words j).length)
    (κ s b : ℝ) (K : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ) : Prop where
  ordinaryTranslation : ∀ j, j ≠ root → ∀ α x t,
    ‖K j (d.family.words j).length α (fun f => x f + t)‖ =
      ‖K j (d.family.words j).length α x‖
  ordinaryMass : ∀ j, j ≠ root →
    let Y := {y : Fin (d.family.words j).length → JetLeg × (ℤ × ℤ) // (y (pivot j)).2 = 0}
    let mass (y : Y) :=
      (s ^ 2)⁻¹ *
        ‖(s : ℂ) ^ jetWordOrder (fun f => (y.val f).1) *
          sourceRGRawMaskedInput d.family d.mask K j
            (fun f => (y.val f).1) (fun f => (y.val f).2)‖ *
        jetPositionWeight κ s (fun f => (y.val f).2)
    Summable mass ∧ (∑' y, mass y) ≤ N j
  markedMass :
    let mass (y : Fin (d.family.words root).length → JetLeg × (ℤ × ℤ)) :=
      jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s
        (Fin.cons 0 (fun f => (y f).2)) *
      ((s ^ 2)⁻¹ *
        ‖(s : ℂ) ^ jetWordOrder (fun f => (y f).1) *
          sourceRGRawMaskedInput d.family d.mask K root
            (fun f => (y f).1) (fun f => (y f).2)‖)
    Summable mass ∧ (∑' y, mass y) ≤ N root

/-- The weighted centered color term is absolutely summable, with the
count of assigned Wick trees and the degree factors of the original
datum. Each ordinary child retains its own mass. This is a bound before
summing marks, colors and branching degrees (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCenteredColorMass_le_of_inputs
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ C b : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hC : 0 ≤ C) (hb : 0 < b)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (root : Fin (r + 1)) (pivot : (j : Fin (r + 1)) → Fin (d.family.words j).length)
    (i l : Fin (d.family.words root).length) (k : Fin d.external → ℂ)
    {B R L : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hk : ∀ t, ‖k t‖ ≤ B) (hBL : B ≤ L * s) (hRL : R ≤ L * s)
    (hD : S.HasDisplacementBound R)
    (K : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ)
    (hInputs : CoefficientRgCenteredColorInputs d root pivot κ s b K N) :
    let a := d.family
    let q := d.pairs
    let Y j := {y : Fin (a.words j).length → JetLeg × (ℤ × ℤ) // (y (pivot j)).2 = 0}
    (∀ (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (y : (j : Fin (r + 1)) → Y j) (v : {j : Fin (r + 1) // j ≠ root}),
      ∀ (black : Bool) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow (sourceRGRescaledPairing g s) κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) black u
      Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    let F := sourceRGCenteredColorMass g κ s d root i l k K
    Summable F ∧ (∑' z, F z) ≤
      (renormalizedExternalExtractionCost d.external *
        ((Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
          ((cΓ * s) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) *
            (∏ j, N j) * (max C c₁ * s) ^ r)))) /
        ∏ j, ((a.words j).length.factorial : ℝ) := by
  classical
  intro a q Y hrow F
  let J := sourceRGRawMaskedInput a d.mask K
  let J' (j : Fin (r + 1)) (α : Fin (a.words j).length → JetLeg)
      (x : Fin (a.words j).length → ℤ × ℤ) :=
    (s : ℂ) ^ jetWordOrder α * J j α x
  have hJ (j : Fin (r + 1)) (hj : j ≠ root) :
      ∀ α x t, ‖J' j α (fun f => x f + t)‖ = ‖J' j α x‖ := by
    intro α x t
    by_cases h : d.mask j α
    · simpa only [J', J, sourceRGRawMaskedInput, ite_eq_left h, norm_mul] using
        congrArg (‖(s : ℂ) ^ jetWordOrder α‖ * ·) (hInputs.ordinaryTranslation j hj α x t)
    · simp [J', J, sourceRGRawMaskedInput, h]
  have heven (j : Fin (r + 1)) : Even (a.words j).length :=
    (d.length j).symm ▸ d.even j
  obtain ⟨hsum, hbound⟩ := sourceRGCenteredDatum_sourceAnchored_spatialSum_of_markedMoment
    S hC hb a heven root pivot i l k hB hR hL hk hBL hRL hD J' hJ N
    hrow hInputs.ordinaryMass hInputs.markedMass
  let P := ∏ j, ((a.words j).length.factorial : ℝ)
  let G (z : Fin (q + q + d.external) → JetLeg × (ℤ × ℤ)) :=
    sourceAnchoredAreaWeight κ s 0 (fun f => (z (sourceRetainedBlock q d.external f)).2) *
      ‖sourceRGCenteredVertexCumulant (q := q) (n := d.external) (sourceRGRescaledPairing g s) a z
        ((a.words root).get i) ((a.words root).get l) 0 k‖ *
      ‖jetKernelOneStepInputProduct a J' z‖
  change Summable G at hsum
  change (∑' z, G z) ≤ _ at hbound
  have hG (z : Fin (q + q + d.external) → JetLeg × (ℤ × ℤ)) : F z = G z / P := by
    let Q := sourceRGCenteredVertexCumulant (q := q) (n := d.external) g a z
      ((a.words root).get i) ((a.words root).get l) 0 k * jetKernelOneStepInputProduct a J z
    let w := sourceAnchoredAreaWeight κ s 0 (fun f => (z (sourceRetainedBlock q d.external f)).2)
    let j := jetWordOrder (fun f => (z (sourceRetainedBlock q d.external f)).1)
    change w * s ^ j * (‖jetKernelOneStepDatumNormalization (q := q) (n := d.external) a *
      Q‖ / (d.external.factorial : ℝ)) = _
    have hfac := jetKernelOneStep_datum_normalization_norm (q := q) (n := d.external) a Q
    refine (congrArg (fun v : ℝ => w * s ^ j * v) hfac).trans ?_
    let V := sourceRGCenteredVertexCumulant (q := q) (n := d.external)
      (sourceRGRescaledPairing g s) a z ((a.words root).get i) ((a.words root).get l) 0 k
    let U := jetKernelOneStepInputProduct a J' z
    have htransport : V * U = (s : ℂ) ^ j * Q :=
      sourceRGCenteredDatum_jetTransport g S.scale_pos (q := q) (n := d.external)
        a heven J z ((a.words root).get i) ((a.words root).get l) 0 k
    have hnorm : ‖V‖ * ‖U‖ = s ^ j * ‖Q‖ := calc
      _ = ‖V * U‖ := (norm_mul _ _).symm
      _ = ‖(s : ℂ) ^ j * Q‖ := congrArg norm htransport
      _ = _ := by rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos S.scale_pos]
    change w * s ^ j * (‖Q‖ / P) = (w * ‖V‖ * ‖U‖) / P
    calc
      _ = w * (s ^ j * ‖Q‖) / P := by ring
      _ = _ := by rw [← hnorm]; ring
  exact ⟨(hsum.div_const P).congr (fun z => (hG z).symm), by
    rw [tsum_congr hG, tsum_div_const]
    exact div_le_div_of_nonneg_right hbound (by unfold P; positivity)⟩

end TiltedIsing.Impl.RG
