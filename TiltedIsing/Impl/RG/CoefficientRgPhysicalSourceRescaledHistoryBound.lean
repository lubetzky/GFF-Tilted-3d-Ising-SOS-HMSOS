-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryCounted
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRescaledGramControl
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRescaledParentAxis
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredJetTransport
import Mathlib.Tactic

/-! # Counted centered contraction in the physical jet norm -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- Summing the actual compatible history integrals in rescaled coordinates
uses the dimensionless ordinary and selected parent rows at the original
physical scale. The residual Gram budget keeps a factor `cΓ * s` for each
residual pair. The exact transport into the physical jet norm is
`sourceRGCenteredHistory_withChildJetWeight` (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCenteredRescaledHistories_spatialSum_of_markedMoment
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ C b : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hC : 0 ≤ C) (hb : 0 < b)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (j : Fin (r + 1)) → Fin (a.words j).length)
    (i l : Fin (a.words root).length) (source : ℤ × ℤ) (k : Fin n → ℂ)
    {B R L : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hk : ∀ t, ‖k t‖ ≤ B) (hBL : B ≤ L * s) (hRL : R ≤ L * s)
    (hD : S.HasDisplacementBound R) :
    let g' := sourceRGRescaledPairing g s
    let Y (j : Fin (r + 1)) := {y : Fin (a.words j).length → JetLeg × (ℤ × ℤ) //
      (y (pivot j)).2 = 0}
    let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
    (∀ (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (y : (j : Fin (r + 1)) → Y j) (v : {j : Fin (r + 1) // j ≠ root}),
      ∀ (black : Bool) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow g' κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) black u
      Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    ∀ (K : (j : Fin (r + 1)) → Y j → ℝ) (N : Fin (r + 1) → ℝ),
      let pos (yx : ((j : Fin (r + 1)) → Y j) × X) :=
        ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
          a root pivot).symm yx).val
      let A (j : Fin (r + 1)) (y : Y j) :=
        K j y * jetPositionWeight κ s (fun t => (y.val t).2)
      let M (y : Y root) := K root y *
        jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s
          (Fin.cons source (fun t => (y.val t).2))
      (∀ j y, 0 ≤ K j y) →
      (∀ j, j ≠ root → Summable (A j) ∧ (∑' y, A j y) ≤ N j) →
      Summable M → (∑' y, M y) ≤ N root →
      let F (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (yx : ((j : Fin (r + 1)) → Y j) × X) :=
        let z := pos yx
        let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) ((a.words root).get i)
        let white := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) ((a.words root).get l)
        let az := z ∘ sourceBlackBlock q n
        let dz := z ∘ sourceWhiteBlock q n
        let az' := sourceShellHistoryMoveSite az black source
        let dz' := sourceShellHistoryMoveSite dz white source
        let V : Matrix (Fin q) (Fin q) ℂ := fun f t => g'.value (az f) (dz t)
        let V' : Matrix (Fin q) (Fin q) ℂ := fun f t => g'.value (az' f) (dz' t)
        let phase := Complex.exp (Complex.I * (sourceRGMarkedRetainedAngle z
          ((a.words root).get i) ((a.words root).get l) source k : ℂ))
        jetPositionWeight κ s (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2)) *
          ((s ^ 2) ^ r * ‖phase *
            sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V -
            sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V'‖) *
          ∏ j, K j (yx.1 j)
      Summable (fun yx => ∑ h, F h yx) ∧
        (∑' yx, ∑ h, F h yx) ≤
          (Nat.card (JetKernelOneStepAssignedWickTrees
            (fun v => Nat.card {j : Fin q ⊕ Fin q //
              Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
            ((cΓ * s) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) * (∏ j, N j) *
              (max C c₁ * s) ^ r)) := by
  intro g' Y X hrow K N pos A M hK hA hM hSum F
  obtain ⟨SGram, hGram⟩ := S.exists_rescaledGramControl hR hD
  have h := sourceRGCenteredHistories_spatialSum_of_markedMoment
    S.sourceRescaledTreeRows SGram le_rfl hC hb a root pivot i l source k
      hB hR hL hk hBL hRL hGram hrow K N hK hA hM hSum
  simpa only [mul_one] using h

/-- One exponent and normalization threshold serve the Gram vectors of
the actual matched shell and the selected rows in rescaled jet coordinates.
The constants precede the matched member and the history on this chart
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem matchedBulkFlow_rescaledCenteredShell_of_causal (D : AdaptedInfraredCutoffData) :
    ∃ ε κ c₁ cΓ C : ℝ, 0 < ε ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < C ∧
      ∀ {κFlow ρ K : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρ),
        O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ ε →
        ∀ j,
          let s := infraredScale D.shell j
          let g := sourceRGPairing D O.normalizedShells j
          ∃ S : JetKernelTreeShellControl g κ s c₁ cΓ,
            S.HasDisplacementBound (2 * ‖jetAdaptedMomentumInverse D‖ * s) ∧
              ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
                (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
                (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
                (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
                (v : {v : Fin (r + 1) // v ≠ root}) (black : Bool) (u : ℤ × ℤ),
                let endpoints := jetKernelOneStepParentEndpoints a h root pivot y v
                let row t := sourceRGSelectedAxisRow (sourceRGRescaledPairing g s) κ s (endpoints t) black u
                Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖) := by
  obtain ⟨εG, κG, c₁, cΓ, hεG, hκG, hc₁, hcΓ, hG⟩ :=
    matchedBulkFlow_treeControlWithDisplacement_of_causal D
  obtain ⟨εA, C, c, hεA, hC, hc, hA⟩ := matchedBulkFlow_rescaledParentAxisRow_of_causal D
  let κ := min κG (c / 2)
  have hκ : 0 < κ := lt_min hκG (by positivity)
  refine ⟨min εG εA, κ, c₁, cΓ, C, lt_min hεG hεA, hκ, hc₁, hcΓ, hC, ?_⟩
  intro κFlow ρ K O hflow hnorm hsmall j s g
  obtain ⟨S, hD⟩ := hG O hflow hnorm (hsmall.trans (min_le_left _ _)) j
  refine ⟨S.shrinkSpatialExponent hκ.le (min_le_left _ _),
    S.hasDisplacementBound_shrinkSpatialExponent hκ.le (min_le_left _ _) hD, ?_⟩
  intro r q n a h root pivot y v black u endpoints row
  exact hA O hflow hnorm (hsmall.trans (min_le_right _ _)) j
    (κ := κ) (min_le_right _ _) a h root pivot y v black u

end TiltedIsing.Impl.RG
