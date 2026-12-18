-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesFatGridGram
public import TiltedIsing.Impl.RG.TorusFirstTreesFatExternalCosts
public import TiltedIsing.Impl.RG.FirstNodeActual
import Mathlib.Tactic

/-! # The positive envelope of a transformed torus fat node

The covariance here is the actual selected column of the fast grid
covariance. Its full stencil uses the interior vector. The two external
costs are the weighted torus kernels in the patch chart, with the
cancelling black and white powers of the cutoff. See Step 3 of the proof of Proposition 5.12 [`st:first-node`]; the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

public section
namespace TiltedIsing.Impl.RG

open Classical Lozenge Dimers
open scoped BigOperators InnerProductSpace

/-- The actual patch covariance column in the torus grid chart is
represented by its interior, complement or restricted Gram form. -/
theorem torusFirstTrees_fatGridPatchForm_covariance
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ)
    {n t : ℕ} (S : SelectedPatchSupport n t) (i : Fin n) (y : ℤ × ℤ) :
    torusFirstStepCorrectGramCovariance D Γ τ (firstNodePatchForm S D.weights i) y =
      ∑ j, selectedPatchMatrix S D.weights j i *
        torusFirstStepFastGridCovariance D Γ τ (selectedPatchFourierCoord (-S.black j)) y := by
  have hn (x : HexCoord) (r : Fin 3) :
      selectedPatchFourierCoord (honeycombNeighborCoord x r) =
        fatPatternSymbolNeighbor (selectedPatchFourierCoord x) r.rev := by
    fin_cases r <;> simp [selectedPatchFourierCoord, honeycombNeighborCoord,
      fatPatternSymbolNeighbor, Fin.rev] <;> try abel
  have hw (x : HexCoord) (r : Fin 3) :
      planeEdgeWeight D.weights x (honeycombNeighborCoord x r) =
        fatPatternSymbolWeight D.weights r.rev := by
    rw [planeEdgeWeight_neighbor]
    fin_cases r <;> simp [fatPatternSymbolWeight, Fin.rev]
  by_cases hi : S.IsWhiteInterior i
  · have hip : S.patch i ≠ none := hi.1
    rw [firstNodePatchForm, if_pos hi, torusFirstStepCorrectGramCovariance,
      firstIntegrationPatch_column_action S D.weights i
        (fun z => torusFirstStepFastGridCovariance D Γ τ (selectedPatchFourierCoord z) y) hi.1]
    simp_rw [ite_eq_left (hi.2 _), hn, hw]
    rw [firstBalanceBlackCentre, if_neg hip, ← torusFirstTrees_fastGrid_fullStencil_eq_interior]
    norm_num [Fin.sum_univ_three, Fin.rev, SelectedPatchSupport.dual]
    abel
  by_cases hp : S.patch i = none
  · rw [firstNodePatchForm, if_neg hi, if_pos hp, torusFirstStepCorrectGramCovariance,
      firstIntegrationPatch_column_complement S D.weights i _ hp]
    simp [firstBalanceBlackCentre, hp]
  rw [firstNodePatchForm, if_neg hi, if_neg hp, torusFirstStepCorrectGramCovariance,
    firstIntegrationPatch_column_action S D.weights i
      (fun z => torusFirstStepFastGridCovariance D Γ τ (selectedPatchFourierCoord z) y) hp]
  simp_rw [hn]
  simp only [firstNodePatchCoefficient, firstBalanceBlackCentre, hp, ite_false,
    selectedPatchDirections, Finset.mem_filter, Finset.mem_univ, true_and, ite_mul, zero_mul]
  norm_num [Fin.sum_univ_three, Fin.rev, SelectedPatchSupport.dual]
  abel

/-- Balanced white external cost in a torus chart, including the field
degree weight. -/
@[expose] noncomputable def torusFirstTrees_fatWhiteCost
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (θ : AddChar Γ ℂ) (w : LiquidHoneycombWeights) (ζ : FirstParametersProfile)
    (d a c : ℝ) : ℝ :=
  c * Real.sqrt d * firstStepTorusWeightedNorm Γ a
    (infraredTwistedPeriodization Γ θ (firstIntegrationExternalKernel w ζ.toFun (2 * d) 0))

/-- Balanced black external cost of the selected column in a torus
chart, including the field degree weight. -/
@[expose] noncomputable def torusFirstTrees_fatBlackCost
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (θ : AddChar Γ ℂ) (w : LiquidHoneycombWeights) (ζ : FirstParametersProfile)
    (d a c : ℝ) {n t : ℕ} (S : SelectedPatchSupport n t) (i : Fin n) : ℝ :=
  (c * firstStepTorusWeightedNorm Γ a
    (infraredTwistedPeriodization Γ θ (firstBalanceBlackKernel S w ζ.toFun (2 * d) i))) /
      Real.sqrt d

/-- The completed positive payload of all occurrence choices in the fat
chart. The determinant and external costs use the actual column. The
Gram vectors are those of the indicated shifted finite grid. Pad the fast
cost before adding the external cost, as in the selected-column tree
comparison where a tree endpoint can be removed from a fast product. -/
@[expose] noncomputable def torusFirstTrees_fatChartEnvelope
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ)
    (ζ : FirstParametersProfile) (d a c : ℝ)
    {n t : ℕ} (S : SelectedPatchSupport n t) (coefficient det : ℂ)
    (W : (ℤ × ℤ) → TorusFirstStepCorrectGramSpace Γ τ)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace Γ τ) : ℝ :=
  ‖coefficient / det‖ * firstNodeCompletedEnvelope
    (fun _ => torusFirstTrees_fatWhiteCost Γ
      (τ.compAddMonoidHom Γ.subtype) D.weights ζ d a c)
    (fun i => max 1 ‖W (selectedPatchFourierCoord (-S.white i))‖)
    (torusFirstTrees_fatBlackCost Γ (τ.compAddMonoidHom Γ.subtype) D.weights ζ d a c S)
    (fun i => max 1 ‖B (firstNodePatchForm S D.weights i)‖)

/-- The fat envelope loses an exceptional constant only on the dual
residual slots. All constants in the external cost are uniform in the
torus, the twist and the chart. -/
theorem torusFirstTrees_fatChartEnvelope_le_of_gram_and_gain
    (w : LiquidHoneycombWeights) (ζ : FirstParametersProfile) (c : ℝ) (hc : 0 ≤ c) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 0 < c₀ ∧
      ∀ (D : FirstIntegrationCutoff), D.weights = w →
      ∀ Cg u : ℝ, 0 < Cg → 0 < u →
      ∀ d a : ℝ, 0 < d → d ≤ 1/2 → 0 ≤ a → a ≤ 1 → a < c₀ * Real.sqrt d / 2 →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
      (τ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖τ x‖ = 1) →
      ∀ W B, TorusFirstStepCorrectGramRepresentation D Γ τ Cg u W B →
      ∀ (n t : ℕ) (S : SelectedPatchSupport n t) (P η ε : ℝ) (coefficient det : ℂ),
      (Fintype.card S.dual.Residual : ℝ) ≤ η * (2 * n) →
      ‖coefficient‖ ≤ Real.exp (ε * (2 * n)) →
      Real.exp ((P - η) * n) ≤ ‖det‖ →
      torusFirstTrees_fatChartEnvelope D Γ τ ζ d a c S coefficient det W B ≤
        Real.exp ((-(P - η)/2 + ε + (u^2/2 + C * Real.sqrt d) +
          η * Real.log (1 + Cg/u + C/Real.sqrt d)) * (2 * n)) := by
  obtain ⟨Ce, c₀, hCe, hc₀, hcost⟩ := torusFirstTrees_fatExternalChartCosts w ζ
  refine ⟨c * Ce, c₀, mul_nonneg hc hCe.le, hc₀, ?_⟩
  intro D hDw Cg u hCg hu d a hd hd₁ ha ha₁ had Γ inst τ hτ W B hgram n t S P η ε coefficient det
    hcount hcoeff hdet
  subst w
  let θ := τ.compAddMonoidHom Γ.subtype
  obtain ⟨hwhite, hblack⟩ := hcost d a hd hd₁ ha ha₁ had Γ θ (fun γ => hτ γ.val)
  let E := torusFirstTreesPatchExceptionalSlots S (Equiv.refl (Fin n))
  have hE (i : Fin n) : i ∈ E ↔ ¬ S.IsWhiteInterior i := by
    change i ∈ Finset.univ.filter (fun j => ¬ S.IsWhiteInterior j) ↔ _
    rw [Finset.mem_filter]
    simp
  have hwhiteCost : torusFirstTrees_fatWhiteCost Γ θ D.weights ζ d a c ≤
      (c * Ce) * Real.sqrt d := by
    unfold torusFirstTrees_fatWhiteCost
    calc
      _ ≤ (c * Real.sqrt d) * Ce :=
        mul_le_mul_of_nonneg_left hwhite (mul_nonneg hc (Real.sqrt_nonneg _))
      _ = _ := by ring
  have hblackCost (i : Fin n) : torusFirstTrees_fatBlackCost Γ θ D.weights ζ d a c S i ≤
      (c * Ce) / Real.sqrt d :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hblack n t S i).1 hc)
      (Real.sqrt_nonneg _)
  have hinterior (i : Fin n) (hi : S.IsWhiteInterior i) :
      torusFirstTrees_fatBlackCost Γ θ D.weights ζ d a c S i ≤ (c * Ce) * Real.sqrt d := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((hblack n t S i).2 hi) hc)
      (Real.sqrt_nonneg _)).trans_eq
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hd)]
    nlinarith [Real.sq_sqrt hd.le]
  apply firstNode_fat_completed_le_of_costs E _ _ _ _ P η ε u (c * Ce) d
    (1 + Cg/u + c * Ce/Real.sqrt d) coefficient det (mul_nonneg hc hCe.le)
    (by have h := (div_pos hCg hu).le
        have h' : 0 ≤ c * Ce / Real.sqrt d := by positivity
        linarith)
  · intro i
    have hs : 1 ≤ Real.sqrt (1 + u^2) := by
      exact (Real.le_sqrt zero_le_one (by positivity)).2 (by nlinarith [sq_nonneg u])
    exact (add_le_add hwhiteCost (max_le hs (hgram.2.1 _))).trans_eq (by ring)
  · intro i hi
    have hI : S.IsWhiteInterior i := not_not.mp ((hE i).not.mp hi)
    have hg := hgram.2.2 (firstNodePatchForm S D.weights i)
    rw [firstNodePatchForm, if_pos hI] at hg
    change ‖B (.interior (firstBalanceBlackCentre S i))‖ ≤ 1 at hg
    have hg' : ‖B (firstNodePatchForm S D.weights i)‖ ≤ 1 := by
      simpa [firstNodePatchForm, hI] using hg
    rw [max_eq_left hg']
    linarith [hinterior i hI]
  · intro i hi
    have hI := (hE i).mp hi
    have hg : ‖B (firstNodePatchForm S D.weights i)‖ ≤ Cg/u := by
      have h := hgram.2.2 (firstNodePatchForm S D.weights i)
      by_cases hp : S.patch i = none <;>
        simpa [firstNodePatchForm, hI, hp, correctGramBlackBound] using h
    have hpad : max 1 ‖B (firstNodePatchForm S D.weights i)‖ ≤ 1 + Cg/u :=
      max_le (by linarith [div_pos hCg hu]) (by linarith)
    linarith [hblackCost i]
  · simpa [E, torusFirstTreesPatchExceptionalSlots_card] using hcount
  · exact hcoeff
  · exact hdet

end TiltedIsing.Impl.RG
