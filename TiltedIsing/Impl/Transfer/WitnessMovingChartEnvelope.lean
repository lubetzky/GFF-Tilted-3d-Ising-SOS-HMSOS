-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingTupleBound
public import TiltedIsing.Impl.Transfer.WitnessFirstStepUniformPlanarExterior
import Mathlib.Tactic

/-! # Chart envelope estimates for the moving Gram vectors -/

public section

namespace TiltedIsing.Impl.Transfer

open Classical RG Dimers Lozenge

/-- The common weighted mass for a complete exterior column at any liquid
weight. The factor bounds the three translations of the ordinary exterior
kernel in a boundary column (Step 2 of the proof of Proposition 5.12 [`st:first-balance`]). -/
@[expose] noncomputable def witnessMovingFatExteriorMass (ζ : FirstParametersProfile) : ℝ :=
  3 * Real.exp 1 * (witnessFirstStep_planarExterior_uniform ζ.gevrey ζ.support).choose

theorem witnessMovingFatExteriorMass_pos (ζ : FirstParametersProfile) :
    0 < witnessMovingFatExteriorMass ζ := by
  have h := (witnessFirstStep_planarExterior_uniform ζ.gevrey ζ.support).choose_spec.choose_spec.1
  exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) h

/-- The fat envelope loses an exceptional constant only on the dual
residual slots. All constants in the external cost are uniform in the
weight, the torus, the twist and the chart. -/
theorem witnessMovingFatChartEnvelope_le_of_gram_and_gain
    (ζ : FirstParametersProfile) (c : ℝ) (hc : 0 ≤ c) :
    let C := c * witnessMovingFatExteriorMass ζ
    ∃ c₀ > 0,
      ∀ (D : FirstIntegrationCutoff),
      ∀ Cg u : ℝ, 0 < Cg → 0 < u →
      ∀ d a : ℝ, 0 < d → d ≤ 1/2 → 0 ≤ a → a ≤ 1 → a < c₀ * Real.sqrt d / 2 →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
      (τ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖τ x‖ = 1) →
      ∀ (whiteNorm : HexCoord → ℝ) (blackNorm : CorrectGramBlackForm → ℝ),
      (∀ x, whiteNorm x ≤ Real.sqrt (1 + u^2)) →
      (∀ f, blackNorm f ≤ correctGramBlackBound Cg u f) →
      ∀ (n t : ℕ) (S : SelectedPatchSupport n t) (P η ε : ℝ) (coefficient det : ℂ),
      (Fintype.card S.dual.Residual : ℝ) ≤ η * (2 * n) →
      ‖coefficient‖ ≤ Real.exp (ε * (2 * n)) →
      Real.exp ((P - η) * n) ≤ ‖det‖ →
      witnessMovingChartEnvelope D Γ τ ζ d a c S coefficient det whiteNorm blackNorm ≤
        Real.exp ((-(P - η)/2 + ε + (u^2/2 + C * Real.sqrt d) +
          η * Real.log (1 + Cg/u + C/Real.sqrt d)) * (2 * n)) := by
  let exterior := witnessFirstStep_planarExterior_uniform ζ.gevrey ζ.support
  let M := exterior.choose
  let c₀ := exterior.choose_spec.choose
  obtain ⟨hM, hc₀, hcost⟩ := exterior.choose_spec.choose_spec
  let Ce := witnessMovingFatExteriorMass ζ
  have hCe := witnessMovingFatExteriorMass_pos ζ
  have hMC : M ≤ Ce := by
    change M ≤ (3 * Real.exp 1) * M
    have h := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
    exact le_mul_of_one_le_left hM.le (by linarith)
  dsimp only
  refine ⟨c₀, hc₀, ?_⟩
  intro D Cg u hCg hu d a hd hd₁ ha ha₁ had Γ inst τ hτ whiteNorm blackNorm hwhiteNorm hblackNorm n t S P η ε coefficient det
    hcount hcoeff hdet
  let θ := τ.compAddMonoidHom Γ.subtype
  have hd₂ : 2 * d ≤ 1 := by linarith
  have ha₂ : a ≤ c₀ * Real.sqrt (2 * d) / 2 :=
    had.le.trans (by gcongr; linarith)
  obtain ⟨hwsum, hw⟩ := hcost D.weights (2 * d) (by positivity) hd₂ 0 a ha₂
  have hw' : firstIntegrationExternalWeightedL1 a
      (firstIntegrationExternalKernel D.weights ζ.toFun (2 * d) 0) ≤ M := by
    simpa only [Fin.val_zero, pow_zero, mul_one] using hw
  have hwhite := (torusFirstStep_twistedKernel_weightedNorms Γ θ
    (fun γ => hτ γ.val) a ha _ hwsum).trans (hw'.trans hMC)
  have hblack (n t : ℕ) (S : SelectedPatchSupport n t) (i : Fin n) :
      let col := infraredTwistedPeriodization Γ θ
        (firstBalanceBlackKernel S D.weights ζ.toFun (2 * d) i)
      firstStepTorusWeightedNorm Γ a col ≤ Ce ∧
        (S.IsWhiteInterior i → firstStepTorusWeightedNorm Γ a col ≤ Ce * d) := by
    obtain ⟨hsum, hcol⟩ :=
      firstBalanceBlackKernel_weightedL1_le S D.weights ζ.toFun (2 * d) i a ha hwsum
    refine ⟨(torusFirstStep_twistedKernel_weightedNorms Γ θ (fun γ => hτ γ.val)
      a ha _ hsum).trans (hcol.trans ?_), ?_⟩
    · change _ ≤ (3 * Real.exp 1) * M
      exact mul_le_mul (by gcongr) hw'
        (tsum_nonneg (fun _ => by unfold firstIntegrationSpatialWeight; positivity)) (by positivity)
    · intro hi
      rw [show firstBalanceBlackKernel S D.weights ζ.toFun (2 * d) i =
          firstIntegrationExternalKernel D.weights ζ.toFun (2 * d) 1 from
        funext (firstBalanceBlackKernel_interior S D.weights ζ.gevrey.1
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) ζ.support)
          (2 * d) (by positivity) i hi)]
      obtain ⟨hsum', hinner⟩ := hcost D.weights (2 * d) (by positivity) hd₂ 1 a ha₂
      apply (torusFirstStep_twistedKernel_weightedNorms Γ θ
        (fun γ => hτ γ.val) a ha _ hsum').trans (hinner.trans ?_)
      change M * (2 * d) ^ (1 : ℕ) ≤ (3 * Real.exp 1 * M) * d
      rw [pow_one]
      have he := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
      nlinarith only [mul_nonneg (show 0 ≤ 3 * Real.exp 1 - 2 by linarith) (mul_nonneg hM.le hd.le)]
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
    rw [Real.sq_sqrt hd.le]
  apply firstNode_fat_completed_le_of_costs E _ _ _ _ P η ε u (c * Ce) d
    (1 + Cg/u + c * Ce/Real.sqrt d) coefficient det (mul_nonneg hc hCe.le)
    (by have h := (div_pos hCg hu).le
        have h' : 0 ≤ c * Ce / Real.sqrt d := by positivity
        linarith)
  · intro i
    have hs : 1 ≤ Real.sqrt (1 + u^2) := by
      exact (Real.le_sqrt zero_le_one (by positivity)).2 (by nlinarith [sq_nonneg u])
    exact (add_le_add hwhiteCost (max_le hs (hwhiteNorm _))).trans_eq (by ring)
  · intro i hi
    have hI : S.IsWhiteInterior i := not_not.mp ((hE i).not.mp hi)
    have hg := hblackNorm (firstNodePatchForm S D.weights i)
    rw [firstNodePatchForm, if_pos hI] at hg
    change (blackNorm (.interior (firstBalanceBlackCentre S i))) ≤ 1 at hg
    have hg' : (blackNorm (firstNodePatchForm S D.weights i)) ≤ 1 := by
      simpa [firstNodePatchForm, hI] using hg
    rw [max_eq_left hg']
    linarith [hinterior i hI]
  · intro i hi
    have hI := (hE i).mp hi
    have hg : (blackNorm (firstNodePatchForm S D.weights i)) ≤ Cg/u := by
      have h := hblackNorm (firstNodePatchForm S D.weights i)
      by_cases hp : S.patch i = none <;>
        simpa [firstNodePatchForm, hI, hp, correctGramBlackBound] using h
    have hpad : max 1 (blackNorm (firstNodePatchForm S D.weights i)) ≤ 1 + Cg/u :=
      max_le (by linarith [div_pos hCg hu]) (by linarith)
    linarith [hblackCost i]
  · simpa [E, torusFirstTreesPatchExceptionalSlots_card] using hcount
  · exact hcoeff
  · exact hdet

/-- For identity columns the entire selected-chart payload has a fixed
cost per original slot. This uses the same finite-grid vectors as the
fat charts and covers a singleton free-source edge. -/
theorem witnessMovingOrdinaryChartEnvelope_uniform
    (D : TorusFirstStepCutoff) (Cg u c : ℝ) (hc : 0 ≤ c) :
    ∃ a₀ L : ℝ, 0 < a₀ ∧ 1 ≤ L ∧
    ∀ (a : ℝ), 0 ≤ a → a ≤ a₀ →
      ∀ (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
        (τ : AddChar HexCoord ℂ), (∀ x, ‖τ x‖ = 1) →
      ∀ (whiteNorm : HexCoord → ℝ) (blackNorm : CorrectGramBlackForm → ℝ),
      (∀ x, whiteNorm x ≤ Real.sqrt (1 + u^2)) →
      (∀ f, blackNorm f ≤ correctGramBlackBound Cg u f) →
      ∀ {n t : ℕ} (S : SelectedPatchSupport n t), (∀ j, S.patch j = none) →
        ∀ (coef : ℂ), witnessMovingChartEnvelope D.cutoff Γ τ D.profile D.cutoff.d.1 a c S coef 1 whiteNorm blackNorm ≤
          ‖coef‖ * L ^ (2*n) := by
  obtain ⟨_, a₀, _, ha₀, _, hext, _⟩ := torusFirstStep_twistedKernels_node D
  let d := D.cutoff.d.1
  let f := firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2*d) 0
  let M := firstStepPlanarWeightedNorm a₀ f
  let Mwhite := c * Real.sqrt d * M + max 1 (Real.sqrt (1 + u^2))
  let Mblack := c / Real.sqrt d * M + max 1 (Cg/u)
  let L := max 1 (max Mwhite Mblack)
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨a₀, L, ha₀, hL, ?_⟩
  intro a ha haa Γ inst τ hτ whiteNorm blackNorm hwhiteNorm hblackNorm n t S hS coef
  let θ := τ.compAddMonoidHom Γ.subtype
  let g := infraredTwistedPeriodization Γ θ f
  have hM : firstStepTorusWeightedNorm Γ a g ≤ M := by
    apply le_trans _ (torusFirstStep_twistedKernel_weightedNorms Γ θ (fun γ => hτ γ.val) a₀ ha₀.le f (hext 0))
    unfold firstStepTorusWeightedNorm
    apply Finset.sum_le_sum
    intro q _
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right haa (Real.sqrt_nonneg _))
  have hW' (j : Fin n) :
      max 1 (torusFirstTrees_fatWhiteCost Γ θ D.cutoff.weights D.profile d a c +
        max 1 (whiteNorm (selectedPatchFourierCoord (-S.white j)))) ≤ L := by
    refine max_le hL ?_
    apply le_trans _ ((le_max_left Mwhite Mblack).trans (le_max_right 1 _))
    apply add_le_add _ (max_le_max le_rfl (hwhiteNorm _))
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  have hB' (j : Fin n) :
      max 1 (torusFirstTrees_fatBlackCost Γ θ D.cutoff.weights D.profile d a c S j +
        max 1 (blackNorm (firstNodePatchForm S D.cutoff.weights j))) ≤ L := by
    refine max_le hL ?_
    apply le_trans _ ((le_max_right Mwhite Mblack).trans (le_max_right 1 _))
    have hb := hblackNorm (firstNodePatchForm S D.cutoff.weights j)
    have hb' : (blackNorm (firstNodePatchForm S D.cutoff.weights j)) ≤ Cg/u := by
      have hn : ¬ S.IsWhiteInterior j := fun h => h.1 (hS j)
      simpa only [firstNodePatchForm, if_neg hn, hS j, ite_true, correctGramBlackBound] using hb
    apply add_le_add _ (max_le_max le_rfl hb')
    unfold torusFirstTrees_fatBlackCost
    have hkernel : firstBalanceBlackKernel S D.cutoff.weights D.profile.toFun (2*d) j = f :=
      funext (firstBalanceBlackKernel_complement S D.cutoff.weights D.profile.toFun _ j (hS j))
    rw [hkernel]
    change c * firstStepTorusWeightedNorm Γ a g / Real.sqrt d ≤ c / Real.sqrt d * M
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  unfold witnessMovingChartEnvelope firstNodeCompletedEnvelope
  rw [div_one]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [show 2*n = n+n by omega, pow_add]
  have oneProd {p : Fin n → ℝ} (hp : ∀ j, p j ≤ L) (hp' : ∀ j, 0 ≤ p j) :
      (∏ j, p j) ≤ L ^ n := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin n)))
        (fun j _ => hp' j) (fun j _ => hp j))
  exact mul_le_mul (oneProd hW' (fun _ => le_trans zero_le_one (le_max_left _ _)))
    (oneProd hB' (fun _ => le_trans zero_le_one (le_max_left _ _)))
    (Finset.prod_nonneg fun _ _ => le_trans zero_le_one (le_max_left _ _)) (by positivity)

/-- A smaller spatial exponent and a smaller field-degree weight only
decrease the selected chart envelope. -/
theorem witnessMovingChartEnvelope_mono
    (D : FirstIntegrationCutoff) (ζ : FirstParametersProfile)
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)] (τ : AddChar HexCoord ℂ)
    {n t : ℕ} (S : SelectedPatchSupport n t) (coef det : ℂ) (d : ℝ)
    (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ)
    (a₁ a₂ c₁ c₂ : ℝ) (ha : a₁ ≤ a₂) (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) :
    witnessMovingChartEnvelope D Γ τ ζ d a₁ c₁ S coef det W B ≤
      witnessMovingChartEnvelope D Γ τ ζ d a₂ c₂ S coef det W B := by
  have hn (a : ℝ) (f : (HexCoord ⧸ Γ) → ℂ) : 0 ≤ firstStepTorusWeightedNorm Γ a f :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hm (f : (HexCoord ⧸ Γ) → ℂ) :
      firstStepTorusWeightedNorm Γ a₁ f ≤ firstStepTorusWeightedNorm Γ a₂ f := by
    unfold firstStepTorusWeightedNorm
    apply Finset.sum_le_sum
    intro q _
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _))) (norm_nonneg _)
  have hw : torusFirstTrees_fatWhiteCost Γ (τ.compAddMonoidHom Γ.subtype) D.weights ζ d a₁ c₁ ≤
      torusFirstTrees_fatWhiteCost Γ (τ.compAddMonoidHom Γ.subtype) D.weights ζ d a₂ c₂ := by
    unfold torusFirstTrees_fatWhiteCost
    exact mul_le_mul (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) (hm _) (hn _ _)
      (mul_nonneg (hc₁.trans hc) (Real.sqrt_nonneg _))
  have hb (i : Fin n) :
      torusFirstTrees_fatBlackCost Γ (τ.compAddMonoidHom Γ.subtype) D.weights ζ d a₁ c₁ S i ≤
      torusFirstTrees_fatBlackCost Γ (τ.compAddMonoidHom Γ.subtype) D.weights ζ d a₂ c₂ S i := by
    unfold torusFirstTrees_fatBlackCost
    exact div_le_div_of_nonneg_right (mul_le_mul hc (hm _) (hn _ _) (hc₁.trans hc)) (Real.sqrt_nonneg _)
  unfold witnessMovingChartEnvelope firstNodeCompletedEnvelope
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul
  · exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun _ _ => max_le_max le_rfl (add_le_add hw le_rfl))
  · exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun i _ => max_le_max le_rfl (add_le_add (hb i) le_rfl))
  · exact Finset.prod_nonneg (fun _ _ => by positivity)
  · exact Finset.prod_nonneg (fun _ _ => by positivity)

end TiltedIsing.Impl.Transfer
end
