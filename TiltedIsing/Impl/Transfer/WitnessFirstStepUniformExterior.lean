-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesFatChartEnvelope
import Mathlib.Tactic

/-! # Transport of the common exterior bounds to the actual torus charts -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers RG
open scoped BigOperators InnerProductSpace

/-- Common torus exterior costs at the doubled radius, including the
interior black column gain. The input is the weighted part of
`firstIntegrationExternalKernel_bounds_uniform` (Step 1 of the proof of Proposition 5.12 [`st:first-external`]).
The same constants apply to all unit characters and all selected charts
(the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem witnessFirstStep_torusExterior_of_uniformPlanar
    (ζ : FirstParametersProfile) (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (w : LiquidHoneycombWeights)
    (hplanar : ∀ (d : ℝ), 0 < d → d ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ c * Real.sqrt d / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w ζ.toFun d j x‖) ∧
      firstIntegrationExternalWeightedL1 a (firstIntegrationExternalKernel w ζ.toFun d j) ≤ C*d^(j : ℕ)) :
    let M := 3 * Real.exp 1 * C
    ∀ (d a : ℝ), 0 < d → d ≤ 1/2 → 0 ≤ a → a ≤ 1 →
      a ≤ c * Real.sqrt d / 2 →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar Γ ℂ), (∀ γ, ‖τ γ‖ = 1) →
      firstStepTorusWeightedNorm Γ a
        (infraredTwistedPeriodization Γ τ (firstIntegrationExternalKernel w ζ.toFun (2*d) 0)) ≤ M ∧
      ∀ (n t : ℕ) (S : SelectedPatchSupport n t) (i : Fin n),
        let col := infraredTwistedPeriodization Γ τ (firstBalanceBlackKernel S w ζ.toFun (2*d) i)
        firstStepTorusWeightedNorm Γ a col ≤ M ∧
          (S.IsWhiteInterior i → firstStepTorusWeightedNorm Γ a col ≤ M*d) := by
  intro M d a hd hd₁ ha ha₁ hac Γ inst τ hτ
  have hscale : a ≤ c * Real.sqrt (2*d) / 2 := hac.trans (by
    gcongr
    linarith)
  obtain ⟨hwSum, hwMass⟩ := hplanar (2*d) (by positivity) (by linarith) 0 a hscale
  obtain ⟨hiSum, hiMass⟩ := hplanar (2*d) (by positivity) (by linarith) 1 a hscale
  simp only [Fin.val_zero, pow_zero, mul_one] at hwMass
  simp only [Fin.val_one, pow_one] at hiMass
  have hExp : 1 ≤ Real.exp (1 : ℝ) := Real.one_le_exp zero_le_one
  have hM : 2*C ≤ M := by
    change 2*C ≤ 3*Real.exp 1*C
    nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hExp)]
  refine ⟨(torusFirstStep_twistedKernel_weightedNorms Γ τ hτ a ha _ hwSum).trans
    (hwMass.trans (by linarith)), ?_⟩
  intro n t S i col
  obtain ⟨hbSum, hbMass⟩ := firstBalanceBlackKernel_weightedL1_le S w ζ.toFun (2*d) i a ha hwSum
  refine ⟨(torusFirstStep_twistedKernel_weightedNorms Γ τ hτ a ha _ hbSum).trans (hbMass.trans ?_), ?_⟩
  · exact mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ha₁) (by norm_num)) hwMass
      (tsum_nonneg fun _ => by unfold firstIntegrationSpatialWeight; positivity) (by positivity)
  · intro hI
    have hker : firstBalanceBlackKernel S w ζ.toFun (2*d) i =
        firstIntegrationExternalKernel w ζ.toFun (2*d) 1 :=
      funext (firstBalanceBlackKernel_interior S w ζ.gevrey.1
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) ζ.support)
        (2*d) (by positivity) i hI)
    dsimp only [col]
    rw [hker]
    exact (torusFirstStep_twistedKernel_weightedNorms Γ τ hτ a ha _ hiSum).trans
      (hiMass.trans (by
        calc
          C*(2*d) = (2*C)*d := by ring
          _ ≤ M*d := mul_le_mul_of_nonneg_right hM hd.le))

/-- The selected chart estimate with an explicit common exterior constant.
This is the fat envelope argument in the proof of Theorem 5.15 [`thm:torus-first-step`], starting from the
torus exterior costs supplied by `witnessFirstStep_torusExterior_of_uniformPlanar`. -/
theorem witnessFirstStep_fatEnvelope_of_torusExterior
    (D : FirstIntegrationCutoff) (ζ : FirstParametersProfile)
    (d a c Ce Cg u : ℝ) (hd : 0 < d) (hc : 0 ≤ c) (hCe : 0 ≤ Ce)
    (hCg : 0 < Cg) (hu : 0 < u)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ)
    (W : (ℤ × ℤ) → TorusFirstStepCorrectGramSpace Γ τ)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace Γ τ)
    (hgram : TorusFirstStepCorrectGramRepresentation D Γ τ Cg u W B)
    (n t : ℕ) (S : SelectedPatchSupport n t) (P η ε : ℝ) (coefficient det : ℂ)
    (hwhite : firstStepTorusWeightedNorm Γ a
      (infraredTwistedPeriodization Γ (τ.compAddMonoidHom Γ.subtype)
        (firstIntegrationExternalKernel D.weights ζ.toFun (2*d) 0)) ≤ Ce)
    (hblack : ∀ i : Fin n,
      let v := firstStepTorusWeightedNorm Γ a
        (infraredTwistedPeriodization Γ (τ.compAddMonoidHom Γ.subtype)
          (firstBalanceBlackKernel S D.weights ζ.toFun (2*d) i))
      v ≤ Ce ∧ (S.IsWhiteInterior i → v ≤ Ce*d))
    (hcount : (Fintype.card S.dual.Residual : ℝ) ≤ η * (2 * n))
    (hcoeff : ‖coefficient‖ ≤ Real.exp (ε * (2 * n)))
    (hdet : Real.exp ((P - η) * n) ≤ ‖det‖) :
    torusFirstTrees_fatChartEnvelope D Γ τ ζ d a c S coefficient det W B ≤
      Real.exp ((-(P - η)/2 + ε + (u^2/2 + c*Ce*Real.sqrt d) +
        η * Real.log (1 + Cg/u + c*Ce/Real.sqrt d)) * (2 * n)) := by
  let θ := τ.compAddMonoidHom Γ.subtype
  classical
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
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hblack i).1 hc)
      (Real.sqrt_nonneg _)
  have hinterior (i : Fin n) (hi : S.IsWhiteInterior i) :
      torusFirstTrees_fatBlackCost Γ θ D.weights ζ d a c S i ≤ (c * Ce) * Real.sqrt d := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((hblack i).2 hi) hc)
      (Real.sqrt_nonneg _)).trans_eq
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hd)]
    rw [Real.sq_sqrt hd.le]
  apply firstNode_fat_completed_le_of_costs E _ _ _ _ P η ε u (c * Ce) d
    (1 + Cg/u + c * Ce/Real.sqrt d) coefficient det (mul_nonneg hc hCe)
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
    rw [firstNodePatchForm, ite_eq_left hI] at hg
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

/-- Ordinary columns use the same exterior and Gram estimates. The constant
is common once the analytic radius stays in `[d₀, 1]`. -/
theorem witnessFirstStep_ordinaryEnvelope_of_torusExterior
    (D : FirstIntegrationCutoff) (ζ : FirstParametersProfile)
    (d₀ d a c Ce Cg u : ℝ) (hd₀ : 0 < d₀) (hd : d₀ ≤ d) (hd₁ : d ≤ 1)
    (hc : 0 ≤ c) (hCe : 0 ≤ Ce)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ)
    (W : (ℤ × ℤ) → TorusFirstStepCorrectGramSpace Γ τ)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace Γ τ)
    (hgram : TorusFirstStepCorrectGramRepresentation D Γ τ Cg u W B)
    (n t : ℕ) (S : SelectedPatchSupport n t) (hS : ∀ i, S.patch i = none) (coef : ℂ)
    (hwhite : firstStepTorusWeightedNorm Γ a
      (infraredTwistedPeriodization Γ (τ.compAddMonoidHom Γ.subtype)
        (firstIntegrationExternalKernel D.weights ζ.toFun (2*d) 0)) ≤ Ce)
    (hblack : ∀ i : Fin n, firstStepTorusWeightedNorm Γ a
      (infraredTwistedPeriodization Γ (τ.compAddMonoidHom Γ.subtype)
        (firstBalanceBlackKernel S D.weights ζ.toFun (2*d) i)) ≤ Ce) :
    let L := max (c*Ce + max 1 (Real.sqrt (1+u^2))) (c*Ce/Real.sqrt d₀ + max 1 (Cg/u))
    1 ≤ L ∧ torusFirstTrees_fatChartEnvelope D Γ τ ζ d a c S coef 1 W B ≤ ‖coef‖ * L^(2*n) := by
  intro L
  let θ := τ.compAddMonoidHom Γ.subtype
  have hd' : 0 < d := hd₀.trans_le hd
  have hs : Real.sqrt d ≤ 1 := Real.sqrt_le_one.mpr hd₁
  have hL : 1 ≤ L := by
    dsimp [L]
    apply le_trans _ (le_max_left _ _)
    linarith [le_max_left (1:ℝ) (Real.sqrt (1+u^2)), mul_nonneg hc hCe]
  refine ⟨hL, ?_⟩
  have hW (i : Fin n) : max 1 (torusFirstTrees_fatWhiteCost Γ θ D.weights ζ d a c +
      max 1 ‖W (selectedPatchFourierCoord (-S.white i))‖) ≤ L := by
    apply max_le hL
    dsimp [L]
    apply le_trans _ (le_max_left _ _)
    apply add_le_add _ (max_le_max le_rfl (hgram.2.1 _))
    unfold torusFirstTrees_fatWhiteCost
    exact mul_le_mul ((mul_le_mul_of_nonneg_left hs hc).trans_eq (mul_one _))
      hwhite (Finset.sum_nonneg fun _ _ => by positivity) hc
  have hB (i : Fin n) : max 1 (torusFirstTrees_fatBlackCost Γ θ D.weights ζ d a c S i +
      max 1 ‖B (firstNodePatchForm S D.weights i)‖) ≤ L := by
    apply max_le hL
    dsimp [L]
    apply le_trans _ (le_max_right _ _)
    apply add_le_add
    · unfold torusFirstTrees_fatBlackCost
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hblack i) hc)
        (Real.sqrt_nonneg _)).trans (div_le_div_of_nonneg_left (mul_nonneg hc hCe)
          (Real.sqrt_pos.mpr hd₀) (Real.sqrt_le_sqrt hd))
    · apply max_le_max le_rfl
      have hi : ¬ S.IsWhiteInterior i := fun h => h.1 (hS i)
      simpa only [firstNodePatchForm, ite_eq_right hi, hS i, ite_true,
        correctGramBlackBound] using hgram.2.2 (firstNodePatchForm S D.weights i)
  unfold torusFirstTrees_fatChartEnvelope firstNodeCompletedEnvelope
  rw [div_one, show 2*n = n+n by omega, pow_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hp (f : Fin n → ℝ) (hf : ∀ i, f i ≤ L) :
      (∏ i : Fin n, max 1 (f i)) ≤ L^n := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin n)))
        (fun i _ => zero_le_one.trans (le_max_left 1 (f i))) (fun i _ => max_le hL (hf i)))
  exact mul_le_mul (hp _ (fun i => (le_max_right _ _).trans (hW i)))
    (hp _ (fun i => (le_max_right _ _).trans (hB i)))
    (Finset.prod_nonneg fun i _ => zero_le_one.trans (le_max_left _ _)) (by positivity)

end TiltedIsing.Impl.Transfer
