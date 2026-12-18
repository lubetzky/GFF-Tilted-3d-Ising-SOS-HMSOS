-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesFatChartEnvelope
public import TiltedIsing.Impl.RG.TorusFirstTreesThinSpatialBound
import Mathlib.Tactic

/-! # Thin inputs and free sources on ordinary torus columns -/

public section
namespace TiltedIsing.Impl.RG

open Lozenge Dimers

/-- For identity columns the entire selected-chart payload has a fixed
cost per original slot. This uses the same finite-grid vectors as the
fat charts and covers a singleton free-source edge. -/
theorem torusFirstTrees_ordinaryChartEnvelope_uniform
    (D : TorusFirstStepCutoff) (Cg u c : ℝ) (hc : 0 ≤ c) :
    ∃ a₀ L : ℝ, 0 < a₀ ∧ 1 ≤ L ∧
    ∀ (a : ℝ), 0 ≤ a → a ≤ a₀ →
      ∀ (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
        (τ : AddChar HexCoord ℂ), (∀ x, ‖τ x‖ = 1) →
      ∀ W B, TorusFirstStepCorrectGramRepresentation D.cutoff Γ τ Cg u W B →
      ∀ {n t : ℕ} (S : SelectedPatchSupport n t), (∀ j, S.patch j = none) →
        ∀ (coef : ℂ), torusFirstTrees_fatChartEnvelope D.cutoff Γ τ D.profile D.cutoff.d.1 a c S coef 1 W B ≤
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
  intro a ha haa Γ inst τ hτ W B hgram n t S hS coef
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
        max 1 ‖W (selectedPatchFourierCoord (-S.white j))‖) ≤ L := by
    refine max_le hL ?_
    apply le_trans _ ((le_max_left Mwhite Mblack).trans (le_max_right 1 _))
    apply add_le_add _ (max_le_max le_rfl (hgram.2.1 _))
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  have hB' (j : Fin n) :
      max 1 (torusFirstTrees_fatBlackCost Γ θ D.cutoff.weights D.profile d a c S j +
        max 1 ‖B (firstNodePatchForm S D.cutoff.weights j)‖) ≤ L := by
    refine max_le hL ?_
    apply le_trans _ ((le_max_right Mwhite Mblack).trans (le_max_right 1 _))
    have hb := hgram.2.2 (firstNodePatchForm S D.cutoff.weights j)
    have hb' : ‖B (firstNodePatchForm S D.cutoff.weights j)‖ ≤ Cg/u := by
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
  unfold torusFirstTrees_fatChartEnvelope firstNodeCompletedEnvelope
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

/-- A free-source edge uses a one-dimer chart with the exact original
quotient support. Its edge label is retained on short tori. -/
@[expose] noncomputable def torusFirstTreesFreeSourcePattern {T : RGTorusShape}
    (e : RGTorusEdgeOrbit T) : RGTorusPattern T := by
  classical
  refine ⟨{e}, Finset.singleton_nonempty _, ?_, ?_⟩
  · intro f hf g hg hfg
    simp only [Finset.mem_singleton] at hf hg
    exact (hfg (hf.trans hg.symm)).elim
  · let Γ := rgPeriodLattice T.basis
    let b := e.1.val
    let w := rgTorusEdgeWhiteEndpoint e
    let S : Set (QuotientHexVertex Γ) := {b,w}
    have hb : b ∈ S := Set.mem_insert _ _
    have hw : w ∈ S := Set.mem_insert_of_mem _ (Set.mem_singleton _)
    let B : S := ⟨b,hb⟩
    let W : S := ⟨w,hw⟩
    change ((quotientHoneycomb Γ).induce (rgTorusEdgeFamilySupport {e} : Set _)).Connected
    have hS : (rgTorusEdgeFamilySupport {e} : Set (QuotientHexVertex Γ)) = S := by
      ext x
      simp [rgTorusEdgeFamilySupport, rgTorusEdgeOrbitSupport, S, b, w]
    rw [hS]
    have hBW : ((quotientHoneycomb Γ).induce S).Adj B W := ⟨e.2,rfl⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨B, ?_⟩
    intro x
    have casesSite (x : S) : x = B ∨ x = W := by
      rcases x.property with hx | hx
      · exact Or.inl (Subtype.ext hx)
      · exact Or.inr (Subtype.ext hx)
    rcases casesSite x with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact hBW.reachable

@[simp] theorem torusFirstTrees_freeSourcePattern_support {T : RGTorusShape}
    (e : RGTorusEdgeOrbit T) :
    rgTorusPatternSupport (torusFirstTreesFreeSourcePattern e) = rgTorusEdgeOrbitSupport e := by
  change rgTorusEdgeFamilySupport {e} = _
  simp [rgTorusEdgeFamilySupport]

@[simp] theorem torusFirstTrees_freeSourcePattern_size {T : RGTorusShape}
    (e : RGTorusEdgeOrbit T) :
    rgTorusPatternSize (torusFirstTreesFreeSourcePattern e) = 1 := by
  change ({e} : Finset _).card = 1
  simp

/-- A smaller spatial exponent and a smaller field-degree weight only
decrease the selected chart envelope. -/
theorem torusFirstTrees_fatChartEnvelope_mono
    (D : FirstIntegrationCutoff) (ζ : FirstParametersProfile)
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)] (τ : AddChar HexCoord ℂ)
    {n t : ℕ} (S : SelectedPatchSupport n t) (coef det : ℂ) (d : ℝ)
    (W : HexCoord → TorusFirstStepCorrectGramSpace Γ τ)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace Γ τ)
    (a₁ a₂ c₁ c₂ : ℝ) (ha : a₁ ≤ a₂) (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) :
    torusFirstTrees_fatChartEnvelope D Γ τ ζ d a₁ c₁ S coef det W B ≤
      torusFirstTrees_fatChartEnvelope D Γ τ ζ d a₂ c₂ S coef det W B := by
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
  unfold torusFirstTrees_fatChartEnvelope firstNodeCompletedEnvelope
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul
  · exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun _ _ => max_le_max le_rfl (add_le_add hw le_rfl))
  · exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun i _ => max_le_max le_rfl (add_le_add (hb i) le_rfl))
  · exact Finset.prod_nonneg (fun _ _ => by positivity)
  · exact Finset.prod_nonneg (fun _ _ => by positivity)

end TiltedIsing.Impl.RG
