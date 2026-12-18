-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchChannel
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredFactors

import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveGluing
import Mathlib.Tactic

/-! # Parent-position summation for an inherited ordinary branch -/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5CenteredAddress

/-- Insert one complete center placement into a fixed ordinary address.
The color datum, tree, history, components and selected child stay fixed. -/
noncomputable def ordinaryInheritedAt {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent) (i : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Pt) : Item5CenteredAddress a [] :=
  ⟨fun k => k.elim0, h, z ∘ Fin.castAdd n, fun k _ => c k, .inl i⟩

end Item5CenteredAddress

/-- Spend the spatial reserve of the current branch on the actual
Wick lines. The children's own connecting reserve is in their
relative rows. The determinant is measured only after its signed
sine displacements have been summed. -/
theorem item5_ordinaryInheritedBranch_spatial_le {D : KernelChart}
    {r q n j : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent) (i : Fin (r + 1))
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (k : Fin (r + 1)) → (Fin (a.words k).length → JetLeg) → Prop)
    {g : JetKernelOneStepPairingData D.p} {κ τ s c₁ cΓ M : ℝ}
    (S : SineBranchShellControl g (κ + τ) s c₁ cΓ M) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (α : Fin (q + q + n) → JetLeg) (root : Fin (r + 1))
    (pivot : (k : Fin (r + 1)) → Fin (a.words k).length)
    (A : (k : Fin (r + 1)) → {y : Fin (a.words k).length → JetLeg × Pt //
      (y (pivot k)).2 = 0} → ℝ) (hA : ∀ k y, 0 ≤ A k y) (hAs : ∀ k, Summable (A k)) :
    let Y := JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot
    let X := {x : Fin (r + 1) → Pt // x root = 0}
    let B (k : Fin q) := Fin.castAdd n (Fin.castAdd q k)
    let W (k : Fin q) := Fin.castAdd n (Fin.natAdd q k)
    let L k := (item5CenteredChild a mask ((Item5CenteredState.localState D).component H Γ []
      (c k)) k (fun k => (α k, 0))).1
    let β := wickSineAxis L ∘ B
    let γ := wickSineAxis L ∘ W
    let lc k := item5CenteredLegCost S.radius s (β k) (α (B k))
    let rc k := item5CenteredLegCost S.radius s (γ k) (α (W k))
    let branch : Y × X → ℝ := fun (y, x) =>
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y, x)).val
      let addr := Item5CenteredAddress.ordinaryInheritedAt h c i z
      if Prod.fst ∘ z = α then
        (∏ k, A k (y k)) *
          (‖addr.wickFactor (D := D) H H' Γ Γ' mask g.value g.value
            (Prod.fst ∘ z ∘ Fin.natAdd (q + q)) (Prod.snd ∘ z ∘ Fin.natAdd (q + q))‖ *
            ∏ k, Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
              (wickLineSites h.2.val (Prod.snd ∘ z) k).1
              (wickLineSites h.2.val (Prod.snd ∘ z) k).2))
      else 0
    Summable branch ∧ (∑' v, branch v) ≤
      ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
      (((cΓ * s) ^ (q - r) *
        ((∏ k, lc (contractionResidualBlack h.2.val k)) *
          ∏ k, rc (contractionResidualWhite h.2.val k))) *
        (∏ k, ∑' y, A k y) *
        ∏ k : Fin h.1.val.toList.length,
          (c₁ / s) * lc (jetKernelOneStepHistoryBlackEmbedding h.2.val k) *
            rc (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)) := by
  intro Y X B W L β γ lc rc branch
  let N k := ∑' y, A k y
  let cost (k d : Fin q) := (c₁ / s) * lc k * rc d
  have hs := S.shell.scale_pos
  have h₁ := S.shell.line_pos
  have hR := S.radius_nonneg
  have hcost (k d : Fin q) : 0 ≤ cost k d := by
    have haxis (a : Option (Fin 2)) : 0 ≤ a.elim (1 : ℝ) (fun _ => S.radius) := by
      cases a <;> simp [hR]
    exact mul_nonneg (mul_nonneg (div_nonneg h₁.le hs.le)
      (mul_nonneg (haxis _) (pow_nonneg hs.le _))) (mul_nonneg (haxis _) (pow_nonneg hs.le _))
  obtain ⟨hconv, hsum⟩ := wickHistory_sineSpatialMass_le_of_rows S.shell S.displacement
    (add_nonneg hκ hτ) hR a h root pivot β γ (α ∘ B) (α ∘ W) cost hcost
    (fun k d => S.lines (α (B k)) (α (W d)) (β k) (γ d)) A N hA hAs (fun _ => le_rfl)
  let G : Y × X → ℝ := fun (y, x) =>
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y, x)).val
    let C : Matrix (Fin q) (Fin q) ℂ := fun k d =>
      sineWickCovariance g.value (β k) (γ d) (α (B k), (z (B k)).2) (α (W d), (z (W d)).2)
    (∏ k, A k (y k)) * (‖renormalizedVertexBBFChannel a C h.1.val h.2.val‖ *
      ∏ k, Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (Prod.snd ∘ z) k).1
        (wickLineSites h.2.val (Prod.snd ∘ z) k).2))
  let C₀ := ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖
  have hG : Summable G := hconv
  have hpos (v : Y × X) : 0 ≤ G v := by
    exact mul_nonneg (Finset.prod_nonneg (fun k _ => hA k (v.1 k)))
      (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)))
  have hpoint (v : Y × X) : branch v ≤ C₀ * G v := by
    obtain ⟨y, x⟩ := v
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y, x)).val
    let addr := Item5CenteredAddress.ordinaryInheritedAt h c i z
    let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
    let t := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
    change (if Prod.fst ∘ z = α then _ else 0) ≤ _
    split_ifs with hz
    · have hocc : jetKernelOneStepOccurrences addr.2.2.1 l t = z := by
        funext slot
        refine Fin.addCases (fun k => ?_) (fun k => ?_) slot
        · simp [jetKernelOneStepOccurrences, addr, Item5CenteredAddress.ordinaryInheritedAt]
        · simp [jetKernelOneStepOccurrences, l, t]
      have hL (k : Fin (r + 1)) :
          (item5CenteredChild a mask ((Item5CenteredState.localState D).component H Γ []
            (c k)) k z).1 = L k :=
        item5_centeredChild_orientation_of_labels_eq a mask _ k z _ hz
      have hlabels (k : Fin (q + q + n)) : (z k).1 = α k := congrFun hz k
      have hw := addr.wickFactor_ordinary_inherited_eq_channel (D := D) H H' Γ Γ' mask g.value g.value l t i rfl
      dsimp only at hw
      rw [hocc] at hw
      change _ = _ * renormalizedVertexBBFChannel a (item5CenteredCovariance g.value
        (fun k => (item5CenteredChild a mask ((Item5CenteredState.localState D).component H Γ []
          (c k)) k z).1) z) h.1.val h.2.val at hw
      rw [funext hL] at hw
      change (∏ k, A k (y k)) * (‖addr.wickFactor (D := D) H H' Γ Γ' mask
        g.value g.value l t‖ * _) ≤ _
      rw [hw, norm_mul]
      dsimp only [G, item5CenteredCovariance, B, W, β, γ, Function.comp_apply]
      simp only [← hlabels, C₀]
      exact le_of_eq (by ac_rfl)
    · exact mul_nonneg (norm_nonneg _) (hpos (y, x))
  have hnonneg (v : Y × X) : 0 ≤ branch v := by
    obtain ⟨y, x⟩ := v
    dsimp only [branch]
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg (fun k _ => hA k (y k)))
        (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)))
    · exact le_rfl
  have hf : Summable branch := (hG.mul_left C₀).of_nonneg_of_le hnonneg hpoint
  refine ⟨hf, (hf.tsum_le_tsum hpoint (hG.mul_left C₀)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hsum (norm_nonneg _)

end TiltedIsing.Impl.RG.Packet3
