-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellLineEnvelope
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLifts
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveGluing
import Mathlib.Tactic

/-! # Spatial sums of the absolute lifted shell lines -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem shell_line_image_at_displacement
    (Γ : AddSubgroup (ℤ × ℤ)) (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    (∑' γ : Γ, f (x + γ.val)) =
      ∑' γ : Γ, f (infraredTorusImageEquiv Γ ((x : Q[Γ]), γ)) := by
  let q : Q[Γ] := x
  let u := infraredTorusImageEquiv Γ (q, 0)
  have hu : (u : Q[Γ]) = (x : Q[Γ]) := infraredTorusImageEquiv_quotient Γ q 0
  let δ : Γ := ⟨x - u, QuotientAddGroup.eq_iff_sub_mem.mp hu.symm⟩
  let e := Equiv.addRight δ
  have hx (γ : Γ) : x + γ.val = infraredTorusImageEquiv Γ (q, e γ) := by
    rw [infraredTorusImageEquiv_add]
    change x + γ.val = u + (γ.val + (x - u))
    abel
  simp_rw [hx]
  exact e.tsum_eq (fun γ : Γ => f (infraredTorusImageEquiv Γ (q, γ)))

set_option backward.isDefEq.respectTransparency false in
/-- Summing the actual anchor periods amounts to summing independent
line images, even when the ordinary endpoint representatives and the
marked endpoints come from different absolute lifts. The signed
orientation is used to choose each oriented displacement. Taking
positive line envelopes introduces no factor of the torus volume
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_treeImage_mass_le
    (Γ : AddSubgroup (ℤ × ℤ)) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (root : V)
    (head tail : {v : V // v ≠ root} → V)
    (howner : ∀ v,
      (head v = v.val ∧ tail v = renormalizedAnchorParent G hG root v) ∨
      (head v = renormalizedAnchorParent G hG root v ∧ tail v = v.val))
    (displacement : {v : V // v ≠ root} → ℤ × ℤ)
    (L : {v : V // v ≠ root} → ℤ × ℤ → ℝ)
    (hL : ∀ v u, 0 ≤ L v u) (hS : ∀ v, Summable (L v)) :
    let W (η : {η : V → Γ // η root = 0}) := ∏ v : {v : V // v ≠ root},
      L v (displacement v + (η.val (head v) - η.val (tail v)).val)
    let row (v : {v : V // v ≠ root}) (q : Q[Γ]) :=
      ∑' γ : Γ, L v (infraredTorusImageEquiv Γ (q, γ))
    Summable W ∧ (∑' η, W η) ≤ ∏ v, row v (displacement v : Q[Γ]) := by
  classical
  intro W row
  let e := finiteVolumeBBFAnchorImageEquiv G hG root (fun v => head v = v.val)
    (fun _ => (0 : Γ))
  let f (v : {v : V // v ≠ root}) (γ : Γ) := L v (displacement v + γ.val)
  have hf (v : {v : V // v ≠ root}) : Summable (f v) :=
    (hS v).comp_injective (fun _ _ h => Subtype.ext (add_left_cancel h))
  have hrow (v : {v : V // v ≠ root}) :
      (∑' γ, f v γ) = row v (displacement v : Q[Γ]) :=
    shell_line_image_at_displacement Γ (L v) (displacement v)
  obtain ⟨habs, hm⟩ := jetKernelOneStep_fintype_product_rows f
    (fun v => row v (displacement v : Q[Γ])) (fun _ _ => hL _ _) hf (fun v => (hrow v).le)
  have he (η : {η : V → Γ // η root = 0}) :
      W η = ∏ v, f v (e η v) := by
    unfold W
    apply Finset.prod_congr rfl
    intro v _
    have h := finiteVolumeBBFAnchorImageEquiv_apply G hG root head tail howner
      (fun _ => (0 : Γ)) (fun _ => 0) η v
    simp only [zero_sub, neg_zero, zero_add] at h
    change e η v = η.val (head v) - η.val (tail v) at h
    simp only [f, h]
  refine ⟨(habs.comp_injective e.injective).congr (fun η => (he η).symm), ?_⟩
  simp_rw [he]
  exact (e.tsum_eq fun γ => ∏ v, f v (γ v)).trans_le hm

private theorem shell_normalizedLine_summable
    (D : AdaptedInfraredCutoffData) (k : ℕ) (c c₁ cΓ cGram : ℝ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (hg : SourceRGShellBounds D k c c₁ cΓ g)
    (l m : JetLeg) :
    let s := infraredScale D.shell k
    Summable (fun x : ℤ × ℤ =>
      ‖τ (infraredLabelFlavor l.1) x *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, x) (m, 0)‖ *
          jetKernelOneStepLineWeight c s x) := by
  intro s
  obtain ⟨S⟩ := hg.1.2
  simp only [jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, norm_mul, hτ, one_mul,
    mul_assoc]
  exact (((S.line_summable l m).mul_left _).mul_left _).mul_left _

set_option backward.isDefEq.respectTransparency false in
/-- Sum the absolute lifted tree lines of the physical shell before
summing its endpoint profiles. Each oriented displacement uses the
same Wick deletion slots as the signed reindexing. The quotient rows
are the normalized physical envelopes, including their extra spatial
reserve (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_selectedTree_imageMass_le
    (Γ : AddSubgroup (ℤ × ℤ)) (D : AdaptedInfraredCutoffData) (k : ℕ)
    (c c₁ cΓ cGram : ℝ) (hcGram : 0 < cGram)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (hg : SourceRGShellBounds D k c c₁ cΓ g)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
    let s := infraredScale D.shell k
    let b := jetKernelOneStepParentBlackSlot a h root
    let w := jetKernelOneStepParentWhiteSlot a h root
    let l (v : {v : Fin (r + 1) // v ≠ root}) := (z (b v)).1
    let m (v : {v : Fin (r + 1) // v ≠ root}) := (z (w v)).1
    let d (v : {v : Fin (r + 1) // v ≠ root}) := (z (b v)).2 - (z (w v)).2
    let F (v : {v : Fin (r + 1) // v ≠ root}) (x : ℤ × ℤ) :=
      ‖τ (infraredLabelFlavor (l v).1) x *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l v, x) (m v, 0)‖ *
          jetKernelOneStepLineWeight c s x
    let W (η : {η : Fin (r + 1) → Γ // η root = 0}) :=
      ∏ v, F v (d v + (η.val (a.owner (b v)) - η.val (a.owner (w v))).val)
    Summable W ∧
      (∑' η, W η) ≤ ∏ v, hmsosSampledShell_unitImageEnvelope Γ g s cGram c (l v) (m v) (d v : Q[Γ]) := by
  intro s b w l m d F W
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e => e.1.2) h.1.val
  let hG := (wickSpanningTrees_isTree h.1.property).connected
  have hS₀ (v) : Summable (F v) :=
    shell_normalizedLine_summable D k c c₁ cΓ cGram τ hτ g hg (l v) (m v)
  have hN (v) (x) : 0 ≤ F v x := by dsimp only [F, jetKernelOneStepLineWeight]; positivity
  obtain ⟨hS, hM⟩ := hmsosSampledShell_treeImage_mass_le Γ G hG root
    (fun v => a.owner (b v)) (fun v => a.owner (w v))
    (jetKernelOneStep_parent_slot_owners a h root) d F hN hS₀
  refine ⟨hS, hM.trans_eq ?_⟩
  apply Finset.prod_congr rfl
  intro v _
  exact (hmsosSampledShell_unitImageEnvelope_eq_tsum Γ D k c cGram hcGram τ hτ
    g (l v) (m v) (d v : Q[Γ])).symm

/-- A lifted physical line, in the same unit Gram coordinates used
for the image sum. Its full positive mass on the planar lattice costs
the same line constant as the quotient mass (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_latticeLine_mass_le
    (D : AdaptedInfraredCutoffData) (k : ℕ) (c c₁ cΓ cGram : ℝ) (hcGram : 0 < cGram)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (hg : SourceRGShellBounds D k c c₁ cΓ g)
    (l m : JetLeg) :
    let s := infraredScale D.shell k
    let L (x : ℤ × ℤ) :=
      ‖τ (infraredLabelFlavor l.1) x *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, x) (m, 0)‖ *
          jetKernelOneStepLineWeight c s x
    Summable L ∧ s ^ 2 * (∑' x, L x) ≤ c₁ / cGram := by
  intro s L
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  refine ⟨shell_normalizedLine_summable D k c c₁ cΓ cGram τ hτ g hg l m, ?_⟩
  let R (x : ℤ × ℤ) := ‖(sourceRGShellPairing D g).value (l, x) (m, 0)‖ *
    jetKernelOneStepLineWeight c s x
  let d := cGram * s * s ^ (l.2.order + m.2.order)
  have hd : 0 < d := by dsimp only [d]; positivity
  have he (x : ℤ × ℤ) : L x = d⁻¹ * R x := by
    simp only [L, R, d, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, norm_mul, hτ,
      one_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcGram,
      abs_of_pos hs, pow_add, mul_inv_rev]
    ring
  simp_rw [he, tsum_mul_left]
  have hline : (∑' x, R x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s := S.line_bound l m
  calc
    _ ≤ s ^ 2 * (d⁻¹ * (c₁ * s ^ (l.2.order + m.2.order) / s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hline (inv_nonneg.mpr hd.le)) (sq_nonneg s)
    _ = _ := by dsimp only [d]; field_simp

end TiltedIsing.Impl.Transfer

end
