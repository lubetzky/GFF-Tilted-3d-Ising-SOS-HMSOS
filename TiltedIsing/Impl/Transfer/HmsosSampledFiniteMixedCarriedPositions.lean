-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellAnchorMass
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFDatum
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceWickSign
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWindingEnvelope
import Mathlib.Tactic

/-! # Absolute position sum of a carried signed channel on the quotient -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped InnerProductSpace BigOperators

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Sum the weighted carried channel over the absolute child anchors on
the same quotient as the measured row. At least one marked profile pins
the tree. Every additional marked child retains one factor of the shell
area scale. The estimate charges a defect coefficient in its own child
profile and uses the original signed Wick channel, including a vacuum
channel or a self-contraction (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_carriedChannel_anchorMass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {κ σ Λ : ℝ} (hκ : 0 ≤ κ) (hs : 0 < σ) (hΛ : 0 ≤ Λ)
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (htranslate : ∀ l m, J l m = J (l.1, l.2 - m.2) (m.1, 0))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) (hJ : ∀ l m, J l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (hpoint : ∀ l m t, ‖J (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ σ t ≤ Λ)
    (hmass : ∀ l m, σ ^ 2 *
      (∑ t, ‖J (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ σ t) ≤ Λ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (pins : Finset (Fin (r + 1))) (root : Fin (r + 1)) (hroot : root ∈ pins)
    (α : Fin (q + q + n) → JetLeg) (y : Fin (q + q + n) → Q[Γ])
    (profile : pins → Q[Γ] → ℝ) (hprofile : ∀ v x, 0 ≤ profile v x)
    (coeff : (Fin (r + 1) → Q[Γ]) → ℂ) (ordinary : ℝ) (hordinary : 0 ≤ ordinary) :
    let X := Fin (r + 1) → Q[Γ]
    let z (x : X) (j : Fin (q + q + n)) := (α j, x (a.owner j) + y j)
    let child (x : X) (i : Fin (r + 1)) := fun j => (z x ((a.words i).get j)).2
    (∀ x, ‖coeff x‖ * (∏ i, finiteVolumeJetBBFPositionWeight Γ κ σ (child x i)) ≤
      ordinary * ∏ v : pins, profile v (x v.val)) →
    let C (x : X) := jetKernelOneStepCovariance J (fun j => z x (Fin.castAdd n j))
    let out (x : X) (i : Fin n) := (z x (Fin.natAdd (q + q) i)).2
    (σ ^ 2) ^ r * (∑ x, finiteVolumeJetBBFPositionWeight Γ κ σ (out x) *
        ‖coeff x * renormalizedVertexBBFChannel a (C x) h.1.val h.2.val‖) ≤
      (ordinary * ∏ v : pins, ∑ t, profile v t) *
        (Λ ^ r * (σ ^ 2) ^ (pins.card - 1)) := by
  classical
  intro X z child hcoeff C out
  let tree := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
    (fun e => e.val.2) h.1.val
  let ei := jetKernelOneStepEdgeListEquiv h.1.val
  let b (i : Fin h.1.val.toList.length) := Fin.castAdd n
    (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val i))
  let w (i : Fin h.1.val.toList.length) := Fin.castAdd n
    (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val i))
  let u (e : tree.edgeSet) := a.owner (b (ei.symm e))
  let v (e : tree.edgeSet) := a.owner (w (ei.symm e))
  have hends (e : tree.edgeSet) : e.val = s(u e, v e) := by
    change e.val = s(a.blackVertex (jetKernelOneStepHistoryBlackEmbedding h.2.val (ei.symm e)),
      a.whiteVertex (jetKernelOneStepHistoryWhiteEmbedding h.2.val (ei.symm e)))
    rw [jetKernelOneStep_history_embedding_endpoints h.1.val.toList a.blackVertex a.whiteVertex
      h.2.val (Finset.mem_filter.mp h.2.property).2]
    exact (congrArg Subtype.val (ei.apply_symm_apply e)).symm
  let L₀ (j : Fin h.1.val.toList.length) (t : Q[Γ]) :=
    ‖J (α (b j), t) (α (w j), 0)‖ * finiteVolumeJetBBFLineWeight Γ κ σ t
  let L (e : tree.edgeSet) (t : Q[Γ]) := L₀ (ei.symm e) (t + (y (b (ei.symm e)) - y (w (ei.symm e))))
  have hL₀ (e : tree.edgeSet) (t : Q[Γ]) : 0 ≤ L e t :=
    mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hL (e : tree.edgeSet) : σ ^ 2 * (∑' t, L e t) ≤ Λ := by
    let shift := Equiv.addRight (y (b (ei.symm e)) - y (w (ei.symm e)))
    change σ ^ 2 * (∑' t, L₀ (ei.symm e) (shift t)) ≤ Λ
    rw [shift.tsum_eq, tsum_fintype]
    exact hmass _ _
  let major (x : X) := (∏ p : pins, profile p (x p.val)) * ∏ e, L e (x (u e) - x (v e))
  have hmajor (x : X) : 0 ≤ major x := mul_nonneg
    (Finset.prod_nonneg fun i _ => hprofile i _) (Finset.prod_nonneg fun e _ => hL₀ e _)
  have hm : (σ ^ 2) ^ r * (∑ x, major x) ≤
      (∏ p : pins, ∑ t, profile p t) * (Λ ^ r * (σ ^ 2) ^ (pins.card - 1)) := by
    simpa only [major, X, Fintype.card_fin, Nat.add_one_sub_one, tsum_fintype] using
      (hmsosSampledShell_sourceAnchorMass_le tree (wickSpanningTrees_isTree h.1.property)
        pins ⟨root, hroot⟩ u v hends L hs hΛ hL₀ (fun _ _ => hpoint _ _ _)
        (fun _ => Summable.of_finite) hL profile hprofile (fun _ => Summable.of_finite)).2
  have hpair (x : X) :
      ‖renormalizedVertexBBFChannel a (C x) h.1.val h.2.val‖ ≤
        ‖contractionCovarianceProduct (C x) h.2.val‖ := by
    let left (i : Fin q) := z x (Fin.castAdd n (Fin.castAdd q i))
    let right (i : Fin q) := z x (Fin.castAdd n (Fin.natAdd q i))
    have hC : C x = (fun i j => ⟪A (left i), B (right j)⟫_ℂ) := Matrix.ext (fun _ _ => hJ _ _)
    have hI : ‖∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex (C x) t h.2.val).det‖ ≤ 1 := by
      rw [hC]
      exact wickResidualIntegral_unit_le h.1.val a.blackVertex a.whiteVertex h.2.val
        (A ∘ left) (B ∘ right) (fun i => hA _) (fun i => hB _)
    have hsg := norm_sourceRGWickHistorySign a h
    rw [show renormalizedVertexBBFChannel a (C x) h.1.val h.2.val =
        sourceRGWickHistorySign a h * sourceShellHistoryValue h.1.val a.blackVertex
          a.whiteVertex h.2.val (C x) by
      unfold renormalizedVertexBBFChannel sourceRGWickHistorySign sourceShellHistoryValue
      ac_rfl, norm_mul, hsg, one_mul, sourceShellHistoryValue, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hI
  have hbound (x : X) : finiteVolumeJetBBFPositionWeight Γ κ σ (out x) *
      ‖coeff x * renormalizedVertexBBFChannel a (C x) h.1.val h.2.val‖ ≤
        ordinary * major x := by
    let Lprod := ∏ e, L e (x (u e) - x (v e))
    let lineWeight (j : Fin h.1.val.toList.length) :=
      finiteVolumeJetBBFLineWeight Γ κ σ ((z x (b j)).2 - (z x (w j)).2)
    have hLprod : 0 ≤ Lprod := Finset.prod_nonneg fun e _ => hL₀ e _
    have hlines : ‖contractionCovarianceProduct (C x) h.2.val‖ *
        (∏ j, lineWeight j) = Lprod := by
      rw [jetKernelOneStep_history_covariance_prod, norm_prod, ← Finset.prod_mul_distrib]
      refine Eq.trans ?_ (Equiv.prod_comp ei (fun e => L e (x (u e) - x (v e))))
      apply Finset.prod_congr rfl
      intro j _
      have hd : (z x (b j)).2 - (z x (w j)).2 =
          x (a.owner (b j)) - x (a.owner (w j)) + (y (b j) - y (w j)) := by
        dsimp only [z]
        abel
      change ‖J (z x (b j)) (z x (w j))‖ * lineWeight j = _
      rw [htranslate (z x (b j)) (z x (w j))]
      simp only [L, L₀, u, v, ei.symm_apply_apply, lineWeight, hd]
      rfl
    let _ := finiteVolumeJetPseudoMetric Γ
    have hglue := jetBBF_metric_weight_history a h root (fun j => (z x j).2) κ σ hκ hs.le
    simp_rw [← finiteVolumeJetDiameter_eq_diam] at hglue
    change finiteVolumeJetBBFPositionWeight Γ κ σ (out x) ≤
      (∏ i, finiteVolumeJetBBFPositionWeight Γ κ σ (child x i)) *
        (∏ j, lineWeight j) at hglue
    rw [norm_mul]
    calc
      _ ≤ ((∏ i, finiteVolumeJetBBFPositionWeight Γ κ σ (child x i)) *
          (∏ j, lineWeight j)) * (‖coeff x‖ * ‖contractionCovarianceProduct (C x) h.2.val‖) :=
        mul_le_mul hglue (mul_le_mul_of_nonneg_left (hpair x) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by
            dsimp only [finiteVolumeJetBBFPositionWeight, lineWeight, finiteVolumeJetBBFLineWeight]
            positivity)
      _ = (‖coeff x‖ * ∏ i, finiteVolumeJetBBFPositionWeight Γ κ σ (child x i)) * Lprod := by
        rw [← hlines]
        ring
      _ ≤ ordinary * major x :=
        (mul_le_mul_of_nonneg_right (hcoeff x) hLprod).trans_eq (by dsimp only [major, Lprod]; ring)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hbound x)) (by positivity)).trans ?_
  rw [← Finset.mul_sum, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hm hordinary).trans_eq (by ring)

end TiltedIsing.Impl.Transfer

end
