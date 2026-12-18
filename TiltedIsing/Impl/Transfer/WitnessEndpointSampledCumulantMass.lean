-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFShell
public import TiltedIsing.Impl.RG.JetKernelOneStepMajorant
public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledSelectedCoordinates
import TiltedIsing.Impl.RG.TorusFirstStepImageForest
import TiltedIsing.Impl.RG.RenormalizedTreeVertexBBF
import Mathlib.Tactic

/-! # The unshifted rooted mass of a selected sampled cumulant -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The signed cumulant at fixed relative positions
has a rooted absolute mass bounded by one ordinary line sum for each
tree edge, counted over the compatible histories. This is the factor
multiplied by the external phase difference. -/
theorem witnessEndpoint_sampledCumulantAnchorMass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ) (s c L : ℝ)
    (hL : 0 ≤ L) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ r, ‖B r‖ ≤ 1)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) (root : Fin (r + 1))
    (left right : Fin q → JetLeg) (l w : Fin q → Q[Γ]) :
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s c
    (∀ l r, J l r = ⟪A l, B r⟫_ℂ) →
    (∀ l r, (∑ x : Q[Γ], ‖J (l, x) (r, 0)‖) ≤ L) →
    let X := {x : Fin (r + 1) → Q[Γ] // x root = 0}
    let M (x : X) : Matrix (Fin q) (Fin q) ℂ := fun i k =>
      J (left i, l i + x.val (a.blackVertex i)) (right k, w k + x.val (a.whiteVertex k))
    let capacity i := Nat.card {p : Fin q ⊕ Fin q //
      Sum.elim a.blackVertex a.whiteVertex p = i}
    (∑ x : X, ‖renormalizedVertexCumulant a (M x)‖) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees capacity) : ℝ) * L ^ r := by
  classical
  intro J hJ hLine X M capacity
  let Hist := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
  let F (h : Hist) (x : X) := ‖contractionCovarianceProduct (M x) h.2.val‖
  have hmass (h : Hist) : (∑ x : X, F h x) ≤ L ^ r := by
    let I := Fin h.1.val.toList.length
    let bi := jetKernelOneStepHistoryBlackEmbedding h.2.val
    let wi := jetKernelOneStepHistoryWhiteEmbedding h.2.val
    obtain ⟨e, he⟩ := witnessEndpoint_selectedDisplacementEquiv h.1.val h.1.property root
      a.blackVertex a.whiteVertex h.2 l w
    let f (i : I) (v : Q[Γ]) := ‖J (left (bi i), v) (right (wi i), 0)‖
    have hprod (x : X) : F h x = ∏ i : I, f i (e x i) := by
      dsimp only [F]
      rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines, norm_prod]
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [f, M]
      rw [he]
      simp only [J, finiteVolumeJetBBFUnitPairing, sub_zero]
      rfl
    simp_rw [hprod]
    rw [e.sum_comp (fun x : I → Q[Γ] => ∏ i, f i (x i)), ← Fintype.prod_sum f]
    refine (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (fun _ _ => hLine _ _)).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1]
  calc
    _ ≤ ∑ x : X, ∑ h : Hist, F h x := by
      apply Finset.sum_le_sum
      intro x _
      refine (jetKernelOneStep_cumulant_le_majorant a heven (M x)
        (fun i => A (left i, l i + x.val (a.blackVertex i)))
        (fun k => B (right k, w k + x.val (a.whiteVertex k)))
        1 zero_le_one (fun _ _ => hJ _ _) (fun _ => hA _) (fun _ => hB _)).trans_eq ?_
      rw [jetKernelOneStep_majorant_eq_history_sum]
      simp only [one_pow, mul_one]
      rfl
    _ ≤ _ := by
      simpa only [tsum_fintype] using
        (jetKernelOneStep_history_spatial_sum_le_count a.blackVertex a.whiteVertex
          F (L ^ r) (pow_nonneg hL _) (fun _ => Summable.of_finite)
          (fun h => by simpa only [tsum_fintype] using hmass h)).2

end TiltedIsing.Impl.Transfer
