-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFShell
public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySlots
public import TiltedIsing.Impl.RG.TruncatedExpectationTreeExpansion
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledBothResidualSlots
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTreeDifference
import TiltedIsing.Impl.RG.TorusFirstStepImageForest
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWindingEnvelope
import Mathlib.Tactic

/-! # Displacement majorant for all marked slots of a sampled forest -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical ComplexConjugate InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. For the local readout, sum over the tree-edge
displacements without an outgoing spatial weight. On each selected line
the defect charges the difference of the two slot shifts. Ordinary
selected lines have the same sum before and after the translations.
The residual determinant charges the two colours separately. -/
theorem witnessEndpoint_sampledForestBothShifts_le_of_lineBounds
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (s c : ℝ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ r, ‖B r‖ ≤ 1)
    (L a : ℝ) (ha : 0 ≤ a) (F : ℤ × ℤ → ℝ)
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (edges : Finset (ForestPair V)) (black white : Fin q → V)
    (hedges : edges ∈ wickSpanningTrees (V := V))
    (h : ContractionHistory q edges.toList.length)
    (left right : Fin q → JetLeg) (u v : Fin q → ℤ × ℤ) :
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s c
    (∀ l r, J l r = ⟪A l, B r⟫_ℂ) →
    (∀ l z, ‖τ (infraredLabelFlavor l.1.1) z • A (l.1, l.2 + (z : Q[Γ])) - A l‖ ≤
      a * momentumNorm (rgIntegerDisplacement z)) →
    (∀ r z, ‖τ (infraredLabelFlavor r.1.1) z • B (r.1, r.2 + (z : Q[Γ])) - B r‖ ≤
      a * momentumNorm (rgIntegerDisplacement z)) →
    (∀ l r, (∑ x : Q[Γ], ‖J (l, x) (r, 0)‖) ≤ L) →
    (∀ (l r : JetLeg) (z : ℤ × ℤ), (∑ x : Q[Γ],
      ‖(τ (infraredLabelFlavor l.1) z)⁻¹ * J (l, x + (z : Q[Γ])) (r, 0) -
        J (l, x) (r, 0)‖) ≤ F z) →
    let I := Fin edges.toList.length
    let bi := jetKernelOneStepHistoryBlackEmbedding h
    let wi := jetKernelOneStepHistoryWhiteEmbedding h
    ∀ (l r : (I → Q[Γ]) → Fin q → Q[Γ]),
      (∀ x i, l x (bi i) - r x (wi i) = x i) →
      let M (x : I → Q[Γ]) : Matrix (Fin q) (Fin q) ℂ :=
        fun i k => J (left i, l x i) (right k, r x k)
      let M' (x : I → Q[Γ]) : Matrix (Fin q) (Fin q) ℂ :=
        fun i k => (τ (infraredLabelFlavor (left i).1) (u i))⁻¹ *
          τ (infraredLabelFlavor (right k).1) (v k) *
          J (left i, l x i + (u i : Q[Γ])) (right k, r x k + (v k : Q[Γ]))
      let R (C : Matrix (Fin q) (Fin q) ℂ) :=
        ∫ t in Set.Icc (fun _ : edges => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix edges black white C t h).det
      let value C := R C * contractionCovarianceProduct C h
      let dist z := momentumNorm (rgIntegerDisplacement z)
      let e := a * ((∑ i : Fin (q - edges.toList.length), dist (u (contractionResidualBlack h i))) +
        ∑ k : Fin (q - edges.toList.length), dist (v (contractionResidualWhite h k)))
      (∑ x : I → Q[Γ], ‖value (M' x) - value (M x)‖) ≤
        e * L ^ edges.toList.length +
          (∑ i : I, F (u (bi i) - v (wi i))) * L ^ (edges.toList.length - 1) := by
  classical
  intro J hJ hLeft hRight hLine hDefect I bi wi l r hcoord M M' R value dist e
  let U (x : I → Q[Γ]) (i : Fin q) := A (left i, l x i)
  let W (x : I → Q[Γ]) (k : Fin q) := B (right k, r x k)
  let χ (i : Fin q) := τ (infraredLabelFlavor (left i).1) (u i)
  let ψ (k : Fin q) := τ (infraredLabelFlavor (right k).1) (v k)
  let U' (x : I → Q[Γ]) (i : Fin q) := χ i • A (left i, l x i + (u i : Q[Γ]))
  let W' (x : I → Q[Γ]) (k : Fin q) := ψ k • B (right k, r x k + (v k : Q[Γ]))
  have hM (x : I → Q[Γ]) : M x = fun i k => ⟪U x i, W x k⟫_ℂ :=
    funext fun _ => funext fun _ => hJ _ _
  have hM' (x : I → Q[Γ]) : M' x = fun i k => ⟪U' x i, W' x k⟫_ℂ := by
    funext i k
    have hχ : conj (χ i) = (χ i)⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, show ‖χ i‖ = 1 from hτ _ _]
      simp
    change (χ i)⁻¹ * ψ k * J (left i, l x i + (u i : Q[Γ]))
      (right k, r x k + (v k : Q[Γ])) = ⟪U' x i, W' x k⟫_ℂ
    dsimp only [U', W']
    rw [inner_smul_left, inner_smul_right, hχ, hJ]
    ring
  have hU' (x : I → Q[Γ]) (i : Fin q) : ‖U' x i‖ ≤ 1 := by
    simpa only [U', norm_smul, show ‖χ i‖ = 1 from hτ _ _, one_mul] using
      hA (left i, l x i + (u i : Q[Γ]))
  have hW' (x : I → Q[Γ]) (k : Fin q) : ‖W' x k‖ ≤ 1 := by
    simpa only [W', norm_smul, show ‖ψ k‖ = 1 from hτ _ _, one_mul] using
      hB (right k, r x k + (v k : Q[Γ]))
  have hR (x : I → Q[Γ]) : ‖R (M x)‖ ≤ 1 := by
    rw [hM]
    exact wickResidualIntegral_unit_le edges black white h (U x) (W x)
      (fun _ => hA _) (fun _ => hB _)
  have hRR (x : I → Q[Γ]) : ‖R (M' x) - R (M x)‖ ≤ e := by
    rw [hM', hM]
    refine (witnessEndpoint_residualIntegral_sub_le_sum_both_slots edges black white hedges h
      (U x) (U' x) (W x) (W' x) (fun _ => hA _) (hU' x) (fun _ => hB _) (hW' x)).trans ?_
    dsimp only [e]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    apply add_le_add
    · exact Finset.sum_le_sum fun i _ => hLeft (left _, l x _) (u _)
    · exact Finset.sum_le_sum fun k _ => hRight (right _, r x _) (v _)
  have he : 0 ≤ e := mul_nonneg ha (add_nonneg
    (Finset.sum_nonneg fun _ _ => momentumNorm_nonneg _)
    (Finset.sum_nonneg fun _ _ => momentumNorm_nonneg _))
  let base (i : I) (x : Q[Γ]) := J (left (bi i), x) (right (wi i), 0)
  let z (i : I) := u (bi i) - v (wi i)
  let shifted (i : I) (x : Q[Γ]) :=
    (τ (infraredLabelFlavor (left (bi i)).1) (z i))⁻¹ * base i (x + (z i : Q[Γ]))
  have hJsub (l r : JetLeg) (x y : Q[Γ]) : J (l, x) (r, y) = J (l, x - y) (r, 0) := by
    simp [J, finiteVolumeJetBBFUnitPairing]
  have hprod (x : I → Q[Γ]) : contractionCovarianceProduct (M x) h = ∏ i, base i (x i) := by
    rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
    apply Finset.prod_congr rfl
    intro i _
    change J (left (bi i), l x (bi i)) (right (wi i), r x (wi i)) = _
    rw [hJsub, hcoord]
  have hprod' (x : I → Q[Γ]) :
      contractionCovarianceProduct (M' x) h = ∏ i, shifted i (x i) := by
    rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
    apply Finset.prod_congr rfl
    intro i _
    change (χ (bi i))⁻¹ * ψ (wi i) * J (left (bi i), l x (bi i) + (u (bi i) : Q[Γ]))
      (right (wi i), r x (wi i) + (v (wi i) : Q[Γ])) = shifted i (x i)
    rw [hJsub, add_sub_add_comm, hcoord]
    by_cases hcolor : infraredLabelFlavor (left (bi i)).1 = infraredLabelFlavor (right (wi i)).1
    · have hphase : (χ (bi i))⁻¹ * ψ (wi i) =
          (τ (infraredLabelFlavor (left (bi i)).1) (z i))⁻¹ := by
        simp only [χ, ψ, z, ← hcolor, sub_eq_add_neg, AddChar.map_add_eq_mul,
          AddChar.map_neg_eq_inv, mul_inv, inv_inv]
      rw [hphase]
      simp only [shifted, base, z, QuotientAddGroup.mk_sub]
    · have hzero (y : Q[Γ]) : base i y = 0 := by
        simp only [base, J, finiteVolumeJetBBFUnitPairing, hcolor, and_false, ite_false]
      change _ * base i _ = _
      simp only [shifted, hzero, mul_zero]
  have hshift (i : I) : (∑ x : Q[Γ], ‖shifted i x‖) ≤ L := by
    apply le_trans _ (hLine (left (bi i)) (right (wi i)))
    have hnorm (x : Q[Γ]) : ‖shifted i x‖ = ‖base i (x + (z i : Q[Γ]))‖ := by
      simp only [shifted, norm_mul, norm_inv, hτ, inv_one, one_mul]
    simp only [hnorm]
    exact le_of_eq (Equiv.sum_comp (Equiv.addRight (z i : Q[Γ])) (fun x => ‖base i x‖))
  have hdiff := witnessEndpoint_sampledTree_weightedDifference_le shifted base (fun _ _ => 1)
    (fun x => R (M x)) (fun x => R (M' x)) e he (fun _ _ => zero_le_one) hR hRR
    (fun _ => L) (fun i => F (z i))
    (fun i => by simpa only [one_mul] using hshift i)
    (fun i => by simpa only [one_mul] using hLine (left (bi i)) (right (wi i)))
    (fun i => by simpa only [one_mul] using hDefect (left (bi i)) (right (wi i)) (z i))
  simpa only [value, hprod, hprod', Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ _), one_pow, one_mul, ← Finset.sum_mul, I, z] using hdiff

end TiltedIsing.Impl.Transfer
