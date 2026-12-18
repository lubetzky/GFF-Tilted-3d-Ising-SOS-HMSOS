-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledResidualDifference
import TiltedIsing.Impl.RG.TorusFirstStepImageForest
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWindingEnvelope
import TiltedIsing.Impl.RG.JetKernelOneStepHistorySlots
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-! # Weighted differences of sampled witness trees -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped BigOperators InnerProductSpace

private theorem norm_prod_sub_le_ordered
    {I : Type*} [LinearOrder I] (S : Finset I) (f g : I → ℂ) :
    ‖(∏ i ∈ S, f i) - (∏ i ∈ S, g i)‖ ≤
      ∑ i ∈ S, ‖f i - g i‖ *
        ∏ k ∈ S.erase i, if k < i then ‖f k‖ else ‖g k‖ := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | @insert a s ha ih =>
    have ha' : a ∉ s := fun h => (lt_irrefl a) (ha a h)
    rw [Finset.prod_insert ha', Finset.prod_insert ha', Finset.sum_insert ha']
    have hsplit : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        (f a - g a) * (∏ i ∈ s, f i) + g a * ((∏ i ∈ s, f i) - (∏ i ∈ s, g i)) := by
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_prod, Finset.erase_insert ha']
    apply add_le_add
    · refine le_of_eq (congrArg (‖f a - g a‖ * ·) ?_)
      exact Finset.prod_congr rfl fun k hk => (ite_eq_left (ha k hk)).symm
    · refine (mul_le_mul_of_nonneg_left ih (norm_nonneg _)).trans_eq ?_
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.erase_insert_of_ne (ne_of_gt (ha i hi)),
        Finset.prod_insert (fun h => ha' (Finset.mem_of_mem_erase h)),
        ite_eq_right (not_lt_of_gt (ha i hi))]
      ring

/-- Summing the displacements of an ordered BBF tree places the line
difference on one edge at a time. The shifted and unshifted ordinary
edges each keep their original mass bound. The residual integral may
depend on all edge displacements. -/
theorem witnessEndpoint_sampledTree_weightedDifference_le
    {I Q : Type*} [Fintype I] [LinearOrder I] [Fintype Q]
    (f g : I → Q → ℂ) (weight : I → Q → ℝ)
    (R R' : (I → Q) → ℂ) (e : ℝ) (he : 0 ≤ e)
    (hweight : ∀ i x, 0 ≤ weight i x)
    (hR : ∀ x, ‖R x‖ ≤ 1) (hRR : ∀ x, ‖R' x - R x‖ ≤ e)
    (L D : I → ℝ)
    (hf : ∀ i, (∑ v, weight i v * ‖f i v‖) ≤ L i)
    (hg : ∀ i, (∑ v, weight i v * ‖g i v‖) ≤ L i)
    (hd : ∀ i, (∑ v, weight i v * ‖f i v - g i v‖) ≤ D i) :
    (∑ x : I → Q, (∏ i, weight i (x i)) *
        ‖R' x * (∏ i, f i (x i)) - R x * (∏ i, g i (x i))‖) ≤
      e * (∏ i, L i) + ∑ i, D i * ∏ k ∈ Finset.univ.erase i, L k := by
  classical
  let ordinary (i : I) (x : Q) := weight i x * ‖f i x‖
  let marked (i k : I) (x : Q) := weight k x *
    if k = i then ‖f i x - g i x‖ else if k < i then ‖f k x‖ else ‖g k x‖
  have hmarked (i k : I) (x : Q) : 0 ≤ marked i k x := by
    apply mul_nonneg (hweight _ _)
    split_ifs <;> exact norm_nonneg _
  have hpoint (x : I → Q) : (∏ i, weight i (x i)) *
      ‖R' x * (∏ i, f i (x i)) - R x * (∏ i, g i (x i))‖ ≤
        e * (∏ i, ordinary i (x i)) + ∑ i, ∏ k, marked i k (x k) := by
    let W := ∏ i, weight i (x i)
    let F := ∏ i, f i (x i)
    let G := ∏ i, g i (x i)
    have hW : 0 ≤ W := Finset.prod_nonneg fun i _ => hweight i (x i)
    have ht := norm_prod_sub_le_ordered Finset.univ (fun i => f i (x i)) (fun i => g i (x i))
    change W * ‖R' x * F - R x * G‖ ≤ _
    rw [show R' x * F - R x * G = (R' x - R x) * F + R x * (F - G) by ring]
    calc
      _ ≤ W * (e * ‖F‖ + ∑ i, ‖f i (x i) - g i (x i)‖ *
            ∏ k ∈ Finset.univ.erase i, if k < i then ‖f k (x k)‖ else ‖g k (x k)‖) := by
        apply mul_le_mul_of_nonneg_left _ hW
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (hRR x) (norm_nonneg _))
          ((mul_le_of_le_one_left (norm_nonneg _) (hR x)).trans ht)
      _ = _ := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · rw [show W * (e * ‖F‖) = e * (W * ‖F‖) by ring]
          simp only [F, W, norm_prod, ordinary, Finset.prod_mul_distrib]
        · apply Finset.sum_congr rfl
          intro i hi
          dsimp only [W]
          rw [← Finset.mul_prod_erase Finset.univ (fun k => weight k (x k)) hi,
            ← Finset.mul_prod_erase Finset.univ (fun k => marked i k (x k)) hi]
          have hself : marked i i (x i) = weight i (x i) * ‖f i (x i) - g i (x i)‖ := by
            simp [marked]
          rw [hself]
          have hprod :
              (∏ k ∈ Finset.univ.erase i, weight k (x k) *
                (if k = i then ‖f i (x k) - g i (x k)‖ else
                  if k < i then ‖f k (x k)‖ else ‖g k (x k)‖)) =
              ∏ k ∈ Finset.univ.erase i, weight k (x k) *
                (if k < i then ‖f k (x k)‖ else ‖g k (x k)‖) :=
            Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
          simp only [marked] at hprod ⊢
          rw [hprod, Finset.prod_mul_distrib]
          ring
  refine (Finset.sum_le_sum fun x _ => hpoint x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm,
    ← Fintype.prod_sum ordinary]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun v _ =>
        mul_nonneg (hweight i v) (norm_nonneg _)) (fun i _ => hf i)) he
  · apply Finset.sum_le_sum
    intro i hi
    rw [← Fintype.prod_sum (marked i), ← Finset.mul_prod_erase Finset.univ _ hi]
    apply mul_le_mul
    · simpa [marked] using hd i
    · apply Finset.prod_le_prod₀ (fun k _ => Finset.sum_nonneg fun x _ => hmarked i k x)
      intro k hk
      simp only [marked, ite_eq_right (Finset.ne_of_mem_erase hk)]
      by_cases h : k < i
      · simpa only [ite_eq_left h] using hf k
      · simpa only [ite_eq_right h] using hg k
    · exact Finset.prod_nonneg fun k _ => Finset.sum_nonneg fun x _ => hmarked i k x
    · exact (Finset.sum_nonneg fun x _ => mul_nonneg (hweight i x) (norm_nonneg _)).trans (hd i)

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Sum the selected lines of an actual shifted-grid
BBF tree after moving the black Taylor slots. The tree can vary over all
edge displacements, with the associated positions at the two ends of
each selected line. The residual Gram estimate is uniform over those
positions. The bound charges one change on one line, or one entry in
the residual block, and does not multiply the ordinary line bounds by
a per-edge constant from taking a common envelope. -/
theorem witnessEndpoint_sampledForestDifference_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (P : InfraredTorusPeriodBasis Γ) (B b N cstar : ℝ)
    (hB : 0 ≤ B) (hb : 0 < b) (hN : 0 < N) (hcstar : 0 < cstar)
    (hupper : ∀ x, momentumNorm (P.linear x) ≤ B * N * momentumNorm x)
    (hlower : ∀ x, b * N * momentumNorm x ≤ momentumNorm (P.linear x))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (j : ℕ) (κ c₁ cΓ cGram : ℝ)
    (hGram : 0 < cGram) (g : Fin 2 → ℝ × ℝ → ℂ)
    (hm : jetWickAdaptedRadius D j < Real.pi) (hg : SourceRGShellBounds D j κ c₁ cΓ g)
    (hstop : cstar ≤ N * infraredScale D.shell j)
    {V H : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {q : ℕ}
    (edges : Finset (ForestPair V)) (black white : Fin q → V)
    (hedges : edges ∈ wickSpanningTrees (V := V))
    (h : ContractionHistory q edges.toList.length)
    (left right : Fin q → JetLeg) (shift : Fin q → ℤ × ℤ)
    (d : ℝ) (hd : 0 ≤ d) (hshift : ∀ i, momentumNorm (rgIntegerDisplacement (shift i)) ≤ d)
    (U W : JetLeg × Q[Γ] → H) (hU : ∀ l, ‖U l‖ ≤ 1) (hW : ∀ r, ‖W r‖ ≤ 1) :
    let s := infraredScale D.shell j
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l r, J l r = ⟪U l, W r⟫_ℂ) →
    let I := Fin edges.toList.length
    let bi := jetKernelOneStepHistoryBlackEmbedding h
    let wi := jetKernelOneStepHistoryWhiteEmbedding h
    let χ i := τ (infraredLabelFlavor (left i).1) (shift i)
    ∀ (l r : (I → Q[Γ]) → Fin q → Q[Γ]),
      (∀ x i, l x (bi i) - r x (wi i) = x i) →
      let base i (v : Q[Γ]) := J (left (bi i), v) (right (wi i), 0)
      let moved i (v : Q[Γ]) := (χ (bi i))⁻¹ * base i (v + (shift (bi i) : Q[Γ]))
      ∀ (weight : I → Q[Γ] → ℝ), (∀ i v, 0 ≤ weight i v) →
      ∀ L Dline : I → ℝ,
        (∀ i, (∑ v, weight i v * ‖base i v‖) ≤ L i) →
        (∀ i, (∑ v, weight i v * ‖moved i v‖) ≤ L i) →
        (∀ i, (∑ v, weight i v * ‖moved i v - base i v‖) ≤ Dline i) →
        let M (x : I → Q[Γ]) : Matrix (Fin q) (Fin q) ℂ :=
          fun i k => J (left i, l x i) (right k, r x k)
        let M' (x : I → Q[Γ]) : Matrix (Fin q) (Fin q) ℂ :=
          fun i k => (χ i)⁻¹ * J (left i, l x i + (shift i : Q[Γ])) (right k, r x k)
        let R (A : Matrix (Fin q) (Fin q) ℂ) :=
          ∫ t in Set.Icc (fun _ : edges => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix edges black white A t h).det
        let value A := R A * contractionCovarianceProduct A h
        let K := max 1 ‖jetAdaptedMomentumInverse D‖
        let C := (4 / b ^ 2) * (2 * B / Real.pi + cstar⁻¹) ^ 2 * K ^ 2 * c₁
        let e := ((q - edges.toList.length : ℕ) : ℝ) ^ 2 *
          (C * (2 * K) ^ 4 / cGram * (2 * K * s * d))
        (∑ x : I → Q[Γ], (∏ i, weight i (x i)) * ‖value (M' x) - value (M x)‖) ≤
          e * (∏ i, L i) + ∑ i, Dline i * ∏ k ∈ Finset.univ.erase i, L k := by
  classical
  intro s J hJ I bi wi χ l r hcoord base moved weight hweight L Dline hbase hmoved hmarked
    M M' R value K C e
  have hR (x : I → Q[Γ]) : ‖R (M x)‖ ≤ 1 := by
    let A := fun i => U (left i, l x i)
    let B' := fun k => W (right k, r x k)
    have hM : M x = (fun i k => ⟪A i, B' k⟫_ℂ) := funext fun i => funext fun k => hJ _ _
    rw [hM]
    exact wickResidualIntegral_unit_le edges black white h A B' (fun _ => hU _) (fun _ => hW _)
  have hRR (x : I → Q[Γ]) : ‖R (M' x) - R (M x)‖ ≤ e :=
    witnessEndpoint_sampledResidualDifference_le Γ P B b N cstar hB hb hN hcstar
      hupper hlower τ hτ D j κ c₁ cΓ cGram hGram g hm hg hstop edges black white hedges h
      (fun i => (left i, l x i)) (fun i => (right i, r x i)) shift d hd hshift U W hU hW hJ
  have he : 0 ≤ e := (norm_nonneg _).trans (hRR fun _ => 0)
  have hJsub (u v : JetLeg) (x y : Q[Γ]) : J (u, x) (v, y) = J (u, x - y) (v, 0) := by
    simp [J, finiteVolumeJetBBFUnitPairing]
  have hprod (x : I → Q[Γ]) :
      contractionCovarianceProduct (M x) h = ∏ i, base i (x i) := by
    rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
    apply Finset.prod_congr rfl
    intro i _
    change J (left (bi i), l x (bi i)) (right (wi i), r x (wi i)) = _
    rw [hJsub, hcoord]
  have hprod' (x : I → Q[Γ]) :
      contractionCovarianceProduct (M' x) h = ∏ i, moved i (x i) := by
    rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
    apply Finset.prod_congr rfl
    intro i _
    change (χ (bi i))⁻¹ * J (left (bi i), l x (bi i) + (shift (bi i) : Q[Γ]))
      (right (wi i), r x (wi i)) = _
    rw [hJsub, add_sub_right_comm, hcoord]
  simpa only [value, hprod, hprod'] using
    witnessEndpoint_sampledTree_weightedDifference_le moved base weight
      (fun x => R (M x)) (fun x => R (M' x)) e he hweight hR hRR L Dline hmoved hbase hmarked

end TiltedIsing.Impl.Transfer
