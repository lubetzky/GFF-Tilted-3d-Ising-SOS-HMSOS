-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkJoin
public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveAssembly

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialWeight
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import Mathlib.Tactic

/-! # Joined spatial weights for the canonical occurrence count -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators InnerProductSpace

/-- The area-normalized joined spatial weight for a complete word or a
retained word at a fixed shell. -/
@[expose] noncomputable def wickJoinedWeight {n : ℕ}
    (κ s : ℝ) (x : Fin n → (ℤ × ℤ)) : ℝ :=
  (s ^ 2)⁻¹ * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))

/-- The weight on retained sites is paid by the joined child weights and
the actual selected lines, with exact cancellation of the area factors. -/
theorem wickJoinedWeight_gluing {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := (ℤ × ℤ)) d pivot)
    (x : {x : Fin (r + 1) → (ℤ × ℤ) // x root = 0}) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := (ℤ × ℤ)) d root pivot).symm (y, x)).val
    wickJoinedWeight κ s (fun i => (z (Fin.natAdd (q + q) i)).2) ≤
      (∏ i, wickJoinedWeight κ s (fun j => ((y i).val j).2)) *
        jetKernelOneStepHistoryLineWeight d (κ * Real.sqrt (Real.sqrt 2)) s h z := by
  intro z
  let X : Fin (q + q + n) → (ℤ × ℤ) := fun i => (z i).2
  let U := fun i => Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun j => X ((d.words i).get j))))
  let G := fun k : Fin h.1.val.toList.length => Real.exp
    (κ * conditionalRGScaledEdgeLength s (wickLineSites h.2.val X k).1 (wickLineSites h.2.val X k).2)
  let G' := fun k : Fin h.1.val.toList.length =>
    jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s
      ((wickLineSites h.2.val X k).1 - (wickLineSites h.2.val X k).2)
  have hweight :
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun i => X (Fin.natAdd (q + q) i)))) ≤
        (∏ i, U i) * ∏ k, G k := by
    dsimp only [U, G]
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← Finset.mul_sum,
      ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (wickSpatialLength_external_le_of_history d h s hs.le X) hκ)
  have hline : (∏ k, G k) ≤ ∏ k, G' k :=
    Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _) (fun k _ =>
      sourceWickEdgeWeight_le_lineWeight κ s hκ hs.le
        (wickLineSites h.2.val X k).1 (wickLineSites h.2.val X k).2)
  have hc (i : Fin (r + 1)) :
      U i = Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun j => ((y i).val j).2))) := by
    dsimp only [U, X, z]
    simp_rw [jetKernelOneStepSpatialEquiv_symm_word, wickSpatialLength_sites_translate]
  have harea : ((s ^ 2)⁻¹) ^ (r + 1) * (s ^ 2) ^ r = (s ^ 2)⁻¹ := by
    rw [pow_succ, mul_right_comm, ← mul_pow, inv_mul_cancel₀ (pow_ne_zero _ hs.ne'), one_pow, one_mul]
  calc
    _ ≤ (s ^ 2)⁻¹ * ((∏ i, U i) * ∏ k, G' k) :=
      mul_le_mul_of_nonneg_left
        (hweight.trans (mul_le_mul_of_nonneg_left hline
          (Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)))) (by positivity)
    _ = _ := by
      simp only [hc, wickJoinedWeight, jetKernelOneStepHistoryLineWeight, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      change _ = _ * ((s ^ 2) ^ r * ∏ k, G' k)
      rw [mul_mul_mul_comm, harea]

/-- The abstract canonical norm datum with the joined rather than
diameter-only weight. The kernel, unit Gram pairing, row identities
and all occurrence capacities are the actual ones. -/
@[expose] noncomputable def wickJoinedPrimitiveData
    {p : Fin 2 → ℝ × ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (f e : Fin (r + 1) → ℕ) (mass : Fin (r + 1) → ℝ)
    (hlen : ∀ i, (d.words i).length = f i)
    (heven : ∀ i, Even (d.words i).length)
    (hret : n = ∑ i, e i)
    (hcap : ∀ i, Nat.card {j : Fin q ⊕ Fin q //
      Sum.elim d.blackVertex d.whiteVertex j = i} = f i - e i)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (A B : JetLeg × (ℤ × ℤ) → H)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ l, ‖B l‖ ≤ 1)
    (κ s lam : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hgs : ∀ l m, Summable (fun x => ‖g (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x))
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x) ≤ lam / s ^ 2)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (pin : Fin n) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (hinputs : ∀ i, Summable (fun y : {y : Fin (d.words i).length → JetLeg × (ℤ × ℤ) //
        (y (pivot i)).2 = 0} =>
      wickJoinedWeight κ s (fun j => (y.val j).2) *
        ‖jetKernelOneStepMaskedInput d mask K i
          (fun j => (y.val j).1) (fun j => (y.val j).2)‖))
    (hinput : ∀ i, (∑' y : {y : Fin (d.words i).length → JetLeg × (ℤ × ℤ) //
        (y (pivot i)).2 = 0},
      wickJoinedWeight κ s (fun j => (y.val j).2) *
        ‖jetKernelOneStepMaskedInput d mask K i
          (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ (f i).factorial * mass i) :
    JetKernelOneStepNormData JetLeg (ℤ × ℤ) H f e mass lam where
  q := q
  n := n
  retained_degree := hret
  datum := d
  lengths := hlen
  even := heven
  capacity := hcap
  covariance := g
  left := A
  right := B
  gram := hg
  left_bound := hA
  right_bound := hB
  kernel := jetKernelOneStepMaskedInput d mask K
  translate i α x t := by
    rw [jetKernelOneStepMaskedInput_translate, norm_mul, renormalizedLatticeCharacter_norm, mul_one]
  weight := fun _ => wickJoinedWeight κ s
  weight_nonneg _ _ := by unfold wickJoinedWeight; positivity
  pin := pin
  root := root
  pivot := pivot
  pin_eq := hpin
  childWeight := fun _ y => wickJoinedWeight κ s (fun j => (y.val j).2)
  childWeight_nonneg _ _ := by unfold wickJoinedWeight; positivity
  input_summable := hinputs
  input_bound := hinput
  row := jetKernelOneStepParentRow d g (κ * Real.sqrt (Real.sqrt 2)) s root pivot
  row_nonneg _ _ _ _ := mul_nonneg (sq_nonneg s) (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  row_summable h y i :=
    (jetKernelOneStepParentRow_summable d g ht _ s _ hgs hgl root pivot h y i).1
  row_bound h y i := by
    apply (jetKernelOneStepParentRow_summable d g ht _ s _ hgs hgl root pivot h y i).2.trans_eq
    field_simp
  lineWeight h y x := jetKernelOneStepHistoryLineWeight d (κ * Real.sqrt (Real.sqrt 2)) s h
    ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := (ℤ × ℤ)) d root pivot).symm (y, x)).val
  weight_gluing := wickJoinedWeight_gluing d κ s hκ hs root pivot
  row_identity h y x := by
    have hh := jetKernelOneStep_parent_rows_product d g ht (κ * Real.sqrt (Real.sqrt 2))
      s root pivot h y x
    dsimp only at hh ⊢
    convert hh using 1 <;> congr 1
    ext v
    simp

end TiltedIsing.Impl.RG.Packet3
