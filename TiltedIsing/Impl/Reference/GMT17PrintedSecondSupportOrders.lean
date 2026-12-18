-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPinnedMass
import TiltedIsing.Impl.RG.FirstTreesPatternSeries
import Mathlib.Tactic

/-! # Positive support orders at the dressed first inner shell

The Mark at the origin can be on any vertex of the ordered tuple.
Moving it to the first vertex pays precisely the conversion from
the insertion factorial to the rooted factorial.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl TiltedIsing.Impl.RG
open scoped ENNReal

/-- The positive tree envelope of one native shell order. -/
noncomputable def planeMarkedOrder (K : PlaneKernel) (b : ℝ) (p : ℕ)
    (M : Position → ℝ) (s : ℕ) : ℝ≥0∞ :=
  (∑' V : Fin (s + 1) → PlaneTopBareVertex,
    firstTreePatternTupleWeight planeTopBareVertexSupport (planeWordMomentActivity K b p)
      (fun x y => ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1))) V *
        ∑ i, planeTopOriginMark (planeTopBareVertexSupport (V i))) /
    ((s + 1).factorial : ℝ≥0∞)

private theorem planeWordMomentActivity_exp_le (K : PlaneKernel) (b : ℝ) (hb : 0 ≤ b)
    (p : ℕ) (V : PlaneTopBareVertex) :
    planeWordMomentActivity K b p V * rootedTreeExpWeight (ENNReal.ofReal 1)
      (planeTopBareVertexSupport V) ≤ planeWordMomentActivity K (b * Real.exp 1) p V := by
  let n := 2 * (V.1 + 1)
  let S := planeTopBareVertexSupport V
  let T := planeTopSupportMoment S ^ p
  have hT : 0 ≤ T := by unfold T planeTopSupportMoment; positivity
  have hc : S.card ≤ n := Finset.card_image_le.trans_eq (by simp [n])
  have he : Real.exp (S.card : ℝ) ≤ Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.exp_le_exp.mpr (by exact_mod_cast hc)
  unfold planeWordMomentActivity
  change (ENNReal.ofReal (b ^ n * T) * ‖K V.1 V.2‖ₑ) * _ ≤
    ENNReal.ofReal ((b * Real.exp 1) ^ n * T) * ‖K V.1 V.2‖ₑ
  rw [firstTreeExpWeight_ofReal 1 zero_le_one, one_mul, mul_right_comm,
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hb _) hT)]
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left he (mul_nonneg (pow_nonneg hb n) hT)]

/-- The fixed-order marked support sum has a geometric bound on a
pinned activity ball. The first branching order already carries two
copies of the small activity. -/
theorem planeMarkedOrder_le_of_pinned (K : PlaneKernel) (b : ℝ) (hb : 0 ≤ b)
    (p s : ℕ) (M : Position → ℝ) (hM : Summable M) (hM₀ : ∀ x, 0 ≤ M x)
    (δ : ℝ≥0∞)
    (hδ : ∀ x : Leg, (∑' S : {S : Finset Leg // x ∈ S},
      planeMomentSupportActivity K (b * Real.exp 1) p S.val) ≤ δ) :
    planeMarkedOrder K b p M s ≤
      4 * δ * (4 * (ENNReal.ofReal (8 * ∑' x, M x) * δ)) ^ s := by
  let X (x y : Leg) := ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1))
  let B := planeMomentSupportActivity K b p
  have hX (x y : Leg) : X x y = X y x := by simp only [X, add_comm]
  have hbExp (x : Leg) :
      (∑' S : {S : Finset Leg // x ∈ S}, B S.val *
        rootedTreeExpWeight (ENNReal.ofReal 1) S.val) ≤ δ := by
    refine (ENNReal.tsum_le_tsum fun S => ?_).trans (hδ x)
    change planeMomentSupportActivity K b p S.val * _ ≤ _
    unfold planeMomentSupportActivity firstTreeSupportActivity
    rw [← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun V => by
      have hv : planeTopBareVertexSupport V.val = S.val := V.property
      simpa only [hv] using planeWordMomentActivity_exp_le K b hb p V.val
  have hroot (γ : Fin 4) :
      (∑' T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees},
        ∑' S, firstTreeParentSupportTerm (firstTreeLabelledParent T) B X (0, γ) S) /
        (s.factorial : ℝ≥0∞) ≤
      δ * (4 * (ENNReal.ofReal (8 * ∑' x, M x) * δ)) ^ s := by
    have h := firstTreeLabelledSupportOrder_bound s B X 1 zero_lt_one
      (ENNReal.ofReal (8 * ∑' x, M x)) δ
      (fun x => (planeTopMomentLine_row_sum M hM hM₀ x).le) hbExp (0, γ)
    simpa only [ENNReal.ofReal_one, div_one] using h
  unfold planeMarkedOrder
  refine (firstTreePatternMarkedInput_factorial (r := s)
    planeTopBareVertexSupport (planeWordMomentActivity K b p) X hX
    (planeTopOriginMark ∘ planeTopBareVertexSupport)).le.trans ?_
  simp only [Function.comp_apply, planeTopOriginMark, Finset.mul_sum, div_eq_mul_inv]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), Finset.sum_mul]
  have hγ (γ : Fin 4) :
      (∑' V : Fin (s + 1) → PlaneTopBareVertex,
        firstTreePatternTupleWeight planeTopBareVertexSupport (planeWordMomentActivity K b p) X V *
          (if (0, γ) ∈ planeTopBareVertexSupport (V 0) then 1 else 0)) *
          (s.factorial : ℝ≥0∞)⁻¹ ≤
      δ * (4 * (ENNReal.ofReal (8 * ∑' x, M x) * δ)) ^ s := by
    apply le_trans _ (hroot γ)
    simp only [div_eq_mul_inv]
    apply mul_le_mul' _ le_rfl
    simp only [firstTreePatternTupleWeight, Finset.sum_mul]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), tsum_fintype]
    apply Finset.sum_le_sum
    intro T _
    calc
      _ = ∑' V : Fin (s + 1) → PlaneTopBareVertex,
          firstTreePatternParentTerm (firstTreeLabelledParent T) planeTopBareVertexSupport
            (planeWordMomentActivity K b p) X (0, γ) V := by
        apply tsum_congr
        intro V
        unfold firstTreePatternUnrootedTerm firstTreePatternParentTerm
        split_ifs <;> simp
      _ ≤ _ := (firstTreePatternParentTerm_tsum (firstTreeLabelledParent T) planeTopBareVertexSupport
        (planeWordMomentActivity K b p) X (0, γ)).le
  refine (Finset.sum_le_sum fun γ _ => hγ γ).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ac_rfl

/-- The sum over all insertion counts is linear in the pinned mass. -/
theorem planeMarkedSeries_le_of_pinned (K : PlaneKernel) (b : ℝ) (hb : 0 ≤ b)
    (p : ℕ) (M : Position → ℝ) (hM : Summable M) (hM₀ : ∀ x, 0 ≤ M x) (δ : ℝ≥0∞)
    (hδ : ∀ x : Leg, (∑' S : {S : Finset Leg // x ∈ S},
      planeMomentSupportActivity K (b * Real.exp 1) p S.val) ≤ δ)
    (hsmall : 4 * (ENNReal.ofReal (8 * ∑' x, M x) * δ) ≤ 1 / 2) :
    (∑' s : ℕ, planeMarkedOrder K b p M s) ≤ 8 * δ := by
  have hgeom : (∑' s : ℕ, ((1 : ℝ≥0∞) / 2) ^ s) = 2 := by
    rw [ENNReal.tsum_geometric]
    norm_num
  calc
    _ ≤ ∑' s : ℕ, 4 * δ * ((1 : ℝ≥0∞) / 2) ^ s :=
      ENNReal.tsum_le_tsum fun s =>
        (planeMarkedOrder_le_of_pinned K b hb p s M hM hM₀ δ hδ).trans
          (mul_le_mul' le_rfl (pow_le_pow_left' hsmall s))
    _ = _ := by rw [ENNReal.tsum_mul_left, hgeom]; ring

/-- Summing branching orders costs at most `32 * G * δ^2` when
`4 * G * δ ≤ 1/2`. The unbranched order remains linear. -/
theorem planeMarkedBranching_le_of_pinned (K : PlaneKernel) (b : ℝ) (hb : 0 ≤ b)
    (p : ℕ) (M : Position → ℝ) (hM : Summable M) (hM₀ : ∀ x, 0 ≤ M x) (δ : ℝ≥0∞)
    (hδ : ∀ x : Leg, (∑' S : {S : Finset Leg // x ∈ S},
      planeMomentSupportActivity K (b * Real.exp 1) p S.val) ≤ δ)
    (hsmall : 4 * (ENNReal.ofReal (8 * ∑' x, M x) * δ) ≤ 1 / 2) :
    (∑' s : ℕ, planeMarkedOrder K b p M (s + 1)) ≤
      32 * ENNReal.ofReal (8 * ∑' x, M x) * δ ^ 2 := by
  let G := ENNReal.ofReal (8 * ∑' x, M x)
  let q := 4 * (G * δ)
  have hgeom : (∑' s : ℕ, ((1 : ℝ≥0∞) / 2) ^ s) = 2 := by
    rw [ENNReal.tsum_geometric]
    norm_num
  calc
    _ ≤ ∑' s : ℕ, 4 * δ * q ^ (s + 1) :=
      ENNReal.tsum_le_tsum fun s => planeMarkedOrder_le_of_pinned K b hb p (s + 1) M hM hM₀ δ hδ
    _ ≤ ∑' s : ℕ, (4 * δ * q) * ((1 : ℝ≥0∞) / 2) ^ s := by
      apply ENNReal.tsum_le_tsum
      intro s
      rw [pow_succ']
      exact (mul_assoc _ _ _).ge.trans (mul_le_mul' le_rfl (pow_le_pow_left' hsmall _))
    _ = _ := by
      rw [ENNReal.tsum_mul_left, hgeom, pow_two]
      dsimp only [q, G]
      ring

end TiltedIsing.Impl.Reference.GMT17Printed
