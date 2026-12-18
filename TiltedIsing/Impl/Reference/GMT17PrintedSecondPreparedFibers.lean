-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPointFubini
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopRepin
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondResolvedWickOrders
import all TiltedIsing.Impl.Reference.GMT17PrintedTopPlacementMass
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondKineticMass
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPointBounds
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedHigher
import Mathlib.Tactic

/-! # The actual prepared point series with its inherited fast coefficients expanded -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG
open scoped ENNReal

/-- Bare interaction and the full top fast output in the incoming point units. -/
noncomputable def secondIncomingPoint (a : ℝ) : PlaneKernel :=
  planeBare a + planeFastContribution 0 (planeBare a)

/-- Coefficients of the second prepared point input: the carried bare
word, the inherited fast placements, and the localized quadratic stencil. -/
abbrev SecondPreparedPointIndex (d : ℕ) (w : Fin (2 * (d + 1)) → Leg) :=
  (Unit ⊕ Unit) ⊕ TopRetainedPlacement (rootedParentInput w)

/-- Field normalization for a point word with `2*(d+1)` legs. -/
noncomputable def secondPointNormalize (a : ℝ) (d : ℕ) : ℂ :=
  (1 + planeRatio (secondIncomingPoint a))⁻¹ ^ (d + 1)

/-- A signed summand of a complete normalized parent input coefficient. -/
noncomputable def secondPreparedPointCoefficient (a : ℝ) (d : ℕ)
    (w : Fin (2 * (d + 1)) → Leg) (u : SecondPreparedPointIndex d w) : ℂ :=
  secondPointNormalize a d * match u with
  | .inl (.inl _) => planeBare a d w
  | .inl (.inr _) => -planeKineticOnly (secondIncomingPoint a) d w
  | .inr v => topRetainedPointCoefficient a w v

private noncomputable def secondPreparedEnvelopeMass (a : ℝ) (d : ℕ)
    (w : Fin (2 * (d + 1)) → Leg) : ℝ≥0∞ :=
  ‖secondPointNormalize a d‖ₑ *
    (‖planeBare a d w‖ₑ + ‖planeKineticOnly (secondIncomingPoint a) d w‖ₑ +
      topRetainedPlacementMass a d w)

private noncomputable def secondPreparedEnvelope (a : ℝ) : PlaneKernel :=
  fun d w => ((secondPreparedEnvelopeMass a d w).toReal : ℂ)

private theorem secondPreparedPointCoefficient_enorm (a : ℝ) (d : ℕ)
    (w : Fin (2 * (d + 1)) → Leg) :
    (∑' p, ‖secondPreparedPointCoefficient a d w p‖ₑ) = secondPreparedEnvelopeMass a d w := by
  unfold secondPreparedEnvelopeMass secondPreparedPointCoefficient
  simp only [enorm_mul, ENNReal.tsum_mul_left]
  apply congrArg (‖secondPointNormalize a d‖ₑ * ·)
  rw [ENNReal.summable.tsum_sum, ENNReal.summable.tsum_sum] <;> try exact ENNReal.summable
  simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, enorm_neg] at ⊢
  exact congrArg (_ + ·) (topRetainedPointCoefficient_enorm a w)

private theorem secondPreparedPoint_coefficient_eq (a : ℝ) (d : ℕ)
    (w : Fin (2 * (d + 1)) → Leg) :
    planePrepared (secondIncomingPoint a) d w =
      secondPointNormalize a d * (planeBare a d w + -planeKineticOnly (secondIncomingPoint a) d w +
        planeFastContribution 0 (planeBare a) d w) := by
  cases d with
  | zero =>
    simp only [planePrepared, secondPointNormalize, zero_add, pow_one, planeKineticOnly,
      secondIncomingPoint, Pi.add_apply, sub_eq_add_neg]
    ring
  | succ d =>
    simp only [planePrepared, secondPointNormalize, planeKineticOnly, neg_zero, add_zero,
      secondIncomingPoint, Pi.add_apply]

private theorem secondPreparedPointCoefficient_hasSum :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ d w,
      HasSum (secondPreparedPointCoefficient a d w) (planePrepared (secondIncomingPoint a) d w) := by
  obtain ⟨r, hr, H⟩ := topRetainedPointCoefficient_hasSum
  refine ⟨r, hr, fun a ha d w => ?_⟩
  let p : ℂ := planeBare a d w
  let q : ℂ := -planeKineticOnly (secondIncomingPoint a) d w
  let x : ℂ := planeFastContribution 0 (planeBare a) d w
  have hp : HasSum (fun _ : Unit => p) p := by simp
  have hq : HasSum (fun _ : Unit => q) q := by simp
  have hr : HasSum (topRetainedPointCoefficient a w) x := H a ha d w
  have hPQ : HasSum (Sum.elim (fun _ : Unit => p) (fun _ : Unit => q)) (p + q) := hp.sum hq
  have hAll : HasSum (Sum.elim (Sum.elim (fun _ : Unit => p) (fun _ : Unit => q))
      (topRetainedPointCoefficient a w)) (p + q + x) :=
    hPQ.sum (f := Sum.elim (Sum.elim (fun _ : Unit => p) (fun _ : Unit => q))
      (topRetainedPointCoefficient a w)) hr
  rw [secondPreparedPoint_coefficient_eq]
  exact (hAll.mul_left (secondPointNormalize a d)).congr_fun
    (fun u => by rcases u with (⟨⟩ | ⟨⟩) | v <;> rfl)

private theorem topRetainedPlacementMass_finite :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ d w, topRetainedPlacementMass a d w < ⊤ := by
  obtain ⟨r, hr, H⟩ := rootedTopWick_norm_summable_allDegrees
  refine ⟨r, hr, fun a ha d w => ?_⟩
  have h := topPlacedCoefficient_weighted_norm_summable (H a ha d)
  have hh : Summable (fun u : TopCanonicalPlacement d => ‖topPlacedCoefficient a u‖) := by
    apply h.of_nonneg_of_le (fun _ => norm_nonneg _) fun u => ?_
    rw [norm_mul, norm_rootedTopWeight]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
  simp only [topRetainedPlacementMass, ← ofReal_norm]
  exact (hh.subtype {u | (topContourPlacementDatum u.1.2 u.2).1 = rootedParentInput w}).tsum_ofReal_lt_top

private theorem secondPreparedEnvelope_enorm (a : ℝ) (d : ℕ)
    (w : Fin (2 * (d + 1)) → Leg) (h : topRetainedPlacementMass a d w < ⊤) :
    ‖secondPreparedEnvelope a d w‖ₑ = secondPreparedEnvelopeMass a d w := by
  have hm : secondPreparedEnvelopeMass a d w < ⊤ := by
    unfold secondPreparedEnvelopeMass
    exact ENNReal.mul_lt_top enorm_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨enorm_lt_top, enorm_lt_top⟩, h⟩)
  rw [← ofReal_norm, secondPreparedEnvelope, Complex.norm_real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm.ne]

private theorem secondPreparedEnvelope_word_le (a b : ℝ) (hb : 0 ≤ b) (p : ℕ)
    (hZ : ‖planeRatio (secondIncomingPoint a)‖ ≤ 1 / 2) (V : PlaneTopBareVertex) :
    planeWordMomentActivity (secondPreparedEnvelope a) b p V ≤
      planeWordMomentActivity (planeBare a) (2 * b) p V +
        planeWordMomentActivity (planeKineticOnly (secondIncomingPoint a)) (2 * b) p V +
          topRetainedMomentActivity a (2 * b) p V := by
  obtain ⟨d, w⟩ := V
  let n := 2 * (d + 1)
  let T := planeTopSupportMoment (planeTopBareVertexSupport ⟨d, w⟩) ^ p
  let z := planeRatio (secondIncomingPoint a)
  have hz₂ : ‖(1 + z)⁻¹‖ ≤ 2 := by
    have h := norm_sub_norm_le (1 : ℂ) (-z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by change ‖z‖ ≤ 1 / 2 at hZ; norm_num; linarith)
  have hs : ‖secondPointNormalize a d‖ ≤ 2 ^ n := by
    rw [secondPointNormalize, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hz₂ _).trans
      (pow_le_pow_right₀ (by norm_num) (by dsimp only [n]; omega))
  have hT : 0 ≤ T := by unfold T planeTopSupportMoment; positivity
  have hnorm : ‖secondPreparedEnvelope a d w‖ₑ ≤ secondPreparedEnvelopeMass a d w := by
    rw [← ofReal_norm, secondPreparedEnvelope, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  unfold planeWordMomentActivity topRetainedMomentActivity
  change ENNReal.ofReal (b ^ n * T) * ‖secondPreparedEnvelope a d w‖ₑ ≤ _
  refine (mul_le_mul' le_rfl hnorm).trans ?_
  unfold secondPreparedEnvelopeMass
  rw [← mul_assoc, ← ofReal_norm (secondPointNormalize a d)]
  calc
    _ ≤ (ENNReal.ofReal (b ^ n * T) * ENNReal.ofReal (2 ^ n)) * _ :=
      mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hs)) le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hb _) hT)]
      have hW : (b ^ n * T) * 2 ^ n = (2 * b) ^ n * T := by rw [mul_pow]; ring
      rw [hW, mul_add, mul_add]

private theorem secondPreparedEnvelope_pinned_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ a : ℝ, |bareCoordinate a| ≤ r →
      ‖planeRatio (secondIncomingPoint a)‖ ≤ 1 / 2 ∧
      ∀ g : Leg, (∑' S : {S : Finset Leg // g ∈ S},
        planeMomentSupportActivity (secondPreparedEnvelope a) b p S.val) ≤
        ENNReal.ofReal (C * |bareCoordinate a|) := by
  have hb' : 1 ≤ 2 * b := by linarith
  obtain ⟨r₀, C₀, hr₀, hC₀, H₀⟩ := planeBare_pinned_support_mass_le (2 * b) hb' p
  obtain ⟨r₁, C₁, hr₁, hC₁, H₁⟩ := topRetainedMomentActivity_pinned_le (2 * b) hb' p
  obtain ⟨r₂, B, hr₂, hB, H₂⟩ := secondUnnormalized_slopes_le
  let r := min r₀ (min r₁ (min r₂ (1 / (2 * (1 + B)))))
  let C := C₀ + 8 * ((2 * b) ^ 2 * 2 ^ p * B) + C₁
  refine ⟨r, C, lt_min hr₀ (lt_min hr₁ (lt_min hr₂ (by positivity))), by dsimp only [C]; positivity, ?_⟩
  intro a ha
  have ha' := ha.trans (min_le_right _ _)
  have ha'' := ha'.trans (min_le_right _ _)
  obtain ⟨hA, hV⟩ := H₂ a (ha''.trans (min_le_left _ _))
  have hZ : ‖planeRatio (secondIncomingPoint a)‖ ≤ 1 / 2 := by
    rw [planeRatio, norm_mul, norm_neg, Complex.norm_I, one_mul]
    refine (hA 0).trans ?_
    have hh := (le_div_iff₀ (show 0 < 2 * (1 + B) by positivity)).mp
      (ha''.trans (min_le_right _ _))
    nlinarith only [hh, abs_nonneg (bareCoordinate a)]
  refine ⟨hZ, fun g => ?_⟩
  have Hkin := planeKineticOnly_pinned_support_mass_le (secondIncomingPoint a)
    (2 * b) (by linarith) p g (by positivity) hA hV
  let B (S : Finset Leg) := planeMomentSupportActivity (planeBare a) (2 * b) p S
  let K (S : Finset Leg) := planeMomentSupportActivity (planeKineticOnly (secondIncomingPoint a)) (2 * b) p S
  let F (S : Finset Leg) := firstTreeSupportActivity planeTopBareVertexSupport (topRetainedMomentActivity a (2 * b) p) S
  calc
    _ ≤ ∑' S : {S : Finset Leg // g ∈ S}, ((B S.val + K S.val) + F S.val) := by
      apply ENNReal.tsum_le_tsum
      intro S
      simp only [B, K, F, planeMomentSupportActivity, firstTreeSupportActivity, ← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum fun V => secondPreparedEnvelope_word_le a b (by linarith) p hZ V.val
    _ ≤ _ := by
      simp only [B, K, F, ENNReal.tsum_add]
      refine (add_le_add (add_le_add (H₀ a (ha.trans (min_le_left _ _)) g) Hkin)
        (H₁ a (ha'.trans (min_le_left _ _)) g)).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp only [C]
      ring

private theorem secondPreparedEnvelope_highPinned_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C₆ : ℝ, 0 < r ∧ 0 ≤ C₆ ∧ ∀ a : ℝ, |bareCoordinate a| ≤ r →
      ‖planeRatio (secondIncomingPoint a)‖ ≤ 1 / 2 →
      ∀ g : Leg, (∑' S : {S : Finset Leg // g ∈ S},
        planeMomentSupportActivity (planeHighPart (secondPreparedEnvelope a)) b p S.val) ≤
        ENNReal.ofReal (C₆ * |bareCoordinate a| ^ 2) := by
  have hb' : 1 ≤ 2 * b := by linarith
  obtain ⟨r₀, C₀, hr₀, hC₀, H₀⟩ := planeBareHighPart_pinned_support_mass_le (2 * b) hb' p
  obtain ⟨r₁, C₁, hr₁, hC₁, H₁⟩ := topRetainedMomentActivity_pinned_higher_le (2 * b) hb' p
  refine ⟨min r₀ r₁, C₀ + C₁, lt_min hr₀ hr₁, by positivity, fun a ha hz g => ?_⟩
  let B := planeMomentSupportActivity (planeHighPart (planeBare a)) (2 * b) p
  let F := firstTreeSupportActivity planeTopBareVertexSupport
    (fun V => if 1 ≤ V.1 then topRetainedMomentActivity a (2 * b) p V else 0)
  calc
    _ ≤ ∑' S : {S : Finset Leg // g ∈ S}, (B S.val + F S.val) := by
      apply ENNReal.tsum_le_tsum
      intro S
      simp only [B, F, planeMomentSupportActivity, firstTreeSupportActivity, ← ENNReal.tsum_add]
      apply ENNReal.tsum_le_tsum
      intro V
      obtain ⟨⟨d, w⟩, hV⟩ := V
      change planeWordMomentActivity (planeHighPart (secondPreparedEnvelope a)) b p ⟨d, w⟩ ≤
        planeWordMomentActivity (planeHighPart (planeBare a)) (2 * b) p ⟨d, w⟩ +
          if 1 ≤ d then topRetainedMomentActivity a (2 * b) p ⟨d, w⟩ else 0
      cases d with
      | zero => simp [planeWordMomentActivity, planeHighPart]
      | succ d =>
        by_cases hd : 2 ≤ d + 1
        · simpa only [planeWordMomentActivity, planeHighPart, hd, ite_true, Nat.le_add_left,
            planeKineticOnly, enorm_zero, mul_zero, add_zero] using
              secondPreparedEnvelope_word_le a b (by linarith) p hz ⟨d + 1, w⟩
        · simp [planeWordMomentActivity, planeHighPart, hd]
    _ ≤ _ := by
      rw [ENNReal.tsum_add]
      refine (add_le_add (H₀ a (ha.trans (min_le_left _ _)) g)
        (H₁ a (ha.trans (min_le_right _ _)) g)).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-- On one bare interval both low-degree point tests allow the signed
coefficient expansion over all prepared child fibers, all parent
insertion counts, and all rooted parent placements. -/
theorem secondPreparedPoint_hasSum_expanded :
    ∃ r C C₆ G : ℝ, 0 < r ∧ 0 ≤ C ∧ 0 ≤ C₆ ∧ 0 ≤ G ∧
      ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ d ≤ 1,
      ∀ (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum),
      let P := planeBare a + planeFastContribution 0 (planeBare a)
      let z := planeRatio P
      let J (i : SecondParentDatum d) := ∀ j : Fin (i.1 + 1),
        SecondPreparedPointIndex (i.2.2.degree j) (secondParentInputWord i j)
      let term (u : Σ i, J i) :=
        secondOrderedWickSymbol (fun _ _ => 1) z c u.1 k *
          ∏ j, secondPreparedPointCoefficient a (u.1.2.2.degree j)
            (secondParentInputWord u.1 j) (u.2 j)
      Summable (fun u => ‖term u‖) ∧
        HasSum term (∑' i : SecondParentDatum d, secondOrderedWickSymbol (planePrepared P) z c i k) ∧
        (∑' u, ‖term u‖ₑ) ≤ ((2 * (d + 1)).factorial : ℝ≥0∞) *
          (if d = 0 then ENNReal.ofReal (8 * C * |bareCoordinate a|) else
            ENNReal.ofReal ((4 * C₆ + 32 * G * C ^ 2) * |bareCoordinate a| ^ 2)) := by
  obtain ⟨R, hR, M, hM, hM₀, H⟩ := planeSecondWickMass_order_le_resolved
  let b := R * Real.exp 1
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le hR (Real.one_le_exp zero_le_one)
  obtain ⟨r₁, C, hr₁, hC, Hpin⟩ := secondPreparedEnvelope_pinned_le b hb 1
  obtain ⟨r₂, hr₂, Hsum⟩ := secondPreparedPointCoefficient_hasSum
  obtain ⟨r₃, hr₃, Hfinite⟩ := topRetainedPlacementMass_finite
  obtain ⟨r₆, C₆, hr₆, hC₆, Hpin₆⟩ := secondPreparedEnvelope_highPinned_le b hb 1
  let G := 8 * ∑' x, M x
  have hG : 0 ≤ G := mul_nonneg (by norm_num) (tsum_nonneg hM₀)
  let L := 1 + 8 * G * C
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨min r₁ (min r₂ (min r₃ (min r₆ L⁻¹))), C, C₆, G,
    lt_min hr₁ (lt_min hr₂ (lt_min hr₃ (lt_min hr₆ (inv_pos.mpr hL)))), hC, hC₆, hG, ?_⟩
  intro a ha d hd c k P z J term
  have ha' := ha.trans (min_le_right _ _)
  have ha'' := ha'.trans (min_le_right _ _)
  obtain ⟨hZ, hpin⟩ := Hpin a (ha.trans (min_le_left _ _))
  let δ := ENNReal.ofReal (C * |bareCoordinate a|)
  have hsmall : 4 * (ENNReal.ofReal G * δ) ≤ 1 / 2 := by
    apply ennreal_small_of_real hG
    have hv : |bareCoordinate a| ≤ 1 / L := by
      rw [one_div]
      exact (ha''.trans (min_le_right _ _)).trans (min_le_right _ _)
    have hh := (le_div_iff₀ hL).mp hv
    dsimp only [L] at hh
    nlinarith only [hh, abs_nonneg (bareCoordinate a)]
  let Q := secondPreparedEnvelope a
  let v := |bareCoordinate a|
  let δ₆ := ENNReal.ofReal (C₆ * v ^ 2)
  let bound := if d = 0 then ENNReal.ofReal (8 * C * v) else
    ENNReal.ofReal ((4 * C₆ + 32 * G * C ^ 2) * v ^ 2)
  have hpin₆ := Hpin₆ a ((ha''.trans (min_le_right _ _)).trans (min_le_left _ _)) hZ
  have hmass : (∑' s : ℕ, ∑' i, planeSecondWickMass Q z s d i) ≤ bound := by
    dsimp only [bound]
    interval_cases d
    · refine (ENNReal.tsum_le_tsum fun s => H Q z hZ s 0 (by omega)).trans ?_
      rw [if_pos rfl, show 8 * C * v = 8 * (C * v) by ring, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_ofNat]
      exact planeMarkedSeries_le_of_pinned Q R (zero_le_one.trans hR) 1 M hM hM₀ δ hpin hsmall
    · have h0 : (∑' i, planeSecondWickMass Q z 0 1 i) ≤ 4 * δ₆ := by
        have hEq : planeSecondWickMass Q z 0 1 = planeSecondWickMass (planeHighPart Q) z 0 1 := by
          funext ⟨w, D⟩
          exact planeSecondWickMass_unary_quartic_eq_highPart Q z w D
        rw [hEq]
        refine (H (planeHighPart Q) z hZ 0 1 le_rfl).trans ?_
        simpa only [pow_zero, mul_one] using
          planeMarkedOrder_le_of_pinned (planeHighPart Q) R (zero_le_one.trans hR)
            1 0 M hM hM₀ δ₆ hpin₆
      have h1 : (∑' s : ℕ, ∑' i, planeSecondWickMass Q z (s + 1) 1 i) ≤
          32 * ENNReal.ofReal G * δ ^ 2 :=
        (ENNReal.tsum_le_tsum fun s => H Q z hZ (s + 1) 1 le_rfl).trans
          (planeMarkedBranching_le_of_pinned Q R (zero_le_one.trans hR) 1 M hM hM₀ δ hpin hsmall)
      rw [tsum_eq_zero_add' ENNReal.summable]
      refine (add_le_add h0 h1).trans_eq ?_
      dsimp only [δ, δ₆]
      rw [if_neg (by omega), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_pow (by positivity : 0 ≤ C * v),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 32 * G),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
  have hbnd : bound < ⊤ := by unfold bound; split_ifs <;> exact ENNReal.ofReal_lt_top
  obtain ⟨hS, hSum, hBound⟩ :=
    secondOrderedWickSymbol_hasSum_expanded_of_jointMass _ Q z
      SecondPreparedPointIndex (secondPreparedPointCoefficient a)
      (Hsum a (ha'.trans (min_le_left _ _))) (fun m w => by
        change _ ≤ ‖secondPreparedEnvelope a m w‖ₑ
        rw [secondPreparedPointCoefficient_enorm,
          secondPreparedEnvelope_enorm a m w (Hfinite a (ha''.trans (min_le_left _ _)) m w)])
      (hmass.trans_lt hbnd) c k
  exact ⟨hS, hSum, hBound.trans (mul_le_mul' le_rfl hmass)⟩

end TiltedIsing.Impl.Reference.GMT17Printed
