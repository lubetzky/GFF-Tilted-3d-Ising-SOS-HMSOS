-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondBareProjectionMass
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPointBounds
import Mathlib.Tactic

/-! # Absolute child mass in the complete second fast parent

The summands retain their original distinction as bare carry, inherited
fast top trees, and the reinserted local quartic. This is the support
budget before any signed collection of those child coefficients.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native
open scoped ENNReal

/-- The three possible resolved inputs to a nontrivial second vertex. -/
abbrev SecondCompleteChildIndex (d : ℕ) :=
  SecondBareRemainderIndex d ⊕ (SecondInheritedRemainderIndex d ⊕ PLift (d = 1))

/-- The already normalized local quartic has one field of each color,
all at the same site. -/
def secondLocalChildWord (d : ℕ) (h : PLift (d = 1)) :
    Fin (2 * (d + 1)) → Leg :=
  h.down.symm ▸ (fun i : Fin 4 => (0, i))

/-- The actual support after preparing a resolved second parent input. -/
def secondCompleteChildWord (d : ℕ) :
    SecondCompleteChildIndex d → Fin (2 * (d + 1)) → Leg :=
  Sum.elim (secondBareRemainderWord d)
    (Sum.elim (secondInheritedRemainderWord d) (secondLocalChildWord d))

/-- Signed weight at the child's anchor. The local endpoint has already
been rescaled, as in (6.47), and hence uses the measured quartic directly. -/
noncomputable def secondCompleteChildCoefficient (a w z : ℝ) (d : ℕ) :
    SecondCompleteChildIndex d → ℂ :=
  Sum.elim (secondBareRemainderCoefficient a z d)
    (Sum.elim (secondInheritedRemainderCoefficient a z d) (fun _ => (w : ℂ)))

/-- Positive coefficient envelope of the complete prepared input before
performing the signed sum over the children of the parent. -/
noncomputable def secondCompleteChildEnvelope (a w z : ℝ) : PlaneKernel :=
  fun d v => ((secondResolvedChildMass SecondCompleteChildIndex secondCompleteChildWord
    (fun d t => ‖secondCompleteChildCoefficient a w z d t‖ₑ) d v).toReal : ℂ)

private theorem secondLocalChildWord_moment (d : ℕ) (h : PLift (d = 1)) :
    planeTopSupportMoment (Finset.univ.image (secondLocalChildWord d h)) = 1 := by
  obtain ⟨rfl⟩ := h
  have hset : (Finset.univ.image (secondLocalChildWord 1 ⟨rfl⟩)).image
      (realPosition ∘ Prod.fst) = {realPosition 0} := by
    ext x
    simp only [Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply, Finset.mem_singleton]
    exact ⟨fun ⟨i, hi⟩ => hi.symm, fun hx => ⟨0, hx.symm⟩⟩
  simp only [planeTopSupportMoment, hset, Finset.coe_singleton, Metric.diam_singleton, add_zero]

private theorem secondLocalChildMass_sum (w b : ℝ) (p : ℕ) :
    (∑' d : ℕ, ∑' h : PLift (d = 1), ENNReal.ofReal (b ^ (2 * (d + 1)) *
      planeTopSupportMoment (Finset.univ.image (secondLocalChildWord d h)) ^ p) *
        ‖(w : ℂ)‖ₑ) = ENNReal.ofReal (b ^ 4) * ‖(w : ℂ)‖ₑ := by
  rw [tsum_eq_single 1]
  · simp only [secondLocalChildWord_moment, one_pow, mul_one]
    exact tsum_eq_single (⟨rfl⟩ : PLift (1 = 1)) fun h hn => (hn (Subsingleton.elim _ _)).elim
  · intro d hd
    exact ENNReal.tsum_eq_zero.mpr fun h => (hd h.down).elim

/-- The complete prepared input has a pinned mass bound while the
printed bare, inherited, and local child choices are still separate.
The bound is linear in their bare and local coordinates. -/
theorem secondCompleteChildEnvelope_pinned_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ a : ℝ, |bareCoordinate a| ≤ r →
      ∀ w z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ g : Leg, (∑' S : {S : Finset Leg // g ∈ S},
        planeMomentSupportActivity (secondCompleteChildEnvelope a w z) b p S.val) ≤
          ENNReal.ofReal (C * |bareCoordinate a|) +
            ENNReal.ofReal ((2 * b) ^ 4) * ‖(w : ℂ)‖ₑ := by
  have hb₂ : 1 ≤ 2 * b := by linarith
  obtain ⟨r₁, C₁, hr₁, hC₁, HB⟩ := secondBareRemainder_mass_le (2 * b) hb₂ p
  obtain ⟨r₂, C₂, hr₂, hC₂, HF⟩ := secondInheritedRemainder_mass_le (4 * b) (by linarith) p
  refine ⟨min r₁ r₂, C₁ + C₂, lt_min hr₁ hr₂, add_nonneg hC₁ hC₂,
    fun a ha w z hz g => ?_⟩
  refine (secondResolvedChildMass_pinned_le SecondCompleteChildIndex secondCompleteChildWord
    (fun d t => ‖secondCompleteChildCoefficient a w z d t‖ₑ)
    b (zero_le_one.trans hb) p g).trans ?_
  -- In the inherited terms the field divisor is charged to another factor of two.
  let B (d : ℕ) := ∑ t : SecondBareRemainderIndex d, ENNReal.ofReal
    ((2 * b) ^ (2 * (d + 1)) *
      planeTopSupportMoment (Finset.univ.image (secondBareRemainderWord d t)) ^ p) *
      ‖secondBareRemainderCoefficient a z d t‖ₑ
  let F (d : ℕ) := ∑' u : TopCanonicalPlacement d,
    let v := (topContourPlacementDatum u.1.2 u.2).1.val
    ∑ j : Fin (secondRemainderTermCount d), ENNReal.ofReal
      ((4 * b) ^ (2 * (d + 1)) *
        planeTopSupportMoment (Finset.univ.image (secondRemainderTermWord d v j)) ^ p) *
        ‖topPlacedCoefficient a u * secondRemainderTermWeight d v j‖ₑ
  let L (d : ℕ) := ∑' h : PLift (d = 1), ENNReal.ofReal
    ((2 * b) ^ (2 * (d + 1)) *
      planeTopSupportMoment (Finset.univ.image (secondLocalChildWord d h)) ^ p) * ‖(w : ℂ)‖ₑ
  calc
    _ ≤ (∑' d : ℕ, (B d + (F d + L d))) := by
      apply ENNReal.tsum_le_tsum
      intro d
      rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable]
      apply add_le_add
      · rw [tsum_fintype]
        exact le_rfl
      · apply add_le_add _ le_rfl
        change (∑' t : SecondInheritedRemainderIndex d, ENNReal.ofReal
          ((2 * b) ^ (2 * (d + 1)) *
            planeTopSupportMoment (Finset.univ.image (secondInheritedRemainderWord d t)) ^ p) *
              ‖secondInheritedRemainderCoefficient a z d t‖ₑ) ≤ F d
        rw [ENNReal.tsum_prod']
        apply ENNReal.tsum_le_tsum
        intro u
        rw [tsum_fintype]
        apply Finset.sum_le_sum
        intro j _
        simpa only [show (2 : ℝ) * (2 * b) = 4 * b by ring, secondInheritedRemainderWord] using
          secondInheritedRemainder_weighted_le a z hz (2 * b) (by positivity) p d (u, j)
    _ ≤ _ := by
      rw [ENNReal.tsum_add, ENNReal.tsum_add, ← add_assoc]
      refine add_le_add ?_ ((secondLocalChildMass_sum w (2 * b) p).le)
      rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add (HB a (ha.trans (min_le_left _ _)) z hz) (HF a (ha.trans (min_le_right _ _)))

/-- The complete pre-collection envelope controls both degrees of the
parent Wick expansion at every fixed parent insertion count. -/
theorem secondCompleteChildEnvelope_wickMass_finite :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ w z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ s d : ℕ, d ≤ 1 →
      (∑' i, planeSecondWickMass (secondCompleteChildEnvelope a w z) z s d i) < ⊤ := by
  obtain ⟨R, hR, M, hM, hM₀, H⟩ := planeSecondWickMass_order_le_resolved
  let b := R * Real.exp 1
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le hR (Real.one_le_exp zero_le_one)
  obtain ⟨r, C, hr, _, HP⟩ := secondCompleteChildEnvelope_pinned_le b hb 1
  refine ⟨r, hr, fun a ha w z hz s d hd => ?_⟩
  let Q := secondCompleteChildEnvelope a w z
  let δ := ENNReal.ofReal (C * |bareCoordinate a|) + ENNReal.ofReal ((2 * b) ^ 4) * ‖(w : ℂ)‖ₑ
  have hδ : δ < ⊤ := by
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top⟩
  have h := (H Q z hz s d hd).trans
    (planeMarkedOrder_le_of_pinned Q R (zero_le_one.trans hR) 1 s M hM hM₀ δ (HP a ha w z hz))
  exact h.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hδ)
    (ENNReal.pow_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hδ))))

/-- On a common small-prefix ball, the complete uncollected child
envelope gives a finite Wick mass jointly over all insertion counts.
The two low readout degrees use the same radius. -/
theorem secondCompleteChildEnvelope_jointWickMass_finite :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ d : ℕ, d ≤ 1 →
      (∑' s : ℕ, ∑' i, planeSecondWickMass (secondCompleteChildEnvelope a w z) z s d i) < ⊤ := by
  obtain ⟨R, hR, M, hM, hM₀, H⟩ := planeSecondWickMass_order_le_resolved
  let b := R * Real.exp 1
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le hR (Real.one_le_exp zero_le_one)
  obtain ⟨r, C, hr, hC, HP⟩ := secondCompleteChildEnvelope_pinned_le b hb 1
  let G : ℝ := 8 * ∑' x, M x
  have hG : 0 ≤ G := mul_nonneg (by norm_num) (tsum_nonneg hM₀)
  let D := C + (2 * b) ^ 4
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let T := 1 + 8 * G * D
  have hT : 0 < T := by dsimp only [T]; positivity
  refine ⟨min r T⁻¹, lt_min hr (inv_pos.mpr hT), fun a w ha hw z hz d hd => ?_⟩
  let η := max |bareCoordinate a| |w|
  have hη : 0 ≤ η := (abs_nonneg _).trans (le_max_left _ _)
  let δ := ENNReal.ofReal (D * η)
  let Q := secondCompleteChildEnvelope a w z
  have hpin (g : Leg) :
      (∑' S : {S : Finset Leg // g ∈ S}, planeMomentSupportActivity Q b 1 S.val) ≤ δ := by
    refine (HP a (ha.trans (min_le_left _ _)) w z hz g).trans ?_
    rw [← ofReal_norm (w : ℂ), Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [D]
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hC)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  have hsmall : 4 * (ENNReal.ofReal G * δ) ≤ 1 / 2 := by
    apply ennreal_small_of_real hG
    have hηT : η ≤ 1 / T := by
      rw [one_div]
      exact max_le (ha.trans (min_le_right _ _)) (hw.trans (min_le_right _ _))
    have h := (le_div_iff₀ hT).mp hηT
    dsimp only [T] at h
    nlinarith only [h, hη]
  exact ((ENNReal.tsum_le_tsum fun s => H Q z hz s d hd).trans
    (planeMarkedSeries_le_of_pinned Q R (zero_le_one.trans hR) 1 M hM hM₀ δ hpin hsmall)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top)

end TiltedIsing.Impl.Reference.GMT17Printed
