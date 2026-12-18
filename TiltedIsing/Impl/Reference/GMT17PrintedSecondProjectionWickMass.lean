-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectionBudget
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondResolvedWickOrders
import Mathlib.Tactic

/-! # Wick mass with inherited placements and local projections unresolved -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG
open scoped ENNReal

/-- The point word and stencil choice are kept separate from the top
endpoint placements and the retained embedding. -/
abbrev SecondInheritedRemainderIndex (d : ℕ) :=
  TopCanonicalPlacement d × Fin (secondRemainderTermCount d)

/-- The point fields of a resolved inherited term in the child's retained
coordinates. The locations before projection remain in the weight. -/
def secondInheritedRemainderWord (d : ℕ) (t : SecondInheritedRemainderIndex d) :
    Fin (2 * (d + 1)) → Leg :=
  secondRemainderTermWord d (topContourPlacementDatum t.1.1.2 t.1.2).1.val t.2

/-- The original signed top contraction multiplied by its inherited
remainder coefficient and the second preparation's field rescaling. -/
noncomputable def secondInheritedRemainderCoefficient (a z : ℝ) (d : ℕ)
    (t : SecondInheritedRemainderIndex d) : ℂ :=
  rescaleEven z d * (topPlacedCoefficient a t.1 *
    secondRemainderTermWeight d (topContourPlacementDatum t.1.1.2 t.1.2).1.val t.2)

private theorem secondRescaleEven_enorm_le (z : ℝ) (hz : ‖(z : ℂ)‖ ≤ 1 / 2) (d : ℕ) :
    ‖rescaleEven z d‖ₑ ≤ ENNReal.ofReal (2 ^ (2 * (d + 1))) := by
  have hz₀ := norm_sub_norm_le (1 : ℂ) (-(z : ℂ))
  rw [norm_one, norm_neg, sub_neg_eq_add] at hz₀
  have hhalf : (1 / 2 : ℝ) ≤ ‖1 + (z : ℂ)‖ := by linarith only [hz, hz₀]
  have hinv : ‖1 + (z : ℂ)‖⁻¹ ≤ 2 := by
    apply inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 2)
    simpa using hhalf
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  rw [rescaleEven, Complex.ofReal_add, Complex.ofReal_one, norm_inv, norm_pow, ← inv_pow]
  exact (pow_le_pow_left₀ (by positivity) hinv _).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))

/-- Charge field normalization to a factor of two in the degree reserve,
while retaining each inherited placement and projection coefficient. -/
theorem secondInheritedRemainder_weighted_le (a z : ℝ) (hz : ‖(z : ℂ)‖ ≤ 1 / 2)
    (b : ℝ) (hb : 0 ≤ b) (p d : ℕ) (t : SecondInheritedRemainderIndex d) :
    ENNReal.ofReal (b ^ (2 * (d + 1)) *
      planeTopSupportMoment (Finset.univ.image (secondInheritedRemainderWord d t)) ^ p) *
      ‖secondInheritedRemainderCoefficient a z d t‖ₑ ≤
    ENNReal.ofReal ((2 * b) ^ (2 * (d + 1)) *
      planeTopSupportMoment (Finset.univ.image (secondInheritedRemainderWord d t)) ^ p) *
      ‖topPlacedCoefficient a t.1 *
        secondRemainderTermWeight d (topContourPlacementDatum t.1.1.2 t.1.2).1.val t.2‖ₑ := by
  let n := 2 * (d + 1)
  let M := planeTopSupportMoment (Finset.univ.image (secondInheritedRemainderWord d t)) ^ p
  let V := ‖topPlacedCoefficient a t.1 *
    secondRemainderTermWeight d (topContourPlacementDatum t.1.1.2 t.1.2).1.val t.2‖ₑ
  change ENNReal.ofReal (b ^ n * M) * ‖rescaleEven z d * _‖ₑ ≤ ENNReal.ofReal ((2 * b) ^ n * M) * V
  rw [enorm_mul, ← mul_assoc]
  refine (mul_le_mul' (mul_le_mul' le_rfl (secondRescaleEven_enorm_le z hz d)) le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by dsimp only [M]; unfold planeTopSupportMoment; positivity)]
  congr 2
  rw [← mul_right_comm, ← mul_pow]
  congr 1
  ring

/-- Positive ordered coefficient envelope before summing the inherited
placements and resolved local projections. -/
noncomputable def secondInheritedRemainderEnvelope (a z : ℝ) : PlaneKernel :=
  fun d w => ((secondResolvedChildMass SecondInheritedRemainderIndex
    secondInheritedRemainderWord (fun d t => ‖secondInheritedRemainderCoefficient a z d t‖ₑ)
    d w).toReal : ℂ)

/-- The same pinned support norm used by the resolved parent Wick bound
controls the inherited child family with every local projection and
top placement still present. -/
theorem secondInheritedRemainderEnvelope_pinned_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ a : ℝ, |bareCoordinate a| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ g : Leg, (∑' S : {S : Finset Leg // g ∈ S},
        planeMomentSupportActivity (secondInheritedRemainderEnvelope a z) b p S.val) ≤
          ENNReal.ofReal (C * |bareCoordinate a|) := by
  obtain ⟨r, C, hr, hC, H⟩ := secondInheritedRemainder_mass_le (4 * b) (by linarith) p
  refine ⟨r, C, hr, hC, fun a ha z hz g => ?_⟩
  refine (secondResolvedChildMass_pinned_le SecondInheritedRemainderIndex
    secondInheritedRemainderWord (fun d t => ‖secondInheritedRemainderCoefficient a z d t‖ₑ)
    b (zero_le_one.trans hb) p g).trans ?_
  refine (ENNReal.tsum_le_tsum fun d => ?_).trans (H a ha)
  rw [ENNReal.tsum_prod']
  apply ENNReal.tsum_le_tsum
  intro u
  rw [tsum_fintype]
  apply Finset.sum_le_sum
  intro j _
  simpa only [show (2 : ℝ) * (2 * b) = 4 * b by ring, secondInheritedRemainderWord] using
    secondInheritedRemainder_weighted_le a z hz (2 * b) (by linarith) p d (u, j)

/-- At each fixed second-shell insertion count, the Wick envelope of
the uncollected inherited projections is finite in both readout degrees.
The same activity radius serves every insertion count. -/
theorem secondInheritedRemainderEnvelope_wickMass_finite :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ s d : ℕ, d ≤ 1 →
      (∑' i, planeSecondWickMass (secondInheritedRemainderEnvelope a z) z s d i) < ⊤ := by
  obtain ⟨R, hR, M, hM, hM₀, H⟩ := planeSecondWickMass_order_le_resolved
  have hb : 1 ≤ R * Real.exp 1 := one_le_mul_of_one_le_of_one_le hR (Real.one_le_exp zero_le_one)
  obtain ⟨r, C, hr, _, HP⟩ := secondInheritedRemainderEnvelope_pinned_le (R * Real.exp 1) hb 1
  refine ⟨r, hr, fun a ha z hz s d hd => ?_⟩
  let Q := secondInheritedRemainderEnvelope a z
  let δ := ENNReal.ofReal (C * |bareCoordinate a|)
  have h := (H Q z hz s d hd).trans
    (planeMarkedOrder_le_of_pinned Q R (zero_le_one.trans hR) 1 s M hM hM₀ δ (HP a ha z hz))
  refine h.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top
    ENNReal.ofReal_lt_top) ?_)
  apply ENNReal.pow_lt_top
  exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ENNReal.ofReal_lt_top)

end TiltedIsing.Impl.Reference.GMT17Printed
