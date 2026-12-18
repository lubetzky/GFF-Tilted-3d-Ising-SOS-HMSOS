-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectionWickMass
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPointFubini
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectionWickMass
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMass
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPointBounds
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPointSeries
import all TiltedIsing.Impl.Reference.GMT17PrintedTopProbeDensity
import Mathlib.Tactic

/-! # Absolute sums through the inherited projection fibers of a parent -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native
open scoped ENNReal

private theorem secondResolvedChildMass_le (I : ℕ → Type)
    (u : ∀ d, I d → Fin (2 * (d + 1)) → Leg) (A : ∀ d, I d → ℝ≥0∞)
    (d : ℕ) (w : Fin (2 * (d + 1)) → Leg) :
    secondResolvedChildMass I u A d w ≤ ∑' t, A d t := by
  unfold secondResolvedChildMass
  rw [ENNReal.tsum_prod']
  apply ENNReal.tsum_le_tsum
  intro t
  let x := (w 0).1 - (u d t 0).1
  have hx (y : Position) (hy : translateResolvedWord (u d t) y = w) : y = x := by
    have h0 := congrArg (fun v : Fin (2 * (d + 1)) → Leg => (v 0).1) hy
    change (u d t 0).1 + y = (w 0).1 at h0
    rw [add_comm] at h0
    exact eq_sub_of_add_eq h0
  rw [tsum_eq_single x]
  · split_ifs <;> simp
  · intro y hy
    simp only [ite_eq_right (fun h => hy (hx y h))]

private theorem secondInheritedRemainderCoefficient_mass_finite :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ m, (∑' t, ‖secondInheritedRemainderCoefficient a z m t‖ₑ) < ⊤ := by
  obtain ⟨r, C, hr, _, H⟩ := secondInheritedRemainder_mass_le 2 (by norm_num) 0
  refine ⟨r, hr, fun a ha z hz m => ?_⟩
  let B (d : ℕ) := ∑' u : TopCanonicalPlacement d,
    ∑ j : Fin (secondRemainderTermCount d), ENNReal.ofReal ((2 : ℝ) ^ (2 * (d + 1))) *
      ‖topPlacedCoefficient a u * secondRemainderTermWeight d
        (topContourPlacementDatum u.1.2 u.2).1.val j‖ₑ
  have hB : (∑' d, B d) ≤ ENNReal.ofReal (C * |bareCoordinate a|) := by
    simpa only [B, pow_zero, mul_one] using H a ha
  refine ((show (∑' t, ‖secondInheritedRemainderCoefficient a z m t‖ₑ) ≤ B m from ?_).trans
    ((ENNReal.le_tsum m).trans hB)).trans_lt ENNReal.ofReal_lt_top
  rw [ENNReal.tsum_prod']
  apply ENNReal.tsum_le_tsum
  intro u
  rw [tsum_fintype]
  apply Finset.sum_le_sum
  intro j _
  unfold secondInheritedRemainderCoefficient
  rw [enorm_mul]
  exact mul_le_mul' (secondRescaleEven_enorm_le z hz m) le_rfl

/-- Inherited placements whose projected and translated child word equals
the specified ordered point word. -/
abbrev SecondInheritedPointFiber (d : ℕ) (w : Fin (2 * (d + 1)) → Leg) :=
  {t : SecondInheritedRemainderIndex d × Position //
    translateResolvedWord (secondInheritedRemainderWord d t.1) t.2 = w}

/-- Strip the external Fermi phases from the resolved child coefficient in
the retained coordinates. After translating a child its original phases
gain the same color factors as the projected fields, so the stripped
coefficient has the same weight in every translate. -/
noncomputable def secondInheritedPointCoefficient (a z : ℝ) (d : ℕ)
    (w : Fin (2 * (d + 1)) → Leg) (t : SecondInheritedPointFiber d w) : ℂ :=
  (∏ i, fermiPhase (secondInheritedRemainderWord d t.val.1 i).2
    (secondInheritedRemainderWord d t.val.1 i).1)⁻¹ *
      secondInheritedRemainderCoefficient a z d t.val.1

private theorem secondInheritedPointCoefficient_mass_eq (a z : ℝ) (d : ℕ)
    (w : Fin (2 * (d + 1)) → Leg) :
    (∑' t, ‖secondInheritedPointCoefficient a z d w t‖ₑ) =
      secondResolvedChildMass SecondInheritedRemainderIndex secondInheritedRemainderWord
        (fun d t => ‖secondInheritedRemainderCoefficient a z d t‖ₑ) d w := by
  let f (t : SecondInheritedRemainderIndex d × Position) :=
    ‖secondInheritedRemainderCoefficient a z d t.1‖ₑ
  have he (t : SecondInheritedPointFiber d w) :
      ‖secondInheritedPointCoefficient a z d w t‖ₑ = f t.val := by
    simp only [secondInheritedPointCoefficient, ← ofReal_norm, norm_mul, norm_inv, norm_prod,
      norm_fermiPhase_eq_one, Finset.prod_const_one, inv_one, one_mul, f]
  simp only [he, secondResolvedChildMass]
  let S : Set (SecondInheritedRemainderIndex d × Position) := {q |
    translateResolvedWord (secondInheritedRemainderWord d q.1) q.2 = w}
  change (∑' t : S, f t.val) = _
  rw [tsum_subtype S f]
  apply tsum_congr
  intro q
  by_cases h : q ∈ S
  · have hq : translateResolvedWord (secondInheritedRemainderWord d q.1) q.2 = w := h
    rw [Set.indicator_of_mem h, ite_eq_left hq]
  · have hq : translateResolvedWord (secondInheritedRemainderWord d q.1) q.2 ≠ w := h
    rw [Set.indicator_of_notMem h, ite_eq_right hq]

/-- The phase-stripped inherited projection kernel, with the placement
fiber absolutely convergent on the small interval below. -/
noncomputable def secondInheritedProjectedKernel (a z : ℝ) : PlaneKernel :=
  fun d w => ∑' t, secondInheritedPointCoefficient a z d w t

/-- The full connected parent Wick series with inherited children alone
may be summed before or after collecting their top placement and local
projection indices. In particular both local projections are still
present inside the series on the left. -/
theorem secondInheritedProjection_parent_hasSum :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ d ≤ 1, ∀ (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum),
        let J (i : SecondParentDatum d) := ∀ j : Fin (i.1 + 1),
          SecondInheritedPointFiber (i.2.2.degree j) (secondParentInputWord i j)
        let f (u : Σ i, J i) :=
          secondOrderedWickSymbol (fun _ _ => 1) z c u.1 k *
            ∏ j, secondInheritedPointCoefficient a z (u.1.2.2.degree j)
              (secondParentInputWord u.1 j) (u.2 j)
        Summable (fun u => ‖f u‖) ∧
          HasSum f (∑' i : SecondParentDatum d,
            secondOrderedWickSymbol (secondInheritedProjectedKernel a z) z c i k) := by
  obtain ⟨R, hR, M, hM, hM₀, H⟩ := planeSecondWickMass_order_le_resolved
  let G : ℝ := 8 * ∑' x, M x
  have hG : 0 ≤ G := mul_nonneg (by norm_num) (tsum_nonneg hM₀)
  let b := R * Real.exp 1
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le hR (Real.one_le_exp zero_le_one)
  obtain ⟨r₁, C, hr₁, hC, HP⟩ := secondInheritedRemainderEnvelope_pinned_le b hb 1
  obtain ⟨r₂, hr₂, HA⟩ := secondInheritedRemainderCoefficient_mass_finite
  let L := 1 + 8 * G * C
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨min r₁ (min r₂ L⁻¹), lt_min hr₁ (lt_min hr₂ (inv_pos.mpr hL)), ?_⟩
  intro a ha z hz d hd c k J f
  let δ := ENNReal.ofReal (C * |bareCoordinate a|)
  let Q := secondInheritedRemainderEnvelope a z
  have hsmall : 4 * (ENNReal.ofReal G * δ) ≤ 1 / 2 := by
    have hv := (le_div_iff₀ hL).mp (show |bareCoordinate a| ≤ 1 / L from by
      simpa only [one_div] using (ha.trans (min_le_right _ _)).trans (min_le_right _ _))
    apply ennreal_small_of_real hG
    dsimp only [L] at hv
    nlinarith only [hv, abs_nonneg (bareCoordinate a)]
  have hMass : (∑' s : ℕ, ∑' i, planeSecondWickMass Q z s d i) < ⊤ :=
    ((ENNReal.tsum_le_tsum fun s => H Q z hz s d hd).trans
      (planeMarkedSeries_le_of_pinned Q R (zero_le_one.trans hR) 1 M hM hM₀ δ
        (HP a (ha.trans (min_le_left _ _)) z hz) hsmall)).trans_lt (by finiteness)
  have hF (m : ℕ) (w : Fin (2 * (m + 1)) → Leg) :
      (∑' t, ‖secondInheritedPointCoefficient a z m w t‖ₑ) < ⊤ := by
    rw [secondInheritedPointCoefficient_mass_eq]
    exact (secondResolvedChildMass_le _ _ _ _ _).trans_lt
      (HA a ((ha.trans (min_le_right _ _)).trans (min_le_left _ _)) z hz m)
  have hQ (m : ℕ) (w : Fin (2 * (m + 1)) → Leg) :
      (∑' t, ‖secondInheritedPointCoefficient a z m w t‖ₑ) ≤ ‖Q m w‖ₑ := by
    have hfinite := hF m w
    rw [secondInheritedPointCoefficient_mass_eq] at hfinite ⊢
    let A := secondResolvedChildMass SecondInheritedRemainderIndex secondInheritedRemainderWord
      (fun d t => ‖secondInheritedRemainderCoefficient a z d t‖ₑ) m w
    change A ≤ ‖(A.toReal : ℂ)‖ₑ
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hfinite.ne]
  have hK (m : ℕ) (w : Fin (2 * (m + 1)) → Leg) :
      HasSum (secondInheritedPointCoefficient a z m w) (secondInheritedProjectedKernel a z m w) := by
    have hs := ENNReal.summable_toReal (hF m w).ne
    simp only [toReal_enorm] at hs
    exact hs.of_norm.hasSum
  let h := secondOrderedWickSymbol_hasSum_expanded_of_jointMass _ Q z
    SecondInheritedPointFiber (secondInheritedPointCoefficient a z) hK hQ hMass c k
  exact ⟨h.1, h.2.1⟩

/-- The admissible packet test commutes with the jointly absolute parent
series of inherited projections. The absolute convergence holds for all
root insertion counts together. -/
theorem secondInheritedProjection_torus_hasSum :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ d ≤ 1, ∀ q : Probe 2 (2 * (d + 1)),
        let J (i : SecondParentDatum d) := ∀ j : Fin (i.1 + 1),
          SecondInheritedPointFiber (i.2.2.degree j) (secondParentInputWord i j)
        let term (u : Σ i, J i) (k : Fin (2 * (d + 1)) → Momentum) :=
          secondOrderedWickSymbol (fun _ _ => 1) z q.color u.1 k *
            ∏ j, secondInheritedPointCoefficient a z (u.1.2.2.degree j)
              (secondParentInputWord u.1 j) (u.2 j)
        HasSum (fun u => torusPairing q (term u))
          (torusPairing q (fun k => ∑' i : SecondParentDatum d,
            secondOrderedWickSymbol (secondInheritedProjectedKernel a z) z q.color i k)) := by
  obtain ⟨r, hr, H⟩ := secondInheritedProjection_parent_hasSum
  refine ⟨r, hr, ?_⟩
  intro a ha z hz d hd q J term
  let parentCount : Countable (SecondParentDatum d) := secondOrderedWickIndex_countable d
  let endpointCount : Countable BareEndpoint := bareEndpoint_countable
  let topCount (m : ℕ) : Countable (TopCanonicalPlacement m) :=
    show Countable (Σ t : (Σ s : ℕ, Fin (s + 1) → BareEndpoint), TopContourPlacement t.2 m) from
      inferInstance
  let childCount (i : SecondParentDatum d) : Countable (J i) := by
    dsimp only [J, SecondInheritedPointFiber, SecondInheritedRemainderIndex]
    infer_instance
  have hcont (u : Σ i, J i) : Continuous (term u) :=
    (continuous_secondOrderedWickSymbol _ _ _ _).mul continuous_const
  have hnorm (u : Σ i, J i) (k : Fin (2 * (d + 1)) → Momentum) :
      ‖term u k‖ = ‖term u 0‖ := by
    simp only [term, norm_mul, norm_secondOrderedWickSymbol_eq_at_zero]
  have h := torusPairing_hasSum_of_norm_bound q term hcont
    (H a ha z hz d hd q.color 0).1 (fun u k => (hnorm u k).le)
  have he : (fun k => ∑' u, term u k) = fun k => ∑' i : SecondParentDatum d,
      secondOrderedWickSymbol (secondInheritedProjectedKernel a z) z q.color i k :=
    funext fun k => (H a ha z hz d hd q.color k).2.tsum_eq
  exact (congrArg (torusPairing q) he) ▸ h

end TiltedIsing.Impl.Reference.GMT17Printed
