-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPointTests
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPointBounds
import all TiltedIsing.Impl.Reference.GMT17PrintedTopProbeDensity
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeReadouts
import all TiltedIsing.Impl.Reference.GMT17PrintedTopRootedMass
import all TiltedIsing.Impl.Reference.GMT17PrintedTopBareOrdering
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeOrder
import Mathlib.Tactic

/-! # The tested native second point series before summing the parent data -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ENNReal

/-- Absolute mass over the joint rooted word, parent valence and internal
positions in the first inner shell. The moment is on each datum before the
parent sums are taken. The unary quartic requires at least six incoming
legs and is charged to the high-degree budget. -/
theorem secondPreparedPoint_jointMass_le :
    ∃ r C C₆ G : ℝ, 0 < r ∧ 0 ≤ C ∧ 0 ≤ C₆ ∧ 0 ≤ G ∧
      ∀ a : ℝ, |bareCoordinate a| ≤ r →
      let P := planeBare a + planeFastContribution 0 (planeBare a)
      let K := planePrepared P
      let z := planeRatio P
      (∑' s : ℕ, ∑' i, planeSecondWickMass K z s 0 i) ≤
        ENNReal.ofReal (8 * C * |bareCoordinate a|) ∧
      (∑' s : ℕ, ∑' i, planeSecondWickMass K z s 1 i) ≤
        ENNReal.ofReal ((4 * C₆ + 32 * G * C ^ 2) * |bareCoordinate a| ^ 2) := by
  obtain ⟨R, hR, M, hM, hM₀, H⟩ := planeSecondWickMass_order_le
  let b := R * Real.exp 1
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le hR (Real.one_le_exp zero_le_one)
  obtain ⟨r, C, hr, hC, hP⟩ := secondPreparedKernel_pinned_support_mass_le b hb 1
  obtain ⟨r₆, C₆, hr₆, hC₆, hP₆⟩ := secondPreparedHighPart_pinned_support_mass_le b hb 1
  let G := 8 * ∑' x, M x
  have hG : 0 ≤ G := mul_nonneg (by norm_num) (tsum_nonneg hM₀)
  let L := 1 + 8 * G * C
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨min r (min r₆ L⁻¹), C, C₆, G, lt_min hr (lt_min hr₆ (inv_pos.mpr hL)),
    hC, hC₆, hG, ?_⟩
  intro a ha P K z
  let v := |bareCoordinate a|
  let δ := ENNReal.ofReal (C * v)
  let δ₆ := ENNReal.ofReal (C₆ * v ^ 2)
  obtain ⟨hz, hpin⟩ := hP a (ha.trans (min_le_left _ _))
  have hpin₆ := hP₆ a ((ha.trans (min_le_right _ _)).trans (min_le_left _ _)) hz
  have hK : PlaneAlternating K := by
    apply planePrepared_alternating_of_alternating
    intro d w σ
    dsimp only [P, Pi.add_apply]
    rw [planeBare_top_alternating, planeFastContribution_top_alternating]
    exact (mul_add _ _ _).symm
  have hsmall : 4 * (ENNReal.ofReal G * δ) ≤ 1 / 2 := by
    apply ennreal_small_of_real hG
    have hv : v ≤ 1 / L := by
      rw [one_div]
      exact (ha.trans (min_le_right _ _)).trans (min_le_right _ _)
    have hh := (le_div_iff₀ hL).mp hv
    dsimp only [L] at hh
    nlinarith only [hh, abs_nonneg (bareCoordinate a)]
  constructor
  · refine (ENNReal.tsum_le_tsum fun s => H K hK z hz s 0 (by omega)).trans ?_
    rw [show 8 * C * v = 8 * (C * v) by ring,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact planeMarkedSeries_le_of_pinned K R (zero_le_one.trans hR) 1 M hM hM₀ δ hpin hsmall
  · have h₀ : (∑' i, planeSecondWickMass K z 0 1 i) ≤ 4 * δ₆ := by
      have he : planeSecondWickMass K z 0 1 = planeSecondWickMass (planeHighPart K) z 0 1 := by
        funext ⟨w, D⟩
        exact planeSecondWickMass_unary_quartic_eq_highPart K z w D
      rw [he]
      refine (H (planeHighPart K) (planeHighPart_alternating_of_alternating hK) z hz 0 1 le_rfl).trans ?_
      simpa only [pow_zero, mul_one] using
        planeMarkedOrder_le_of_pinned (planeHighPart K) R (zero_le_one.trans hR)
          1 0 M hM hM₀ δ₆ hpin₆
    have h₁ : (∑' s : ℕ, ∑' i, planeSecondWickMass K z (s + 1) 1 i) ≤
        32 * ENNReal.ofReal G * δ ^ 2 :=
      (ENNReal.tsum_le_tsum fun s => H K hK z hz (s + 1) 1 le_rfl).trans
        (planeMarkedBranching_le_of_pinned K R (zero_le_one.trans hR) 1 M hM hM₀ δ hpin hsmall)
    rw [tsum_eq_zero_add' ENNReal.summable]
    refine (add_le_add h₀ h₁).trans_eq ?_
    dsimp only [δ, δ₆]
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_pow (by positivity : 0 ≤ C * v),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 32 * G),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

/-- A complete point datum, with the ordered external Fourier weight
and both the insertion and external permutations counted. -/
noncomputable def secondOrderedWickSymbol (K : PlaneKernel) (z : ℂ)
    {d : ℕ} (c : Fin (2 * (d + 1)) → Fin 4)
    (i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d)
    (k : Fin (2 * (d + 1)) → Momentum) : ℂ :=
  ((2 * (d + 1)).factorial : ℂ) *
    (topProbeWeight c k i.2.1 * (∏ j, fermiPhase (i.2.1.val j).2 (i.2.1.val j).1)) *
      (((i.1 + 1).factorial : ℂ)⁻¹ *
        planeWickTerm (planeCovariance 1 z) K i.2.1.val i.2.2)

private theorem enorm_secondOrderedWickSymbol_le (K : PlaneKernel) (z : ℂ)
    {d : ℕ} (c : Fin (2 * (d + 1)) → Fin 4)
    (i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d)
    (k : Fin (2 * (d + 1)) → Momentum) :
    ‖secondOrderedWickSymbol K z c i k‖ₑ ≤
      ((2 * (d + 1)).factorial : ℝ≥0∞) * planeSecondWickMass K z i.1 d i.2 := by
  obtain ⟨s, w, D⟩ := i
  have hp : ‖topProbeWeight c k w * ∏ j, fermiPhase (w.val j).2 (w.val j).1‖ ≤
      planeTopSupportMoment (Finset.univ.biUnion (planeTopDatumSupport D w.val)) := by
    rw [norm_mul, norm_prod]
    simp only [norm_fermiPhase_eq_one, Finset.prod_const_one, mul_one]
    exact (norm_topProbeWeight_le_one c k w).trans (by unfold planeTopSupportMoment; exact le_add_of_nonneg_right (by positivity))
  have hF : ‖((s + 1).factorial : ℂ)⁻¹‖ₑ = ((s + 1).factorial : ℝ≥0∞)⁻¹ := by
    rw [← ofReal_norm, norm_inv, Complex.norm_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast]
  let W := topProbeWeight c k w * ∏ j, fermiPhase (w.val j).2 (w.val j).1
  let T := planeWickTerm (planeCovariance 1 z) K w.val D
  let P := planeTopSupportMoment (Finset.univ.biUnion (planeTopDatumSupport D w.val))
  change ‖((2 * (d + 1)).factorial : ℂ) * W * (((s + 1).factorial : ℂ)⁻¹ * T)‖ₑ ≤
    ((2 * (d + 1)).factorial : ℝ≥0∞) *
      (((s + 1).factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal ‖T‖ * ENNReal.ofReal P)
  rw [enorm_mul (((2 * (d + 1)).factorial : ℂ) * W), enorm_mul ((2 * (d + 1)).factorial : ℂ) W,
    enorm_mul ((↑(s + 1).factorial : ℂ)⁻¹) T, hF, ← ofReal_norm W, ofReal_norm T,
    ← ofReal_norm ((2 * (d + 1)).factorial : ℂ), Complex.norm_natCast, ENNReal.ofReal_natCast]
  refine (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hp)) le_rfl).trans_eq ?_
  ac_rfl

/-- The complete spatial datum and retained word of one second-shell parent
range over a countable index. -/
theorem secondOrderedWickIndex_countable (d : ℕ) :
    Countable (Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d) := by
  let wickCount (s : ℕ) : Countable (PlaneWickDatum s d) := by
    let e (D : PlaneWickDatum s d) :
        Σ degree : Fin s → ℕ, Σ external : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
          {b : PlaneSlot degree // b ∉ Set.range external} → Leg :=
      ⟨D.degree, D.external, D.internal⟩
    apply Function.Injective.countable (f := e)
    rintro ⟨degree, external, internal⟩ ⟨degree', external', internal'⟩ he
    cases he
    rfl
  infer_instance

/-- The ordered Wick symbol on each datum is continuous in its probe momenta. -/
theorem continuous_secondOrderedWickSymbol (K : PlaneKernel) (z : ℂ)
    {d : ℕ} (c : Fin (2 * (d + 1)) → Fin 4)
    (i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d) :
    Continuous (secondOrderedWickSymbol K z c i) :=
  (continuous_const.mul ((continuous_topProbeWeight c i.2.1).mul
    continuous_const)).mul continuous_const

/-- The momentum dependence in a fixed ordered point datum is a Fourier
character. Its norm equals the norm of the datum at zero momenta. -/
theorem norm_secondOrderedWickSymbol_eq_at_zero (K : PlaneKernel) (z : ℂ)
    {d : ℕ} (c : Fin (2 * (d + 1)) → Fin 4)
    (i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d)
    (k : Fin (2 * (d + 1)) → Momentum) :
    ‖secondOrderedWickSymbol K z c i k‖ = ‖secondOrderedWickSymbol K z c i 0‖ := by
  classical
  simp only [secondOrderedWickSymbol, topProbeWeight, norm_mul]
  split_ifs
  · simp only [norm_prod, norm_positionCharacter, Finset.prod_const_one]
  · rfl

/-- A finite joint point mass allows the signed exchange of the test,
the rooted external words and all internal data of the second shell. -/
theorem secondPointFast_test_hasSum_of_jointMass (K : PlaneKernel) (z : ℂ)
    {d : ℕ} (q : Probe 2 (2 * (d + 1)))
    (h : (∑' s : ℕ, ∑' i, planeSecondWickMass K z s d i) < ⊤) :
    HasSum (fun i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d =>
      torusPairing q (secondOrderedWickSymbol K z q.color i))
      (torusPairing q (topNativeOrderedDensity (secondPointFast K z 0) q.color)) := by
  let dCount := secondOrderedWickIndex_countable d
  let f (i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d) :=
    ((2 * (d + 1)).factorial : ℝ≥0∞) * planeSecondWickMass K z i.1 d i.2
  have hf : (∑' i, f i) < ⊤ := by
    simp only [f, ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_sigma' (fun i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d =>
      planeSecondWickMass K z i.1 d i.2)]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) h
  have hf' := ENNReal.summable_toReal hf.ne
  let F := secondOrderedWickSymbol K z q.color
  have hF (i) : Continuous (F i) := continuous_secondOrderedWickSymbol K z q.color i
  have hb (i k) : ‖F i k‖ ≤ (f i).toReal := by
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono ((ENNReal.le_tsum i).trans_lt hf).ne
      (enorm_secondOrderedWickSymbol_le K z q.color i k)
  have ht := torusPairing_hasSum_of_norm_bound q F hF hf' hb
  suffices hDensity : (fun k => ∑' i, F i k) =
      topNativeOrderedDensity (secondPointFast K z 0) q.color by
    exact (congrArg (torusPairing q) hDensity) ▸ ht
  funext k
  let E : (Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d) ≃
      RootedTopWord d × (Σ s, PlaneWickDatum (s + 1) d) :=
    ⟨fun i => (i.2.1, ⟨i.1, i.2.2⟩), fun i => ⟨i.2.1, i.1, i.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let g (x : RootedTopWord d × (Σ s, PlaneWickDatum (s + 1) d)) := F (E.symm x) k
  have hg := (hf'.of_norm_bounded (fun i => hb i k)).norm.comp_injective E.symm.injective
  change Summable (fun x => ‖g x‖) at hg
  rw [show (∑' i, F i k) = ∑' x, g x from (E.symm.tsum_eq (fun i => F i k)).symm,
    hg.of_norm.tsum_prod' (fun w => (hg.prod_factor w).of_norm)]
  unfold topNativeOrderedDensity
  rw [← tsum_mul_left]
  apply tsum_congr
  intro w
  have hw : Summable (fun i => ‖g (w, i)‖) := hg.prod_factor w
  rw [hw.of_norm.tsum_sigma]
  unfold secondPointFast
  rw [← mul_assoc, ← tsum_mul_left]
  apply tsum_congr
  intro s
  rw [← mul_assoc, ← tsum_mul_left]
  apply tsum_congr
  intro D
  change secondOrderedWickSymbol K z q.color ⟨s, w, D⟩ k = _
  simp only [secondOrderedWickSymbol, Nat.add_zero]
  ring

/-- In the quadratic and quartic sectors the actual normalized point
predecessor has an absolutely summable signed datum expansion on every
admissible second-shell probe. -/
theorem secondPreparedPoint_test_hasSum :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r →
      ∀ d ≤ 1, ∀ q : Probe 2 (2 * (d + 1)),
      let P := planeBare a + planeFastContribution 0 (planeBare a)
      let K := planePrepared P
      let z := planeRatio P
      HasSum (fun i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d =>
        torusPairing q (secondOrderedWickSymbol K z q.color i))
        (torusPairing q (topNativeOrderedDensity (secondPointFast K z 0) q.color)) := by
  obtain ⟨r, C, C₆, G, hr, _, _, _, H⟩ := secondPreparedPoint_jointMass_le
  refine ⟨r, hr, fun a ha d hd q => ?_⟩
  obtain ⟨h₂, h₄⟩ := H a ha
  interval_cases d
  · exact secondPointFast_test_hasSum_of_jointMass _ _ q (h₂.trans_lt ENNReal.ofReal_lt_top)
  · exact secondPointFast_test_hasSum_of_jointMass _ _ q (h₄.trans_lt ENNReal.ofReal_lt_top)

end TiltedIsing.Impl.Reference.GMT17Printed
