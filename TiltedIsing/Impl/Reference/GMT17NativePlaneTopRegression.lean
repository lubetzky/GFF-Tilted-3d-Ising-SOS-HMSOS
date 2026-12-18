-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowExhaustion
public import TiltedIsing.Impl.Reference.GMT17NativeTopClippedReadout
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopWeightedReadout
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopReadoutLimits
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowExhaustion
import Mathlib.Tactic

/-! # The first-step period limit from the signed window transport

This comparison isolates the coefficient transport at fixed window
and insertion order. The two spatial tails and summation over the
orders use the compiled plane and regulated majorants.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Filter Topology

private theorem topWeightedOrders_hasSum_of_majorant {ι : Type*} {m : ℕ}
    (a : ℝ) {ρ : ℝ} (ha : |bareCoordinate a| ≤ ρ)
    (probe : ι → Fin (2 * (m + 1)) → Leg) (weight : ι → ℂ) (k : ℕ)
    (hzero : ∀ i : PlaneTopReadoutDatum ι m, planeWickBarePower i.2.2 < k →
      planeTopReadoutDatumCoeff probe weight i = 0)
    (hmajor : Summable (fun i : PlaneTopReadoutDatum ι m =>
      ρ ^ (planeWickBarePower i.2.2 - k) * ‖planeTopReadoutDatumCoeff probe weight i‖)) :
    HasSum (fun s => ∑' x, weight x * planeRawConnectedOrder 0 (planeBare a) s m (probe x))
      (∑' x, weight x * planeFastContribution 0 (planeBare a) m (probe x)) := by
  let F (i : PlaneTopReadoutDatum ι m) :=
    (bareCoordinate a : ℂ) ^ planeWickBarePower i.2.2 *
      planeTopReadoutDatumCoeff probe weight i
  have hs : Summable F := by
    apply Summable.of_norm
    refine (hmajor.mul_left (ρ ^ k)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro i
    by_cases h : planeWickBarePower i.2.2 < k
    · simp [F, hzero i h]
    · dsimp only [F]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, ← pow_add,
        show k + (planeWickBarePower i.2.2 - k) = planeWickBarePower i.2.2 by omega]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha _) (norm_nonneg _)
  let E : (Σ s : ℕ, ι × PlaneWickDatum (s + 1) m) ≃ PlaneTopReadoutDatum ι m :=
    { toFun := fun i => (i.2.1, ⟨i.1, i.2.2⟩)
      invFun := fun i => ⟨i.2.1, i.1, i.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hE : HasSum (fun i => F (E i)) (∑' i, F i) := E.hasSum_iff.mpr hs.hasSum
  have hrow (s : ℕ) (i : ι × PlaneWickDatum (s + 1) m) :
      F (E ⟨s, i⟩) = planeTopWeightedWickDatum a probe weight s i := by
    change (bareCoordinate a : ℂ) ^ planeWickBarePower i.2 *
      planeTopReadoutDatumCoeff probe weight (i.1, ⟨s, i.2⟩) = _
    simp only [planeTopWeightedWickDatum, planeTopReadoutDatumCoeff, planeTopWickTerm_factor]
    ring
  rw [← topWeightedDatum_tsum_eq_of_summable probe weight a hs]
  apply hE.sigma
  intro s
  have ht : Summable (fun i : ι × PlaneWickDatum (s + 1) m => F (E ⟨s, i⟩)) :=
    hE.summable.sigma_factor s
  convert ht.hasSum using 1
  rw [ht.tsum_prod]
  apply tsum_congr
  intro x
  simp_rw [hrow]
  exact (planeTopWickProbeFiber a probe weight s x).symm

private theorem tendsto_of_signed_window_comparison
    {A : Type*} [NormedAddCommGroup A] {f : ℕ → A} {g : ℕ → ℝ → A} {p : ℝ → A} {L : A}
    {M : ℝ} (hM : 0 ≤ M)
    (herr : ∀ n d, 0 ≤ d → ‖f n - g n d‖ ≤ M / (1 + d))
    (hplane : Tendsto p atTop (𝓝 L))
    (hfinite : ∀ d > (2 : ℝ), Tendsto (g · d) atTop (𝓝 (p d))) :
    Tendsto f atTop (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : ∀ᶠ d : ℝ in atTop, dist (p d) L < ε / 3 :=
    Metric.tendsto_nhds.mp hplane _ (by positivity)
  obtain ⟨d, hd, hp⟩ := ((eventually_gt_atTop (max 2 (3 * M / ε))).and hp).exists
  have hd₂ : 2 < d := (le_max_left ..).trans_lt hd
  have hsmall : M / (1 + d) < ε / 3 := by
    have hdM := (le_max_right (2 : ℝ) (3 * M / ε)).trans_lt hd
    have hscaled := (div_lt_iff₀ hε).mp hdM
    apply (div_lt_iff₀ (by linarith)).mpr
    linarith
  filter_upwards [Metric.tendsto_nhds.mp (hfinite d hd₂) (ε / 3) (by positivity)] with n hn
  have hclip : dist (f n) (g n d) < ε / 3 :=
    (by rw [dist_eq_norm]; exact herr n d (by linarith) :
      dist (f n) (g n d) ≤ M / (1 + d)).trans_lt hsmall
  linarith [dist_triangle (f n) (g n d) L, dist_triangle (g n d) (p d) L]

/-- The clipped plane fast pair in the bare coordinate used by the
finite action. -/
noncomputable def planeTopClippedFastPair (v : ℝ) (s : ℕ) (d : ℝ) : ℂ × ℂ :=
  let a := plaquetteParameter v
  (planeTopClippedProbeOrder (m := 1) a planeTopQuarticProbe planeTopQuarticWeight s d,
    planeTopClippedProbeOrder (m := 0) a planeTopKineticProbe planeTopKineticWeight s d)

/-- The uncontracted bare term contributes at the first insertion,
with zero kinetic readout. For windows wider than two lattice steps
the entire single plaquette is included. -/
noncomputable def planeTopBareCarry (v : ℝ) (s : ℕ) : ℂ × ℂ :=
  (if s = 0 then (v : ℂ) else 0, 0)

private theorem planeTopBareCarry_hasSum (v : ℝ) :
    HasSum (planeTopBareCarry v) ((v : ℂ), 0) := by
  exact hasSum_single 0
    (fun n hn => by simp [planeTopBareCarry, hn])

private noncomputable def planeTopOrderFastPair (a : ℝ) (s : ℕ) : ℂ × ℂ :=
  (∑' x, planeTopQuarticWeight x * planeRawConnectedOrder 0 (planeBare a) s 1 (planeTopQuarticProbe x),
    ∑' x, planeTopKineticWeight x * planeRawConnectedOrder 0 (planeBare a) s 0 (planeTopKineticProbe x))

private noncomputable def planeTopOrderPair (v : ℝ) (a : ℝ) : ℕ → ℂ × ℂ
  | 0 => 0
  | s + 1 => planeTopBareCarry v s + planeTopOrderFastPair a s

private theorem tsum_zero_cons (F : ℕ → ℂ) (h : Summable F) :
    (∑' k, match k with | 0 => (0 : ℂ) | s + 1 => F s) = ∑' s, F s := by
  let G : ℕ → ℂ
    | 0 => 0
    | s + 1 => F s
  exact (tsum_eq_zero_add' (f := G) h).trans (zero_add _)

private theorem planeTopOrderPair_tsum_of_majorants (v a ρ : ℝ) (hρ : 0 < ρ)
    (ha : |bareCoordinate a| ≤ ρ)
    (hK : Summable (fun i : PlaneTopReadoutDatum Position 0 =>
      ρ ^ (planeWickBarePower i.2.2 - 1) *
        ‖planeTopReadoutDatumCoeff planeTopKineticProbe planeTopKineticWeight i‖))
    (hQ : Summable (fun i : PlaneTopReadoutDatum PlaneTopQuarticProbe 1 =>
      ρ ^ (planeWickBarePower i.2.2 - 2) *
        ‖planeTopReadoutDatumCoeff planeTopQuarticProbe planeTopQuarticWeight i‖)) :
    ((∑' k, (planeTopOrderPair v a k).1), (∑' k, (planeTopOrderPair v a k).2)) =
      ((v : ℂ) + planeEll (planeFastContribution 0 (planeBare a)),
        planeRatio (planeFastContribution 0 (planeBare a))) := by
  have hq := topWeightedOrders_hasSum_of_majorant (m := 1) a ha
    planeTopQuarticProbe planeTopQuarticWeight 2 planeTopQuarticProbe_zero_of_lt hQ
  have hz := topWeightedOrders_hasSum_of_majorant (m := 0) a ha
    planeTopKineticProbe planeTopKineticWeight 1 planeTopKineticProbe_zero_of_lt hK
  rw [← planeEll_eq_topProbe_of_summable _ (planeTopQuarticProbe_summable_of_majorant a ρ hρ ha hQ)]
    at hq
  rw [← planeRatio_eq_topProbe] at hz
  let P (s : ℕ) := planeTopBareCarry v s + planeTopOrderFastPair a s
  have hs : HasSum P (((v : ℂ), 0) +
        (planeEll (planeFastContribution 0 (planeBare a)),
          planeRatio (planeFastContribution 0 (planeBare a)))) :=
    (planeTopBareCarry_hasSum v).add (hq.prodMk hz)
  have hfst : HasSum (fun s => (P s).1)
      ((v : ℂ) + planeEll (planeFastContribution 0 (planeBare a))) :=
    hs.map (AddMonoidHom.fst ℂ ℂ) continuous_fst
  have hsnd : HasSum (fun s => (P s).2) (planeRatio (planeFastContribution 0 (planeBare a))) := by
    have hp := hs.map (AddMonoidHom.snd ℂ ℂ) continuous_snd
    change HasSum (fun s => (P s).2) (0 + planeRatio (planeFastContribution 0 (planeBare a))) at hp
    simpa only [zero_add] using hp
  apply Prod.ext
  · have he : (∑' k, (planeTopOrderPair v a k).1) =
        ∑' k, match k with | 0 => (0 : ℂ) | s + 1 => (P s).1 :=
      tsum_congr (fun k => by cases k <;> rfl)
    exact he.trans ((tsum_zero_cons _ hfst.summable).trans hfst.tsum_eq)
  · have he : (∑' k, (planeTopOrderPair v a k).2) =
        ∑' k, match k with | 0 => (0 : ℂ) | s + 1 => (P s).2 :=
      tsum_congr (fun k => by cases k <;> rfl)
    exact he.trans ((tsum_zero_cons _ hsnd.summable).trans hsnd.tsum_eq)

/-- Once the fixed-window signed transport has been identified, the
actual vacuum-normalized finite pair tends to the bare carry plus
the measured plane fast readouts on one period-independent interval. -/
theorem topPair_tendsto_plane_of_window_transport :
    ∃ r : ℝ, 0 < r ∧ ∀ v : ℝ, |v| < r →
      (∀ (s : ℕ) (d : ℝ), 2 < d → Tendsto (fun n => topClippedPair n v s d) atTop
        (𝓝 (planeTopBareCarry v s + planeTopClippedFastPair v s d))) →
      Tendsto (fun n => (ell n (finitePotential n v 1), ratio n (finitePotential n v 1))) atTop
        (𝓝 ((v : ℂ) + planeEll (planeFastContribution 0 (planeBare (plaquetteParameter v))),
          planeRatio (planeFastContribution 0 (planeBare (plaquetteParameter v))))) := by
  obtain ⟨B, r₁, hB, hr₁, herr⟩ := topClippedPair_error
  obtain ⟨r₂, hr₂, hlim⟩ := topPair_tendsto_of_order_limits
  obtain ⟨ρ, hρ, hK, hQ⟩ := planeTopReadouts_has_summable_majorants
  refine ⟨min (min r₁ r₂) (min ρ 1), lt_min (lt_min hr₁ hr₂) (lt_min hρ one_pos),
    fun v hv htr => ?_⟩
  have hv₁ := hv.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hv₂ := hv.trans_le ((min_le_left ..).trans (min_le_right ..))
  have hvρ := hv.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hvsmall : |v| < 1 := hv.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hv32 : v < 32 := (le_abs_self v).trans_lt (by linarith)
  let a := plaquetteParameter v
  have ha : |bareCoordinate a| < ρ := by
    rw [show bareCoordinate a = v from bareCoordinate_plaquetteParameter hv32]
    exact hvρ
  have hP (s : ℕ) : Tendsto
      (fun n => let Y := nativeLogCoefficient n 0 (barePotential n v) (s + 1)
        (ell n Y, ratio n Y)) atTop (𝓝 (planeTopOrderPair v a (s + 1))) := by
    have hq := planeTopClippedQuartic_tendsto_of_majorant a ha.le s hQ
    have hz := planeTopClippedProbeOrder_tendsto_of_summable (m := 0)
      a planeTopKineticProbe planeTopKineticWeight s
      (planeTopWeightedWickDatum_summable_of_majorant (m := 0) a ha.le
        planeTopKineticProbe planeTopKineticWeight 1 s planeTopKineticProbe_zero_of_lt hK)
    have hp : Tendsto (fun d => planeTopBareCarry v s + planeTopClippedFastPair v s d)
        atTop (𝓝 (planeTopOrderPair v a (s + 1))) := tendsto_const_nhds.add (hq.prodMk_nhds hz)
    exact tendsto_of_signed_window_comparison (by positivity : 0 ≤ B * |v| * (1 / 2 : ℝ) ^ s)
      (fun n d hd => herr n v hv₁ s d hd) hp (htr s)
  have hp (k : ℕ) : Tendsto
      (fun n => let Y := nativeLogCoefficient n 0 (barePotential n v) k
        (ell n Y, ratio n Y)) atTop (𝓝 (planeTopOrderPair v a k)) := by
    cases k with
    | zero =>
      have h0 (n : ℕ) : nativeLogCoefficient n 0 (barePotential n v) 0 = 0 := by
        simp [nativeLogCoefficient, TiltedIsing.Impl.RG.firstSourceOrdinaryLogCoefficient]
      simp only [planeTopOrderPair, h0, ell_zero, ratio_zero]
      exact tendsto_const_nhds
    | succ s => exact hP s
  have hf := hlim v hv₂ (planeTopOrderPair v a) hp
  rw [planeTopOrderPair_tsum_of_majorants v a ρ hρ ha.le hK hQ] at hf
  exact hf

end TiltedIsing.Impl.Reference.GMT17Native
