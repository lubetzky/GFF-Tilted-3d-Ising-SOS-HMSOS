-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetwork
public import TiltedIsing.Impl.RG.JetKernelQuarticTaylorMass
public import TiltedIsing.Impl.RG.JetKernelInitialTaylorRow
import TiltedIsing.Impl.RG.ShortMemorySpatialMoments
import Mathlib.Tactic

/-! # Literal sampling at a fixed spatial rate -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

/-- The spatial sites in the product norm used by the sampling kernel. -/
@[expose] noncomputable def wickSpatialSites {n : ℕ} (s : ℝ) (x : Fin n → ℤ × ℤ) :
    Finset (ℝ × ℝ) := by
  classical
  exact Finset.univ.image (fun i => s • rgIntegerDisplacement (x i))

private theorem wickSpatialSites_card_le {n : ℕ} (s : ℝ) (x : Fin n → ℤ × ℤ) :
    (wickSpatialSites s x).card ≤ n := by
  classical
  exact Finset.card_image_le.trans (by simp)

private theorem wickSpatialSites_diam {n : ℕ} (s : ℝ) (hs : 0 ≤ s) (x : Fin n → ℤ × ℤ) :
    Metric.diam (wickSpatialSites s x : Set (ℝ × ℝ)) = s * jetPositionDiameter x := by
  have hd (i j : Fin n) :
      dist (s • rgIntegerDisplacement (x i)) (s • rgIntegerDisplacement (x j)) =
        s * ‖rgIntegerDisplacement (x i - x j)‖ := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs, jetIntegerDisplacement_sub]
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (mul_nonneg hs (NNReal.coe_nonneg _))
    intro a ha b hb
    change a ∈ wickSpatialSites s x at ha
    change b ∈ wickSpatialSites s x at hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    rw [hd]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr
      (Finset.le_sup (s := Finset.univ)
        (f := fun ij : Fin n × Fin n => ‖rgIntegerDisplacement (x ij.1 - x ij.2)‖₊)
        (b := (i, j)) (Finset.mem_univ _))) hs
  · rcases eq_or_lt_of_le hs with rfl | hs
    · simpa only [zero_mul] using
        (Metric.diam_nonneg (s := (wickSpatialSites 0 x : Set (ℝ × ℝ))))
    rw [← le_div_iff₀' hs]
    have hn : 0 ≤ Metric.diam (wickSpatialSites s x : Set (ℝ × ℝ)) / s := by positivity
    let R : NNReal := ⟨_, hn⟩
    change (jetPositionDiameter x : ℝ) ≤ (R : ℝ)
    apply NNReal.coe_le_coe.mpr
    rw [jetPositionDiameter]
    apply Finset.sup_le
    rintro ⟨i,j⟩ _
    apply NNReal.coe_le_coe.mp
    change ‖rgIntegerDisplacement (x i - x j)‖ ≤
      Metric.diam (wickSpatialSites s x : Set (ℝ × ℝ)) / s
    rw [le_div_iff₀' hs, ← hd]
    exact Metric.dist_le_diam_of_mem (wickSpatialSites s x).finite_toSet.isBounded
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- Up to four fields, the fixed spatial weight agrees exactly with
the diameter exponential used in the literal sampling estimate. -/
theorem wickSpatialLength_sites_eq_of_degree_le_four {n : ℕ} (hn : n ≤ 4)
    (s : ℝ) (hs : 0 ≤ s) (x : Fin n → ℤ × ℤ) :
    wickSpatialLength (wickSpatialSites s x) = Real.sqrt (s * jetPositionDiameter x) := by
  classical
  rw [wickSpatialLength_eq_sqrt_diam _ ((wickSpatialSites_card_le s x).trans hn),
    wickSpatialSites_diam s hs x]

private theorem jetPositionWeight_half_le {n : ℕ} (x : Fin n → ℤ × ℤ)
    (κ s t : ℝ) (hκ : 0 ≤ κ) (ht : t ≤ s / 2) :
    jetPositionWeight κ t x ≤ jetPositionWeight (3 * κ / 4) s x := by
  refine (jetPositionWeight_scale_mono x hκ ht).trans ?_
  unfold jetPositionWeight
  apply Real.exp_le_exp.mpr
  have hq : Real.sqrt (1 / 2 : ℝ) ≤ 3 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have he : s / 2 * (jetPositionDiameter x : ℝ) =
      (1 / 2 : ℝ) * (s * (jetPositionDiameter x : ℝ)) := by ring
  rw [he, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ κ * (3 / 4 * Real.sqrt (s * jetPositionDiameter x)) := by
      gcongr
    _ = _ := by ring

/-- Actual quadratic and quartic Taylor sampling in the same spatial
weight at both scales. Scale shrinkage pays for the Taylor moment.
The bound keeps the full power of the scale gap even after summing
the sample positions in absolute value. -/
theorem wickSpatialSample_mass_le [JetSamplingKernel] :
    ∃ c : ℝ, 0 < c ∧ ∀ (κ : ℝ), 0 < κ → κ ≤ c →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (k : ℕ),
        JetSamplingKernel.Valid D k → ∀ (s : ℝ), 0 < s → infraredScale D k ≤ s / 2 →
        ∀ (n : ℕ), n + 1 ≤ 4 → ∀ (x : RGAnchoredPositionTuple n)
          (j : Fin (n + 1)) (m : JetMultiIndex),
          let t := infraredScale D k
          (∑' y : ℤ × ℤ, ENNReal.ofReal (t ^ m.order * Real.exp (κ *
            wickSpatialLength (wickSpatialSites t (jetTaylorOutput x j y)))) *
            ‖jetTaylorMonomial (x.val j) m * (m.order.factorial : ℂ) *
              jetTaylorSampling D k m.order (x.val j) y‖ₑ) ≤
            ENNReal.ofReal (C * (t / s) ^ m.order *
              Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) := by
  obtain ⟨B, c, hB, hc, hsample⟩ := jetTaylorSampling_output_mass_le
  refine ⟨c, hc, fun κ hκ hκc => ?_⟩
  obtain ⟨M, hM, hmoment⟩ := shortMemory_polynomial_le_stretched_exp (κ / 4) (by positivity)
  refine ⟨2 * B * M, by positivity, ?_⟩
  intro D k hd s hs hts n hn x j m t
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  simp_rw [wickSpatialLength_sites_eq_of_degree_le_four hn t ht.le,
    wickSpatialLength_sites_eq_of_degree_le_four hn s hs.le]
  let d := (jetPositionDiameter x.val : ℝ)
  let P := (t / s) ^ m.order * (s ^ m.order * ‖jetTaylorMonomial (x.val j) m‖) *
    (m.order.factorial : ℝ)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hfac : (m.order.factorial : ℝ) ≤ 2 := by
    exact_mod_cast Nat.factorial_le (show m.order ≤ 2 from m.property)
  have hp : P ≤ (t / s) ^ m.order * (1 + s * d) ^ 2 * 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (jetTaylorMonomial_initial_moment x j m s hs.le)
      (by positivity)) hfac (by positivity) (by positivity)
  have hpow : t ^ m.order = (t / s) ^ m.order * s ^ m.order := by
    rw [← mul_pow, div_mul_cancel₀ _ hs.ne']
  change (∑' y : ℤ × ℤ, ENNReal.ofReal (t ^ m.order *
      jetPositionWeight κ t (jetTaylorOutput x j y)) * _) ≤ _
  calc
    _ = ENNReal.ofReal P *
        ∑' y : ℤ × ℤ, ENNReal.ofReal (jetPositionWeight κ t (jetTaylorOutput x j y)) *
          ‖jetTaylorSampling D k m.order (x.val j) y‖ₑ := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro y
      rw [enorm_mul, enorm_mul, ← ofReal_norm (jetTaylorMonomial _ _),
        ← ofReal_norm (m.order.factorial : ℂ), Complex.norm_natCast,
        ENNReal.ofReal_mul (pow_nonneg ht.le _), hpow, ENNReal.ofReal_mul (by positivity)]
      unfold P
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      ac_rfl
    _ ≤ ENNReal.ofReal ((t / s) ^ m.order * (1 + s * d) ^ 2 * 2) *
        ENNReal.ofReal (B * jetPositionWeight (3 * κ / 4) s x.val) := by
      exact mul_le_mul (ENNReal.ofReal_le_ofReal hp)
        ((hsample D k hd κ hκ.le hκc n x j m.order).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (jetPositionWeight_half_le x.val κ s t hκ.le hts) hB.le)))
        bot_le bot_le
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hm := hmoment (s * d) (by positivity : 0 ≤ s * d)
      calc
        _ ≤ ((t / s) ^ m.order * (M * Real.exp (κ / 4 * Real.sqrt (s * d))) * 2) *
            (B * jetPositionWeight (3 * κ / 4) s x.val) := by
          have hw : 0 ≤ jetPositionWeight (3 * κ / 4) s x.val := Real.exp_nonneg _
          gcongr
        _ = _ := by
          unfold jetPositionWeight
          rw [show κ * Real.sqrt (s * (jetPositionDiameter x.val : ℝ)) =
            κ / 4 * Real.sqrt (s * d) + (3 * κ / 4) * Real.sqrt (s * d) by ring, Real.exp_add]
          ring

/-- The sampled quartic row on the exact ordered support of the fixed trim.
Only the selected output occurrence is integrated against the sampler. -/
theorem wickSpatialQuarticRow_mass_le [JetSamplingKernel] :
    ∃ c : ℝ, 0 < c ∧ ∀ (κ : ℝ), 0 < κ → κ ≤ c →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (k : ℕ),
        JetSamplingKernel.Valid D k → ∀ (s : ℝ), 0 < s → infraredScale D k ≤ s / 2 →
        ∀ (z : RGAnchoredPositionTuple 3) (j : Fin 3) (e : Fin 2),
          let t := infraredScale D k
          (∑' x : RGAnchoredPositionTuple 3, ENNReal.ofReal (t * Real.exp (κ *
            wickSpatialLength (wickSpatialSites t x.val))) *
            ‖(if jetQuarticTelescopeSupport j x.val z then
              jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
                jetTaylorSampling D k 1 (z.val j.succ) (x.val j.succ)
              else 0 : ℂ)‖ₑ) ≤
            ENNReal.ofReal (C * (t / s) *
              Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))) := by
  classical
  obtain ⟨c, hc, h⟩ := wickSpatialSample_mass_le
  refine ⟨c, hc, fun κ hκ hκc => ?_⟩
  obtain ⟨C, hC, hrow⟩ := h κ hκ hκc
  refine ⟨C, hC, ?_⟩
  intro D k hd s hs hts z j e t
  have he : (JetMultiIndex.unit e).order = 1 := by
    fin_cases e <;> norm_num [JetMultiIndex.order, JetMultiIndex.unit]
  have hr := hrow D k hd s hs hts 3 (by norm_num) z j.succ (JetMultiIndex.unit e)
  dsimp only at hr
  simp only [he, pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at hr
  calc
    _ = ∑' x : RGAnchoredPositionTuple 3, if jetQuarticTelescopeSupport j x.val z then
        ENNReal.ofReal (t * Real.exp (κ * wickSpatialLength (wickSpatialSites t x.val))) *
          ‖jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
            jetTaylorSampling D k 1 (z.val j.succ) (x.val j.succ)‖ₑ else 0 := by
      apply tsum_congr
      intro x
      split_ifs <;> simp
    _ ≤ _ := by
      rw [jetQuarticTelescope_tsum]
      have hsite y : jetTaylorOutput z j.succ y j.succ = y := by simp [jetTaylorOutput]
      simpa only [jetQuarticTaylorOutput, hsite] using hr

end TiltedIsing.Impl.RG.Packet3
