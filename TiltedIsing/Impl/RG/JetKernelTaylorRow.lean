-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimIntegralBound
public import TiltedIsing.Impl.RG.JetKernelTrimMomentBound
import Mathlib.Tactic

/-!
# Weighted rows for the ordered Taylor telescope
 Earlier
occurrences collapse to the anchor, the selected occurrence is sampled,
and later occurrences keep their input positions.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Output tuple of a single sampled telescope term. -/
@[expose] def jetTaylorOutput {n : ℕ} (x : RGAnchoredPositionTuple n)
    (j : Fin (n + 1)) (y : ℤ × ℤ) : Fin (n + 1) → ℤ × ℤ :=
  fun i => if i = j then y else if i.val < j.val then 0 else x.val i

/-- Every unsampled occurrence is an input point or the input anchor. -/
theorem jetTaylorOutput_unsampled {n : ℕ} (x : RGAnchoredPositionTuple n)
    (j i : Fin (n + 1)) (y : ℤ × ℤ) (hi : i ≠ j) :
    jetTaylorOutput x j y i = x.val (if i.val < j.val then 0 else i) := by
  simp only [jetTaylorOutput, if_neg hi]
  split_ifs <;> simp [x.property] <;> rfl

/-- Interpolation and collapsing earlier legs have constant-one
diameter control, uniformly in the number of legs. -/
theorem jetTaylorOutput_weight_le {n : ℕ} (x : RGAnchoredPositionTuple n)
    (j : Fin (n + 1)) (y : ℤ × ℤ) (t κ s : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    jetPositionWeight κ s (jetTaylorOutput x j y) ≤
      jetPositionWeight κ s x.val * Real.exp (κ * Real.sqrt
        (s * ‖t • rgIntegerDisplacement (x.val j) - rgIntegerDisplacement y‖)) := by
  have hp (i l : Fin (n + 1)) (hi : i ≠ j) (hl : l ≠ j) :
      ‖rgIntegerDisplacement
        (jetTaylorOutput x j y i - jetTaylorOutput x j y l)‖₊ ≤
        jetPositionDiameter x.val := by
    rw [jetTaylorOutput_unsampled x j i y hi, jetTaylorOutput_unsampled x j l y hl]
    exact Finset.le_sup (s := Finset.univ) (f := fun ab : Fin (n + 1) × Fin (n + 1) =>
      ‖rgIntegerDisplacement (x.val ab.1 - x.val ab.2)‖₊)
      (b := (if i.val < j.val then 0 else i, if l.val < j.val then 0 else l))
      (Finset.mem_univ _)
  have hz (i : Fin (n + 1)) (hi : i ≠ j) :
      ‖t • rgIntegerDisplacement (x.val j) -
        rgIntegerDisplacement (jetTaylorOutput x j y i)‖₊ ≤
        jetPositionDiameter x.val := by
    rw [jetTaylorOutput_unsampled x j i y hi]
    let l : Fin (n + 1) := if i.val < j.val then 0 else i
    apply NNReal.coe_le_coe.mp
    change ‖t • rgIntegerDisplacement (x.val j) - rgIntegerDisplacement (x.val l)‖ ≤ _
    have h0 : ‖(0 : ℝ × ℝ) - rgIntegerDisplacement (x.val l)‖ ≤
        (jetPositionDiameter x.val : ℝ) := by
      simpa only [zero_sub, norm_neg] using jetAnchoredPosition_norm_le_diameter x l
    have hj : ‖rgIntegerDisplacement (x.val j) - rgIntegerDisplacement (x.val l)‖ ≤
        (jetPositionDiameter x.val : ℝ) := by
      rw [← jetIntegerDisplacement_sub]
      exact_mod_cast (Finset.le_sup (s := Finset.univ)
        (f := fun ab : Fin (n + 1) × Fin (n + 1) =>
          ‖rgIntegerDisplacement (x.val ab.1 - x.val ab.2)‖₊)
        (b := (j, l)) (Finset.mem_univ _))
    simpa only [sub_zero, zero_add] using
      jetInterpolation_sub_norm_le 0 (rgIntegerDisplacement (x.val j))
        (rgIntegerDisplacement (x.val l)) _ t ht0 ht1 h0 hj
  have hh := jetPositionWeight_sampledLeg_le x.val (jetTaylorOutput x j y) j
    (t • rgIntegerDisplacement (x.val j)) κ s hκ hs hp hz
  have hey : jetTaylorOutput x j y j = y := by simp [jetTaylorOutput]
  rw [hey, norm_sub_rev] at hh
  exact hh

/-- A full sampled Taylor row has uniformly bounded weighted absolute
mass after integrating the actual remainder parameter. This includes
the quadratic and quartic telescopes and real interpolation offsets. -/
theorem jetTaylorSampling_output_mass_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (D : InfraredShellData) (k : ℕ),
      JetSamplingKernel.Valid D k → ∀ κ : ℝ, 0 ≤ κ → κ ≤ c →
      ∀ (n : ℕ) (x : RGAnchoredPositionTuple n) (j : Fin (n + 1)) (r : ℕ),
      (∑' y : ℤ × ℤ,
        ENNReal.ofReal (jetPositionWeight κ (infraredScale D k) (jetTaylorOutput x j y)) *
          ‖jetTaylorSampling D k r (x.val j) y‖ₑ) ≤
        ENNReal.ofReal (C * jetPositionWeight κ (infraredScale D k) x.val) := by
  obtain ⟨C, c, hC, hc, hb⟩ := JetSamplingKernel.row_bound
  refine ⟨C, c, hC, hc, ?_⟩
  intro D k hd κ hκ hκc n x j r
  let s := infraredScale D k
  have hs : 0 ≤ s :=
    (div_pos D.dStar.property (by positivity : (0 : ℝ) < 2 ^ k)).le
  let W := jetPositionWeight κ s x.val
  have hW : 0 ≤ W := (Real.exp_pos _).le
  let F := fun (y : ℤ × ℤ) (t : ℝ) => ((1 - t) ^ (r - 1) : ℝ) •
    JetSamplingKernel.kernel D k
      (t • rgIntegerDisplacement (x.val j) - rgIntegerDisplacement y)
  let w := fun y : ℤ × ℤ => ENNReal.ofReal (jetPositionWeight κ s (jetTaylorOutput x j y))
  have hF (y : ℤ × ℤ) : Continuous (F y) := by
    exact (by fun_prop : Continuous (fun t : ℝ => (1 - t) ^ (r - 1))).smul
      ((JetSamplingKernel.continuous D k).comp (by fun_prop))
  have hrow : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      (∑' y : ℤ × ℤ, w y * ‖F y t‖ₑ) ≤ ENNReal.ofReal (C * W) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hpow : |(1 - t) ^ (r - 1)| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (by linarith [ht.2]) _)]
      exact pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
    calc
      _ ≤ ENNReal.ofReal W * ∑' y : ℤ × ℤ,
          ‖JetSamplingKernel.kernel D k
            (t • rgIntegerDisplacement (x.val j) - rgIntegerDisplacement y)‖ₑ *
          ENNReal.ofReal (Real.exp (κ * Real.sqrt
            (s * ‖t • rgIntegerDisplacement (x.val j) - rgIntegerDisplacement y‖))) := by
        rw [← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro y
        have hn : ‖F y t‖ₑ ≤
            ‖JetSamplingKernel.kernel D k
              (t • rgIntegerDisplacement (x.val j) - rgIntegerDisplacement y)‖ₑ := by
          simp only [F, ← ofReal_norm, norm_smul, Real.norm_eq_abs]
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_of_le_one_left (norm_nonneg _) hpow
        have hw := ENNReal.ofReal_le_ofReal
          (jetTaylorOutput_weight_le x j y t κ s ht.1.le ht.2 hκ hs)
        calc
          _ ≤ ENNReal.ofReal (W * Real.exp (κ * Real.sqrt
              (s * ‖t • rgIntegerDisplacement (x.val j) - rgIntegerDisplacement y‖))) *
                ‖JetSamplingKernel.kernel D k
                  (t • rgIntegerDisplacement (x.val j) - rgIntegerDisplacement y)‖ₑ :=
            mul_le_mul hw hn bot_le bot_le
          _ = _ := by rw [ENNReal.ofReal_mul hW]; ac_rfl
      _ ≤ ENNReal.ofReal W * ENNReal.ofReal C :=
        mul_le_mul_right (hb D k hd κ hκ hκc _) _
      _ = _ := by rw [← ENNReal.ofReal_mul hW, mul_comm]
  have hi := jetWeightedIntegralRow_const_bound
    (volume.restrict (Set.Ioc (0 : ℝ) 1)) F
    (fun y => (hF y).aestronglyMeasurable) w (ENNReal.ofReal (C * W)) hrow
  have he (y : ℤ × ℤ) :
      (∫ t, F y t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) =
        jetTaylorSampling D k r (x.val j) y := by
    rw [jetTaylorSampling, intervalIntegral.integral_of_le (by norm_num)]
  simpa only [he, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.ofReal_one, mul_one] using hi

/-- The next-scale jet power pays the actual Taylor monomial in a
complete sampled output row. The constants are chosen before scale,
degree, input positions, and the Taylor multi-index. -/
theorem jetTaylorSampling_moment_mass_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ M : ℝ, 0 < M ∧ ∀ (D : InfraredShellData) (h : ℕ),
        JetSamplingKernel.Valid D (h + 1) →
        ∀ (n : ℕ) (x : RGAnchoredPositionTuple n) (j : Fin (n + 1)) (m : JetMultiIndex),
        ENNReal.ofReal ((infraredScale D (h + 1)) ^ m.order *
          ‖jetTaylorMonomial (x.val j) m‖) *
            (∑' y : ℤ × ℤ,
              ENNReal.ofReal (jetPositionWeight κ (infraredScale D (h + 1))
                (jetTaylorOutput x j y)) *
                ‖jetTaylorSampling D (h + 1) m.order (x.val j) y‖ₑ) ≤
          ENNReal.ofReal (C * M * jetPositionWeight κ (infraredScale D h) x.val) := by
  obtain ⟨C, c, hC, hc, hb⟩ := jetTaylorSampling_output_mass_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro κ hκ hκc
  obtain ⟨M, hM, hm⟩ := jetTaylorMonomial_scale_moment κ hκ
  refine ⟨M, hM, ?_⟩
  intro D h hd n x j m
  have hs : 0 < infraredScale D h :=
    div_pos D.dStar.property (by positivity)
  have ht : 0 ≤ infraredScale D (h + 1) :=
    (div_pos D.dStar.property (by positivity : (0 : ℝ) < 2 ^ (h + 1))).le
  have hts : 2 * infraredScale D (h + 1) ≤ infraredScale D h := by
    rw [infraredScale_succ]
    linarith
  have hmon := hm (infraredScale D h) (infraredScale D (h + 1)) hs ht hts n x j m
  have ha : 0 ≤ (infraredScale D (h + 1)) ^ m.order *
      ‖jetTaylorMonomial (x.val j) m‖ := mul_nonneg (pow_nonneg ht _) (norm_nonneg _)
  calc
    _ ≤ ENNReal.ofReal ((infraredScale D (h + 1)) ^ m.order *
        ‖jetTaylorMonomial (x.val j) m‖) * ENNReal.ofReal
          (C * jetPositionWeight κ (infraredScale D (h + 1)) x.val) :=
      mul_le_mul_right (hb D (h + 1) hd κ hκ.le hκc n x j m.order) _
    _ = ENNReal.ofReal (C * ((infraredScale D (h + 1)) ^ m.order *
        ‖jetTaylorMonomial (x.val j) m‖ *
          jetPositionWeight κ (infraredScale D (h + 1)) x.val)) := by
      rw [← ENNReal.ofReal_mul ha]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [hmon])

end TiltedIsing.Impl.RG
