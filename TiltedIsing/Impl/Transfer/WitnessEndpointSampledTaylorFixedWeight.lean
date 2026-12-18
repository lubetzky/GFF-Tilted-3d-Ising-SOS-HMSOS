-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorQuotientDiameter
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorBilinear
import Mathlib.Tactic

/-! # Fixed spatial weight for the next-shell marked Taylor rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory
open scoped Classical ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem firstMoment_weight_le {κ s r : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    (s * r) * Real.exp (κ * Real.sqrt (s * (3 / 2 * r))) ≤
      (128 / κ ^ 2) * Real.exp (κ * Real.sqrt (2 * s * r)) := by
  let x := Real.sqrt (2 * s * r)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx₂ : x ^ 2 = 2 * s * r := Real.sq_sqrt (by positivity)
  have hroot : Real.sqrt (s * (3 / 2 * r)) ≤ (7 / 8) * x := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow, hx₂]
    nlinarith only [mul_nonneg hs hr]
  have hcut : Real.exp (κ * Real.sqrt (s * (3 / 2 * r))) ≤ Real.exp ((7 / 8) * κ * x) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hroot hκ.le]
  have htail : (κ * x / 16) ^ 2 ≤ Real.exp (κ * x / 8) := by
    have h := Real.add_one_le_exp (κ * x / 16)
    calc
      _ ≤ (Real.exp (κ * x / 16)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [h]) _
      _ = _ := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hm : s * r ≤ (128 / κ ^ 2) * Real.exp (κ * x / 8) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hκ)).mpr
    calc
      _ = 128 * (κ * x / 16) ^ 2 := by rw [div_pow, mul_pow, hx₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htail (by norm_num)
  calc
    _ ≤ (s * r) * Real.exp ((7 / 8) * κ * x) :=
      mul_le_mul_of_nonneg_left hcut (mul_nonneg hs hr)
    _ ≤ ((128 / κ ^ 2) * Real.exp (κ * x / 8)) * Real.exp ((7 / 8) * κ * x) :=
      mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem sampledQuotientTaylor_weight_le
    (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (p : Fin (n + 1) → Q[Γ])
    (hp : p 0 = 0) (j : Fin (n + 1)) (z y : ℤ × ℤ)
    (hz : (z : Q[Γ]) = p j) (hmin : ‖rgIntegerDisplacement z‖ = finiteVolumeJetDistance Γ (p j))
    {κ s t : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let out (i : Fin (n + 1)) := if i = j then (y : Q[Γ]) else if i.val < j.val then 0 else p i
    Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ out)) ≤
      Real.exp (κ * Real.sqrt (s * (3 / 2 * finiteVolumeJetDiameter Γ p))) *
        Real.exp (κ * Real.sqrt (s * ‖t • rgIntegerDisplacement z - rgIntegerDisplacement y‖)) := by
  intro out
  have hr : 0 ≤ finiteVolumeJetDiameter Γ p := NNReal.coe_nonneg _
  have hdiam := witnessEndpoint_sampledTaylorQuotientDiameter_le Γ p hp j z y hz hmin ht₀ ht₁
  rw [norm_sub_rev] at hdiam
  refine (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdiam hs)) hκ)).trans ?_
  exact jetStretchedWeight_add κ s _ _ hκ hs (by positivity) (norm_nonneg _)

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. At the next shell, a sampled Taylor row in the
quotient keeps the input spatial exponent. The factor from the
shortest-lift interpolation leaves enough of the dyadic scale gap to
pay the first moment. The constants precede the shell, quotient, twist,
field labels and insertion. -/
theorem witnessEndpoint_sampledTaylorQuotientNextShell_mass_le [JetSamplingKernel] :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ c →
    ∀ (D : InfraredShellData) (k : ℕ), JetSamplingKernel.Valid D (k + 1) →
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
      (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w y, ‖τ w y‖ = 1) →
    ∀ (α : Fin 4) (p : Fin 2 → Q[Γ]) (i : Fin 2) (z : ℤ × ℤ),
      (z : Q[Γ]) = p i →
      ‖rgIntegerDisplacement z‖ = finiteVolumeJetDistance Γ (p i) →
      let s := infraredScale D (k + 1)
      let out (y : Q[Γ]) := Fin.cons 0 (witnessEndpointSampledTaylorBilinearPositions p i y)
      (∑ y, ENNReal.ofReal (s * ‖rgIntegerDisplacement z‖) *
        (ENNReal.ofReal (Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (out y)))) *
          ‖witnessEndpointSampledTaylorQuotientRow D (k + 1) Γ τ α z y‖ₑ)) ≤
        ENNReal.ofReal (B * (128 / κ ^ 2) *
          Real.exp (κ * Real.sqrt (infraredScale D k * finiteVolumeJetDiameter Γ (Fin.cons 0 p)))) := by
  obtain ⟨B, c, hB, hc, hkernel⟩ := JetSamplingKernel.row_bound
  refine ⟨B, c, hB, hc, ?_⟩
  intro κ hκ hκc D k hvalid Γ _ τ hτ α p i z hz hmin s out
  let r := finiteVolumeJetDiameter Γ (Fin.cons 0 p)
  let W := Real.exp (κ * Real.sqrt (s * (3 / 2 * r)))
  let weight (y : Q[Γ]) := ENNReal.ofReal (Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (out y))))
  let F (y : ℤ × ℤ) (t : ℝ) :=
    JetSamplingKernel.kernel D (k + 1) (t • rgIntegerDisplacement z - rgIntegerDisplacement y)
  have hs : 0 ≤ s := (div_pos D.dStar.property (by positivity)).le
  have hW : 0 ≤ W := (Real.exp_pos _).le
  have hF (y : ℤ × ℤ) : Continuous (F y) :=
    (JetSamplingKernel.continuous D (k + 1)).comp (by fun_prop)
  have hrow : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      (∑' y : ℤ × ℤ, weight (y : Q[Γ]) * ‖F y t‖ₑ) ≤ ENNReal.ofReal (B * W) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hweight (y : ℤ × ℤ) :
        Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (out (y : Q[Γ])))) ≤
          W * Real.exp (κ * Real.sqrt (s * ‖t • rgIntegerDisplacement z - rgIntegerDisplacement y‖)) := by
      have he : out (y : Q[Γ]) = fun j : Fin 3 =>
          if j = i.succ then (y : Q[Γ]) else if j.val < i.succ.val then 0 else (Fin.cons (0 : Q[Γ]) p : Fin 3 → Q[Γ]) j := by
        funext j
        refine Fin.cases ?_ (fun l => ?_) j
        · have h : (0 : Fin 3) ≠ i.succ := by
            intro h
            have hv := congrArg Fin.val h
            simp at hv
          simp [out, h]
        · simp [out, witnessEndpointSampledTaylorBilinearPositions]
      rw [he]
      exact sampledQuotientTaylor_weight_le Γ (Fin.cons 0 p) rfl i.succ z y hz hmin
        hκ.le hs ht.1.le ht.2
    calc
      _ ≤ ENNReal.ofReal W * ∑' y : ℤ × ℤ, ‖F y t‖ₑ *
          ENNReal.ofReal (Real.exp (κ * Real.sqrt (s * ‖t • rgIntegerDisplacement z - rgIntegerDisplacement y‖))) := by
        rw [← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro y
        have hw := ENNReal.ofReal_le_ofReal (hweight y)
        rw [ENNReal.ofReal_mul hW] at hw
        calc
          weight (y : Q[Γ]) * ‖F y t‖ₑ ≤
              (ENNReal.ofReal W * ENNReal.ofReal (Real.exp (κ * Real.sqrt
                (s * ‖t • rgIntegerDisplacement z - rgIntegerDisplacement y‖)))) * ‖F y t‖ₑ :=
            mul_le_mul_left hw _
          _ = _ := by ac_rfl
      _ ≤ ENNReal.ofReal W * ENNReal.ofReal B :=
        mul_le_mul_right (hkernel D (k + 1) hvalid κ hκ.le hκc _) _
      _ = _ := by rw [← ENNReal.ofReal_mul hW, mul_comm]
  have hi := jetWeightedIntegralRow_const_bound
    (volume.restrict (Set.Ioc (0 : ℝ) 1)) F
    (fun y => (hF y).aestronglyMeasurable) (fun y => weight (y : Q[Γ])) (ENNReal.ofReal (B * W)) hrow
  have he (y : ℤ × ℤ) :
      (∫ t, F y t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) =
        jetTaylorSampling D (k + 1) 1 z y := by
    rw [jetTaylorSampling, intervalIntegral.integral_of_le (by norm_num)]
    simp [F]
  have hsum :
      (∑ y, weight y * ‖witnessEndpointSampledTaylorQuotientRow D (k + 1) Γ τ α z y‖ₑ) ≤
        ENNReal.ofReal (B * W) :=
    (witnessEndpoint_sampledTaylorQuotientRow_mass_le D (k + 1) Γ τ hτ α z weight).trans (by
      simpa only [he, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
        mul_one] using hi)
  let quotientMetric := finiteVolumeJetPseudoMetric Γ
  have hdist : ‖rgIntegerDisplacement z‖ ≤ r := by
    rw [hmin]
    have hp := Metric.dist_le_diam_of_mem (Set.finite_range (Fin.cons (0 : Q[Γ]) p)).isBounded
      (show p i ∈ Set.range (Fin.cons 0 p) from ⟨i.succ, rfl⟩)
      (show (0 : Q[Γ]) ∈ Set.range (Fin.cons 0 p) from ⟨0, rfl⟩)
    rw [← finiteVolumeJetDiameter_eq_diam] at hp
    change finiteVolumeJetDistance Γ (p i - 0) ≤ r at hp
    simpa only [sub_zero] using hp
  have hr : 0 ≤ r := NNReal.coe_nonneg _
  have hs' : 2 * s = infraredScale D k := by
    rw [show s = infraredScale D (k + 1) from rfl, infraredScale_succ]
    ring
  rw [← Finset.mul_sum]
  refine (mul_le_mul_right hsum (ENNReal.ofReal (s * ‖rgIntegerDisplacement z‖))).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hs (norm_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ B * ((s * r) * W) := by
      calc
        _ = B * ((s * ‖rgIntegerDisplacement z‖) * W) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hs) hW) hB.le
    _ ≤ _ := by
      have hm := firstMoment_weight_le hκ hs hr
      rw [← hs']
      simpa only [W, r, mul_assoc] using mul_le_mul_of_nonneg_left hm hB.le

end TiltedIsing.Impl.Transfer
