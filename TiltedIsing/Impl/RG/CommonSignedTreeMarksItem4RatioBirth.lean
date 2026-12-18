-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PlainBirthSum

import TiltedIsing.Impl.RG.JetKernelNormalizationTrim
import Mathlib.Tactic

/-! # Degree payment and fixed trimming at incoming-ratio births -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

private theorem item4_symbol_degreeMultiply {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (b : ℕ → ℂ) (n : ℕ) (a : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ) :
    (K.degreeMultiply b).symbol n a q = b ((n + 1) / 2) * K.symbol n a q := by
  simp only [JetKernel.symbol, JetKernel.degreeMultiply, mul_assoc, tsum_mul_left, ← Finset.mul_sum]

private theorem item4_readout_degreeMultiply {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (b : ℕ → ℂ) (s : ℝ) :
    (K.degreeMultiply b).localReadout s =
      ⟨b 1 • (K.localReadout s).nu, b 1 • (K.localReadout s).slope, b 2 * (K.localReadout s).quartic⟩ := by
  suffices h : jetFlowLocalEncode ((K.degreeMultiply b).localReadout s) =
      (b 1 • (K.localReadout s).nu, b 1 • (K.localReadout s).slope, b 2 * (K.localReadout s).quartic) from
    congrArg jetFlowLocalDecode h
  apply Prod.ext
  · funext w
    change (K.degreeMultiply b).symbol 1 (jetQuadraticLabels w) 0 / (s : ℂ) =
      b 1 * (K.symbol 1 (jetQuadraticLabels w) 0 / (s : ℂ))
    rw [item4_symbol_degreeMultiply]
    change b 1 * K.symbol 1 (jetQuadraticLabels w) 0 / (s : ℂ) = _
    ring
  · apply Prod.ext
    · funext w a
      change deriv (fun t : ℝ => (K.degreeMultiply b).symbol 1 (jetQuadraticLabels w)
          (fun _ => t • jetMomentumBasis a)) 0 = b 1 *
        deriv (fun t : ℝ => K.symbol 1 (jetQuadraticLabels w) (fun _ => t • jetMomentumBasis a)) 0
      simp_rw [item4_symbol_degreeMultiply]
      exact deriv_const_mul_field (b 1)
    · exact item4_symbol_degreeMultiply K b 3 id 0

private theorem item4_sineSlope_degreeMultiply {p : Fin 2 → ℝ × ℝ} (w a : Fin 2)
    (b : ℕ → ℂ) :
    (sineSlope p w a).degreeMultiply b = (sineSlope p w a).smul (b 1) := by
  rw [sineSlope, ← JetKernel.ofRelative_degreeMultiply, ← JetKernel.ofRelative_smul]
  congr 1
  funext n l x
  rcases n with _ | _ | n <;> simp

private theorem item4_sineEmbed_degreeMultiply (D : KernelChart) (hD : D.loc = .sine)
    (k : ℕ) (c : JetLocalCoefficients) (b : ℕ → ℂ) :
    D.embed k ⟨b 1 • c.nu, b 1 • c.slope, b 2 * c.quartic⟩ = (D.embed k c).degreeMultiply b := by
  simp only [KernelChart.embed, hD]
  apply JetKernel.ext_value
  funext n l x
  have hEq (wa : Fin 2 × Fin 2) :
      b (n / 2) * (sineSlope D.p wa.1 wa.2).value n l x =
        b 1 * (sineSlope D.p wa.1 wa.2).value n l x := by
    exact congrArg (fun V : JetKernel D.p => V.value n l x)
      (item4_sineSlope_degreeMultiply wa.1 wa.2 b)
  simp only [JetKernel.localize, JetKernel.add, JetKernel.finSum, JetKernel.smul,
    JetKernel.degreeMultiply, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add, mul_zero, zero_mul]
  simp only [ite_self, dite_eq_ite, Finset.sum_const_zero, add_zero]
  congr 1
  · congr 1
    · simp only [mul_zero, Finset.sum_const_zero, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with hn hsite <;> first | (subst n; ring) | simp
    · split_ifs with hn hsite <;> first | (subst n; ring) | simp
  · apply Finset.sum_congr rfl
    intro wa _
    rw [mul_left_comm, hEq]
    ring

/-- The fixed trim preserves the pair-degree multiplier, including the
local sine subtraction before sampling. -/
theorem KernelChart.item4_rem_degreeMultiply (D : KernelChart) (k : ℕ)
    (K : JetKernel D.p) (b : ℕ → ℂ) :
    D.rem k (K.degreeMultiply b) = (D.rem k K).degreeMultiply b := by
  let sampling : JetSamplingKernel := D.sampler
  cases hD : D.loc
  · simpa only [KernelChart.rem, hD] using K.trim_degreeMultiply b D.shell k
  · let s := infraredScale D.shell k
    have he : D.embed k ((K.degreeMultiply b).localReadout s) = (D.embed k (K.localReadout s)).degreeMultiply b := by
      rw [item4_readout_degreeMultiply, item4_sineEmbed_degreeMultiply D hD]
    unfold KernelChart.rem
    simp only [hD]
    rw [show infraredScale D.shell k = s from rfl, he]
    change ((K.degreeMultiply b).add (((D.embed k (K.localReadout s)).degreeMultiply b).smul (-1))).trim
      D.shell k = (((K.add ((D.embed k (K.localReadout s)).smul (-1))).trim D.shell k).degreeMultiply b)
    rw [← JetKernel.trim_degreeMultiply]
    congr 1
    apply JetKernel.ext_value
    funext n a x
    simp only [JetKernel.degreeMultiply, JetKernel.add, JetKernel.smul]
    ring

/-- A degree multiplier of at most linear growth uses a strictly
stronger input degree weight. All position and jet weights are identical. -/
theorem item4_degreeMultiply_normAt_le_of_reserve {p : Fin 2 → ℝ × ℝ}
    (b B : ℝ) (hb : 0 < b) (hbB : b < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ (K : JetKernel p) (f : ℕ → ℂ) (c κ s : ℝ),
      0 ≤ c → 0 ≤ s → (∀ n, ‖f n‖ ≤ c * ((n : ℝ) + 1)) →
      (K.degreeMultiply f).normAt κ b s ≤ ENNReal.ofReal (A * c) * K.normAt κ B s := by
  have hB := hb.trans hbB
  let q := b / B
  have hq : 0 < q := div_pos hb hB
  have hq₁ : q < 1 := (div_lt_one hB).2 hbB
  let q' := (1 + q) / 2
  have hqq' : q < q' := by dsimp only [q']; linarith
  have hq'₀ : 0 ≤ q' := hq.le.trans hqq'.le
  have hq'₁ : q' ≤ 1 := by dsimp only [q']; linarith
  obtain ⟨A, hA, hpay⟩ := item4_polynomial_paid_by_degree_reserve 1 hq hqq'
  refine ⟨A, hA, ?_⟩
  intro K f c κ s hc hs hf
  rw [(K.degreeMultiply f).normAt_eq_coefficientMass, K.normAt_eq_coefficientMass,
    ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  let n := i.1 + 2
  let mass := (‖K.value n i.2.1 i.2.2.val‖ *
    (s ^ jetWordOrder i.2.1 * jetPositionWeight κ s i.2.2.val))
  let W := s ^ (((i.1 : ℝ) + 2) / 2 - 2)
  have hmass : 0 ≤ mass := by dsimp only [mass, jetPositionWeight]; positivity
  have hW : 0 ≤ W := Real.rpow_nonneg hs _
  have hF : q ^ n * ‖f (n / 2)‖ ≤ A * c := by
    have hd : ((n / 2 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 :=
      add_le_add_left (show ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.div_le_self n 2) 1
    have h := mul_le_mul_of_nonneg_left (hf (n / 2)) (pow_nonneg hq.le n)
    have hq' : ((n : ℝ) + 1) * q ^ n ≤ A := by
      have h' : ((n : ℝ) + 1) * q ^ n ≤ A * (q') ^ n := by simpa only [pow_one] using hpay n
      exact h'.trans (mul_le_of_le_one_right hA.le (pow_le_one₀ hq'₀ hq'₁))
    calc
      _ ≤ q ^ n * (c * ((n / 2 : ℕ) + 1 : ℝ)) := by simpa only [Nat.cast_add, Nat.cast_one] using h
      _ ≤ q ^ n * (c * ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hd hc) (pow_nonneg hq.le n)
      _ = c * (((n : ℝ) + 1) * q ^ n) := by ring
      _ ≤ A * c := (mul_le_mul_of_nonneg_left hq' hc).trans_eq (mul_comm _ _)
  have hEq : b ^ n = q ^ n * B ^ n := by
    rw [← mul_pow, div_mul_cancel₀ _ hB.ne']
  simp only [JetKernel.coefficientNormMass, JetKernel.degreeMultiply]
  change ENNReal.ofReal (b ^ n * W) * (n.factorial : ENNReal)⁻¹ *
      ENNReal.ofReal (‖f (n / 2) * K.value n i.2.1 i.2.2.val‖ *
        (s ^ jetWordOrder i.2.1 * jetPositionWeight κ s i.2.2.val)) ≤
    ENNReal.ofReal (A * c) *
      (ENNReal.ofReal (B ^ n * W) * (n.factorial : ENNReal)⁻¹ * ENNReal.ofReal mass)
  rw [hEq, norm_mul, mul_assoc ‖f (n / 2)‖, show ‖K.value n i.2.1 i.2.2.val‖ * (s ^ jetWordOrder i.2.1 *
      jetPositionWeight κ s i.2.2.val) = mass from rfl,
    mul_assoc (q ^ n), ENNReal.ofReal_mul (pow_nonneg hq.le _),
    ENNReal.ofReal_mul (norm_nonneg (f (n / 2)))]
  have hF' : ENNReal.ofReal (q ^ n) * ENNReal.ofReal ‖f (n / 2)‖ ≤ ENNReal.ofReal (A * c) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hq.le _)]
    exact ENNReal.ofReal_le_ofReal hF
  calc
    _ = (ENNReal.ofReal (q ^ n) * ENNReal.ofReal ‖f (n / 2)‖) *
        (ENNReal.ofReal (B ^ n * W) * (n.factorial : ENNReal)⁻¹ * ENNReal.ofReal mass) := by ac_rfl
    _ ≤ _ := mul_le_mul_left hF' _

private theorem item4_wickJoinedReweight_degreeMultiply {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (f : ℕ → ℂ) (κ s : ℝ) :
    wickJoinedReweight (K.degreeMultiply f) κ s =
      (wickJoinedReweight K κ s).degreeMultiply f := by
  apply JetKernel.ext_value
  funext n l x
  simp only [wickJoinedReweight, JetKernel.degreeMultiply]
  ring

/-- The actual normalization birth at an incoming ratio inherits both
ordinary envelopes from the stronger weight. The fixed trim acts on
the same root and the field-pair multiplier is paid on its own degree. -/
theorem Item4Pencil.item4_ratioBirth_envelopes_of_wide
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters}
    (P : Item4Pencil D) (k : ℕ) (hk : k < J) (κ b B r : ℝ)
    (hb : 0 < b) (hbB : b < B) (hP : 0 ≤ P.activity) :
    let E := Item4EndpointCoordinates D.p Q J
    let a (x : E) := x.pencil P.activity P.relativeActivity P.ratio
    let u (x : E) := P.history + (a x).history
    let g (x : E) := D.item4Pair P.history (u x) P.covarianceDirection (a x).1.covariance
    let O (x : E) := D.item4AddressedOut (P.V.add (x.endpoint.smul (P.activity : ℂ))) (u x) (g x) (k + 1)
    let t := infraredScale D.shell (k + 2)
    (∀ x ∈ Metric.ball (0 : E) r, ‖(u x (k + 1)).2‖ ≤ 1 / 96) →
    ∀ w₁ w₂ : Item4RootIx (k + 1) → ℝ, Summable w₁ → Summable w₂ →
      (∀ i, 0 ≤ w₁ i ∧ 0 ≤ w₂ i) →
      (∀ x ∈ Metric.ball (0 : E) r, ∀ i, ((O x).term i).normAt κ B t ≤ ENNReal.ofReal (w₁ i) ∧
        wickJoinedNormAt (D.rem (k + 2) ((O x).term i)) κ B t ≤ ENNReal.ofReal (w₂ i)) →
      ∃ v₁ v₂ : Item4RootIx (k + 1) → ℝ, Summable v₁ ∧ Summable v₂ ∧
        (∀ i, 0 ≤ v₁ i ∧ 0 ≤ v₂ i) ∧
        ∀ x ∈ Metric.ball (0 : E) r, ∀ v : E, ‖v‖ ≤ 1 → ∀ i,
          let Z := (P.seed x v (k + 1) .endpoint).term (.inr i)
          Z.normAt κ b t ≤ ENNReal.ofReal (v₁ i) ∧
          wickJoinedNormAt (D.rem (k + 2) Z) κ b t ≤ ENNReal.ofReal (v₂ i) := by
  intro E a u g O t hZ w₁ w₂ hs₁ hs₂ hw hO
  obtain ⟨C, hC, hDeg⟩ := item4_degreeMultiply_normAt_le_of_reserve (p := D.p) b B hb hbB
  let A := C * (2 * P.activity)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨fun i => A * w₁ i, fun i => A * w₂ i, hs₁.mul_left A, hs₂.mul_left A,
    fun i => ⟨mul_nonneg hA (hw i).1, mul_nonneg hA (hw i).2⟩, ?_⟩
  intro x hx v hv i Z
  let ζ := 1 + (u x (k + 1)).2
  let d := ((a v).history (k + 1)).2
  let f (m : ℕ) := -(m : ℂ) * d / ζ
  have hz : 1 / 2 ≤ ‖ζ‖ := by
    have he := norm_sub_norm_le (1 : ℂ) ζ
    rw [norm_one, norm_sub_rev, show ζ - 1 = (u x (k + 1)).2 by simp only [ζ, add_sub_cancel_left]] at he
    linarith only [he, hZ x hx]
  have hd : ‖d‖ ≤ P.activity := by
    have hn : ‖v.2.2.1.2 ⟨k, hk⟩‖ ≤ 1 :=
      (norm_le_pi_norm _ _).trans ((norm_snd_le v.2.2.1).trans
        ((norm_fst_le v.2.2).trans ((norm_snd_le v.2).trans ((norm_snd_le v).trans hv))))
    dsimp only [d, a]
    rw [Item4Coordinates.history, dite_eq_left hk]
    change ‖((P.activity : ℂ) • v.2.2.1.2 ⟨k, hk⟩).2‖ ≤ P.activity
    refine (norm_snd_le _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hP]
    exact mul_le_of_le_one_right hP hn
  have hf m : ‖f m‖ ≤ (2 * P.activity) * ((m : ℝ) + 1) := by
    simp only [f, norm_div, norm_mul, norm_neg, Complex.norm_natCast]
    apply (div_le_iff₀ (by linarith only [hz] : 0 < ‖ζ‖)).2
    have h₁ := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) m)
    have h₂ := mul_le_mul_of_nonneg_left hz (show 0 ≤ (2 * P.activity) * ((m : ℝ) + 1) by positivity)
    nlinarith only [h₁, h₂, hP]
  have ht : 0 ≤ t := (div_pos D.shell.dStar.property (by positivity)).le
  have hE : Z = ((O x).term i).degreeMultiply f := rfl
  have h₁ := hDeg ((O x).term i) f (2 * P.activity) κ t (by positivity) ht hf
  have h₂ := hDeg (wickJoinedReweight (D.rem (k + 2) ((O x).term i)) κ t) f (2 * P.activity) κ t
    (by positivity) ht hf
  rw [hE, D.item4_rem_degreeMultiply]
  refine ⟨h₁.trans ?_, ?_⟩
  · rw [ENNReal.ofReal_mul hA]
    exact mul_le_mul_right (hO x hx i).1 _
  · rw [← wickJoinedReweight_normAt _ _ _ _ ht, item4_wickJoinedReweight_degreeMultiply]
    refine h₂.trans ?_
    rw [wickJoinedReweight_normAt _ _ _ _ ht, ENNReal.ofReal_mul hA]
    exact mul_le_mul_right (hO x hx i).2 _

end TiltedIsing.Impl.RG.Packet3
