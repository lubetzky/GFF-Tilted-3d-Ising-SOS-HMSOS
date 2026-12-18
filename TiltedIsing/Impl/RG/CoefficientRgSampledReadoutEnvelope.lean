-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledFiniteReadoutContinuity
import TiltedIsing.Impl.RG.CoefficientRgCanonicalSmoothImages
import TiltedIsing.Impl.RG.JetKernelCoefficientMass
import Mathlib.Tactic

/-! # Weighted norm envelopes for the sampled readout -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

private theorem summable_lattice_stretch {c : ℝ} (hc : 0 < c) :
    Summable (fun x : ℤ × ℤ => Real.exp (-c * Real.sqrt ‖rgIntegerDisplacement x‖)) := by
  obtain ⟨_, _, h⟩ := coefficientRgSmoothImageEnvelope_tsum_le hc (by norm_num : (0 : ℝ) < 1)
  have hs := (h 1 le_rfl).1
  simp only [one_mul] at hs
  have hAll : Summable (fun n : Fin 2 → ℤ =>
      Real.exp (-c * Real.sqrt (max |(n 0 : ℝ)| |(n 1 : ℝ)|))) := by
    apply (Set.finite_singleton (0 : Fin 2 → ℤ)).summable_compl_iff.mp
    exact hs
  have hPair := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr hAll
  simpa [Function.comp_def, rgIntegerDisplacement, Prod.norm_def, Real.norm_eq_abs,
    finTwoArrowEquiv] using hPair

private theorem summable_product_rows {E : Type*} {f : E → ℝ} (hf : Summable f)
    (hf₀ : ∀ x, 0 ≤ f x) (n : ℕ) :
    Summable (fun x : Fin n → E => ∏ i, f (x i)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    exact (Fin.consEquiv (fun _ : Fin (n + 1) => E)).summable_iff.mp <|
        (hf.mul_of_nonneg ih hf₀ (fun _ => Finset.prod_nonneg fun i _ => hf₀ _)).congr
          (fun x => by simp [Fin.prod_univ_succ, Fin.consEquiv])

/-- At a fixed outgoing shell the inverse spatial weight is summable over
each anchored position tuple. No degree-uniform summability is needed
to extract the mass, slope and quartic rows. -/
theorem coefficientRgSampledReadout_inverseWeight_summable
    {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) (n : ℕ) :
    Summable (fun z : RGAnchoredPositionTuple n => (jetPositionWeight κ s z.val)⁻¹) := by
  let c := κ * Real.sqrt s / (n + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  let f (x : ℤ × ℤ) := Real.exp (-c * Real.sqrt ‖rgIntegerDisplacement x‖)
  have hsum := (summable_product_rows (summable_lattice_stretch hc) (fun x => Real.exp_nonneg _)
    (n + 1)).subtype (fun z : Fin (n + 1) → ℤ × ℤ => z 0 = 0)
  apply hsum.of_nonneg_of_le (fun _ => (inv_pos.mpr (Real.exp_pos _)).le)
  intro z
  change (Real.exp (κ * Real.sqrt (s * jetPositionDiameter z.val)))⁻¹ ≤ ∏ i, f (z.val i)
  rw [← Real.exp_neg, Real.sqrt_mul hs.le]
  simp only [f, ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have h (i : Fin (n + 1)) :
      -c * Real.sqrt (jetPositionDiameter z.val) ≤
        -c * Real.sqrt ‖rgIntegerDisplacement (z.val i)‖ :=
    mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt (jetAnchoredPosition_norm_le_diameter z i)) (by linarith)
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => h i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, c]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  exact le_rfl

private theorem coefficientRgSampledReadout_row_bound
    {X : Type*} (p : X → Fin 2 → ℝ × ℝ) (U : ∀ x, JetKernel (p x))
    {κ ρ s B : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (hU : ∀ x, (U x).normAt κ ρ s ≤ ENNReal.ofReal B)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x (z : RGAnchoredPositionTuple (n + 1)),
      ‖(U x).value (n + 2) a z.val‖ ≤ b * (jetPositionWeight κ s z.val)⁻¹ := by
  let d := ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨(Nat.factorial (n + 2) : ℝ) * max B 0 / (d * s ^ jetWordOrder a),
    by positivity, fun x z => ?_⟩
  have hfin : (U x).FiniteAt κ ρ s := (hU x).trans_lt ENNReal.ofReal_lt_top
  let F (z : RGAnchoredPositionTuple (n + 1)) :=
    ‖(U x).value (n + 2) a z.val‖ * (s ^ jetWordOrder a * jetPositionWeight κ s z.val)
  have hF (z : RGAnchoredPositionTuple (n + 1)) : 0 ≤ F z := by
    dsimp [F, jetPositionWeight]
    positivity
  have hMass : d * ∑' z, F z ≤ (Nat.factorial (n + 2) : ℝ) * max B 0 :=
    (hfin.weighted_mass_le hρ hs n a).trans (mul_le_mul_of_nonneg_left
      (by simpa [ENNReal.toReal_ofReal'] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hU x))
      (Nat.cast_nonneg _))
  have hPoint := (mul_le_mul_of_nonneg_left
    ((hfin.weighted_summable hρ hs n a).le_tsum z (fun t _ => hF t)) hd.le).trans hMass
  have hw : 0 < jetPositionWeight κ s z.val := Real.exp_pos _
  rw [← div_eq_mul_inv, div_div]
  apply (le_div_iff₀ (by positivity : 0 < d * s ^ jetWordOrder a * jetPositionWeight κ s z.val)).mpr
  simpa only [F, mul_assoc, mul_left_comm, mul_comm] using hPoint

/-- A common weighted norm bound on the actual untrimmed kernel and
coefficientwise continuity give joint finite-shell readout continuity.
The kinetic moment spends only half of the spatial exponent. The fixed
scale used in the norm need not equal the scale used in the local
readout, which is continuous and positive. -/
theorem coefficientRgSampledReadout_continuous_of_normBound
    {X : Type*} [TopologicalSpace X] (p : X → Fin 2 → ℝ × ℝ)
    (U : ∀ x, JetKernel (p x)) (t : X → ℝ) (ht : Continuous t) (ht₀ : ∀ x, 0 < t x)
    {κ ρ s B : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hU : ∀ x, (U x).normAt κ ρ s ≤ ENNReal.ofReal B)
    (hrow : ∀ n, n = 1 ∨ n = 3 → ∀ (a : Fin (n + 1) → JetLeg) (z : RGAnchoredPositionTuple n),
      Continuous fun x => (U x).value (n + 1) a z.val) :
    Continuous (fun x => jetFlowLocalEncode ((U x).localReadout (t x))) := by
  have hfin (x : X) : (U x).FiniteAt κ ρ s := (hU x).trans_lt ENNReal.ofReal_lt_top
  have hReadout : Continuous (fun x => jetFlowLocalEncode ((U x).localReadout s)) := by
    refine coefficientRgLocalReadout_continuous_of_pinnedEnvelope p U (fun _ => s)
      continuous_const (fun _ => hs) hκ hρ hfin hrow ?_ ?_
    · intro n hn a
      have h (m : ℕ) (a : Fin (m + 2) → JetLeg) :
          ∃ b : RGAnchoredPositionTuple (m + 1) → ℝ, Summable b ∧
            ∀ x z, ‖(U x).value (m + 2) a z.val‖ ≤ b z := by
        obtain ⟨b, _, hb⟩ := coefficientRgSampledReadout_row_bound p U hρ hs hU m a
        exact ⟨_, (coefficientRgSampledReadout_inverseWeight_summable hκ hs (m + 1)).mul_left b, hb⟩
      rcases hn with rfl | rfl
      · exact h 0 a
      · exact h 2 a
    · intro w e
      let a := jetQuadraticWord w JetMultiIndex.zero
      obtain ⟨b, hb, hBound⟩ := coefficientRgSampledReadout_row_bound p U hρ hs hU 0 a
      obtain ⟨C, hC, hMoment⟩ := jetPositionWeight_scale_moment (κ / Real.sqrt 2) (by positivity)
      refine ⟨fun z => (b * C / (s / 2)) *
        (jetPositionWeight (κ / Real.sqrt 2) (s / 2) z.val)⁻¹,
        (coefficientRgSampledReadout_inverseWeight_summable (by positivity) (half_pos hs) 1).mul_left _, ?_⟩
      intro x z
      have hD := jetAnchoredPosition_norm_le_diameter z (1 : Fin 2)
      have he : |jetMomentumCoordinate (rgIntegerDisplacement (z.val 1)) e| ≤ jetPositionDiameter z.val := by
        fin_cases e
        · exact (norm_fst_le _).trans hD
        · exact (norm_snd_le _).trans hD
      have hM := hMoment s (s / 2) hs (half_pos hs).le (by linarith) 2 z.val 1 (by decide)
      rw [pow_one] at hM
      have hw : jetPositionWeight (κ / Real.sqrt 2) s z.val ≤ jetPositionWeight κ s z.val := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (div_le_self hκ.le (by norm_num)) (Real.sqrt_nonneg _)
      have hM' := hM.trans (mul_le_mul_of_nonneg_left hw hC.le)
      have hpos : 0 < jetPositionWeight κ s z.val := Real.exp_pos _
      have hpos' : 0 < jetPositionWeight (κ / Real.sqrt 2) (s / 2) z.val := Real.exp_pos _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul (hBound x z) he (abs_nonneg _) (by positivity)).trans ?_
      have h := mul_le_mul_of_nonneg_left hM' hb
      field_simp
      nlinarith only [h]
  have hm : Continuous (fun x => fun w => (s : ℂ) * (jetFlowLocalEncode ((U x).localReadout s)).1 w) :=
    continuous_pi fun w => ((continuous_apply w).comp hReadout.fst).const_mul _
  refine ((continuous_pi fun w => ((continuous_apply w).comp hm).div
    (Complex.continuous_ofReal.comp ht) (fun x => Complex.ofReal_ne_zero.mpr (ht₀ x).ne')).prodMk
      hReadout.snd).congr ?_
  intro x
  apply Prod.ext
  · funext w
    simp only [jetFlowLocalEncode, JetKernel.localReadout, Function.comp_apply, Pi.div_apply]
    field_simp [hs.ne', (ht₀ x).ne']
  · rfl

end TiltedIsing.Impl.RG
