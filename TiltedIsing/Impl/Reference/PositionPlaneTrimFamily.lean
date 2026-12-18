-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneQuadraticMass
public import TiltedIsing.Impl.Reference.PositionPlaneComparison
import Mathlib.Tactic

/-! # A common plane trim bound at fixed degree and spatial weights -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Cost of the displacement moment of order `p`, after converting
the new derivatives to the outgoing shell units. -/
@[expose] noncomputable def nativePositionPlaneTrimCost (κ : ℝ) (p : ℕ) : ℝ :=
  if p = 0 then 1 else 4 * ((2*p+4).factorial : ℝ) / (κ/2)^(2*p+4) * Real.exp (2*κ)

private theorem positionQuadraticComponent_measurable (i : Fin 2) :
    Measurable (fun v => nativePositionQuadraticComponent v i) := by
  fin_cases i
  · exact measurable_fst
  · exact measurable_snd

private theorem norm_positionQuadraticComponent_le (i : Fin 2) (v : ℝ × ℝ) :
    ‖nativePositionQuadraticComponent v i‖ ≤ ‖v‖ := by
  fin_cases i
  · exact norm_fst_le _
  · exact norm_snd_le _

private theorem positionTrim_planeBranch {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) (b : trim.Branch)
    (hf : 0 < f) (r κ : ℝ) (hr : 0 < r) (hκ : 0 < κ)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    ∃ p ≤ 2, ordinaryJetOrder (trim.directions b) = ordinaryJetOrder dirs + p ∧
      (∫⁻ y, referencePlanar_steinerWeight κ ((r/2) • y)
        ∂(trim.measure nativePositionTrimGeometryP U b).variation) ≤
        ENNReal.ofReal (r⁻¹^p * nativePositionPlaneTrimCost κ p) *
          ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂U.variation := by
  cases trim with
  | keep =>
    have : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, hf⟩⟩
    refine ⟨0, by omega, by simp [NativePositionTrim.directions], ?_⟩
    calc
      _ ≤ ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂U.variation := by
        apply lintegral_mono
        intro x
        change referencePlanar_steinerWeight κ ((r/2) • x) ≤ referencePlanar_steinerWeight κ (r • x)
        rw [show (r/2) • x = (1/2 : ℝ) • (r • x) by rw [smul_smul, div_eq_inv_mul, one_div]]
        exact referencePlanar_p115_steinerWeight_smul_le _ _ (by norm_num) (by norm_num) hκ.le _
      _ = _ := by simp [nativePositionPlaneTrimCost]
  | quadratic hF hM hOrder =>
    subst f m
    change Fin 2 × Fin 2 at b
    refine ⟨2, le_rfl, ?_, ?_⟩
    · rw [hOrder, zero_add]
      simp [NativePositionTrim.directions, nativeSquareQuadraticDirs, ordinaryJetOrder, Fin.sum_univ_two]
    · have h := nativePositionQuadraticTaylorRowP_weight_le r κ hr hκ 1 2
        (fun v => nativePositionQuadraticComponent v b.1 * nativePositionQuadraticComponent v b.2)
        ((positionQuadraticComponent_measurable b.1).mul (positionQuadraticComponent_measurable b.2))
        (fun y => by
          rw [norm_mul, pow_two]
          exact mul_le_mul (norm_positionQuadraticComponent_le _ _) (norm_positionQuadraticComponent_le _ _)
            (norm_nonneg _) (norm_nonneg _)) U
      rw [show nativePositionPlaneTrimCost κ 2 =
        4 * ((2*2+4 : ℕ).factorial : ℝ) / (κ/2)^(2*2+4 : ℕ) * Real.exp (2*κ) from rfl]
      exact h
  | slope hF hM _ =>
    subst f m
    change Fin 2 at b
    refine ⟨1, by omega, ?_, ?_⟩
    · simp only [NativePositionTrim.directions, ordinaryJetOrder, Fin.sum_univ_two]
      change (dirs 0).length + ((b :: dirs 1).length) = (dirs 0).length + (dirs 1).length + 1
      simp [Nat.add_assoc]
    · have h := nativePositionQuadraticTaylorRowP_weight_le r κ hr hκ 0 1 _
        (positionQuadraticComponent_measurable b)
        (fun y => by simpa only [pow_one] using norm_positionQuadraticComponent_le b y) U
      rw [show nativePositionPlaneTrimCost κ 1 =
        4 * ((2*1+4 : ℕ).factorial : ℝ) / (κ/2)^(2*1+4 : ℕ) * Real.exp (2*κ) from rfl]
      exact h
  | quartic hF _ hOrder =>
    subst f
    refine ⟨1, by omega, ?_, ?_⟩
    · classical
      rw [hOrder, zero_add]
      simp [NativePositionTrim.directions, nativeSquareFirstTrimDirs, ordinaryJetOrder, apply_ite]
    · have hCost : nativePositionPlaneTrimCost κ 1 = 2880 / (κ/2)^6 * Real.exp (2*κ) := by
        norm_num [nativePositionPlaneTrimCost, Nat.factorial_succ]
      rw [pow_one, hCost]
      exact nativePositionFirstTaylorRowP_weight_le r κ hr hκ (.inl (0 : Fin 4)) U b
  | marked _ hM hOrder =>
    subst m
    refine ⟨1, by omega, ?_, ?_⟩
    · classical
      rw [hOrder, zero_add]
      simp [NativePositionTrim.directions, nativeSquareFirstTrimDirs, ordinaryJetOrder, apply_ite]
    · have hCost : nativePositionPlaneTrimCost κ 1 = 2880 / (κ/2)^6 * Real.exp (2*κ) := by
        norm_num [nativePositionPlaneTrimCost, Nat.factorial_succ]
      rw [pow_one, hCost]
      exact nativePositionFirstTaylorRowP_weight_le r κ hr hκ (.inr (0 : Fin 1)) U b

private theorem positionTrim_branch_count {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) : Fintype.card trim.Branch ≤ 8 := by
  cases trim with
  | keep =>
    change Fintype.card Unit ≤ 8
    decide
  | quadratic =>
    change Fintype.card (Fin 2 × Fin 2) ≤ 8
    decide
  | slope =>
    change Fintype.card (Fin 2) ≤ 8
    decide
  | quartic h _ _ =>
    subst f
    change Fintype.card (Fin 4 × Fin 2) ≤ 8
    decide
  | marked h _ _ =>
    subst f
    change Fintype.card (Fin 2 × Fin 2) ≤ 8
    decide

private theorem positionTrim_weight_absorb (ρ s r : ℝ) (hρ : 0 ≤ ρ)
    (hs : 0 < s) (hr : 0 < r) (hsr : s ≤ r) (f k p : ℕ) :
    (ρ^f * (Real.sqrt s)^f * s^(k+p) / s^2) * r⁻¹^p ≤
      ρ^f * (Real.sqrt s)^f * s^k / s^2 := by
  have hsrInv : s * r⁻¹ ≤ 1 := by
    simpa [div_eq_mul_inv] using (div_le_one hr).mpr hsr
  calc
    _ = (ρ^f * (Real.sqrt s)^f * s^k / s^2) * (s*r⁻¹)^p := by
      rw [pow_add, mul_pow]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) hsrInv)

/-- Summing the actual support-free plane trim branches costs a constant
depending only on the spatial exponent. The input engineering factors
are already at the outgoing scale and its spatial weight is still at
the incoming scale. Field normalization is charged once per pair. -/
theorem nativePositionTrimFamily_plane_mass_le
    {I : Type*} {f : I → ℕ} {m : ℕ} {dirs : ∀ i, Fin (f i) → List (Fin 2)}
    (trim : ∀ i, NativePositionTrim (f i) m (dirs i)) (hf : ∀ i, 0 < f i)
    (κ ρ r : ℝ) (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hr : 0 < r) (ζ : ℂ)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hU : ∀ i, IsFiniteMeasure (U i).variation) :
    nativeJetPlaneFamilyMass (fun b : NativePositionTrimFamilyLabel trim => f b.1)
        κ ρ (r/2) (r/2) (fun b => (trim b.1).directions b.2)
        (nativePositionTrimFamily trim nativePositionTrimGeometryP ζ U) ≤
      (8 : ℝ≥0∞) * ENNReal.ofReal
        (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2) *
        nativeJetPlaneFamilyMass f κ ρ (r/2) r dirs
          (fun i => (ζ⁻¹^(f i/2)) • U i) := by
  classical
  let s := r/2
  let C := ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)
  let F (i : I) (k : ℕ) := ρ^(f i) * (Real.sqrt s)^(f i) * s^(k+m) / s^2
  let Win (i : I) := ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(U i).variation
  let Wout (i : I) (b : (trim i).Branch) :=
    ∫⁻ x, referencePlanar_steinerWeight κ (s • x)
      ∂((trim i).measure nativePositionTrimGeometryP (U i) b).variation
  let q (i : I) := ‖ζ⁻¹^(f i/2)‖ₑ
  let X (i : I) := ENNReal.ofReal (F i (ordinaryJetOrder (dirs i))) * (q i * Win i)
  have hs : 0 < s := half_pos hr
  have hC1 : 0 ≤ nativePositionPlaneTrimCost κ 1 := by
    dsimp [nativePositionPlaneTrimCost]
    positivity
  have hC2 : 0 ≤ nativePositionPlaneTrimCost κ 2 := by
    dsimp [nativePositionPlaneTrimCost]
    positivity
  have hCost (p : ℕ) (hp : p ≤ 2) : ENNReal.ofReal (nativePositionPlaneTrimCost κ p) ≤ C := by
    apply ENNReal.ofReal_le_ofReal
    have hcases : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [show nativePositionPlaneTrimCost κ 0 = 1 from rfl]
      linarith
    · linarith
    · linarith
  have hBranch (i : I) (b : (trim i).Branch) :
      ENNReal.ofReal (F i (ordinaryJetOrder ((trim i).directions b))) *
        (q i * Wout i b) ≤ C * X i := by
    let : IsFiniteMeasure (U i).variation := hU i
    obtain ⟨p, hp, hk, hW⟩ := positionTrim_planeBranch (trim i) b (hf i) r κ hr hκ (U i)
    have hScale : F i (ordinaryJetOrder ((trim i).directions b)) * r⁻¹^p ≤
        F i (ordinaryJetOrder (dirs i)) := by
      rw [hk]
      dsimp only [F]
      rw [Nat.add_right_comm (ordinaryJetOrder (dirs i)) p m]
      exact positionTrim_weight_absorb ρ s r hρ hs hr (by dsimp [s]; linarith) _ _ _
    calc
      _ ≤ ENNReal.ofReal (F i (ordinaryJetOrder ((trim i).directions b))) *
          (q i * (ENNReal.ofReal (r⁻¹^p * nativePositionPlaneTrimCost κ p) * Win i)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hW)
      _ = ENNReal.ofReal (nativePositionPlaneTrimCost κ p) *
          (ENNReal.ofReal (F i (ordinaryJetOrder ((trim i).directions b)) * r⁻¹^p) *
            (q i * Win i)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by dsimp [F]; positivity)]
        ac_rfl
      _ ≤ _ := mul_le_mul' (hCost p hp)
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hScale) le_rfl)
  unfold nativeJetPlaneFamilyMass
  simp only [nativePositionTrimFamily, VectorMeasure.variation_smul, lintegral_smul_measure,
    ENNReal.smul_def, smul_eq_mul, ← enorm_eq_nnnorm]
  change (∑' b : NativePositionTrimFamilyLabel trim,
      ENNReal.ofReal (F b.1 (ordinaryJetOrder ((trim b.1).directions b.2))) *
        (q b.1 * Wout b.1 b.2)) ≤ 8 * C * ∑' i, X i
  rw [ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : (trim i).Branch, C * X i := Finset.sum_le_sum fun b _ => hBranch i b
    _ = (Fintype.card (trim i).Branch : ℝ≥0∞) * (C * X i) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul' (by exact_mod_cast positionTrim_branch_count (trim i)) le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
