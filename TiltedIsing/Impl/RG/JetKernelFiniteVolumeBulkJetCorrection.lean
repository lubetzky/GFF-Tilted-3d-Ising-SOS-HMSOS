-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWindingHistory
public import TiltedIsing.Impl.RG.ShortMemorySpatialMoments
import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
import Mathlib.Tactic

/-! # Winding reserve for the bulk-jet correction (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) -/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Choose a shortest lift for the position used by a torus Taylor
moment. The continuation uses the retained boundary twist separately. -/
noncomputable def finiteVolumeJetShortestLift
    (Γ : AddSubgroup (ℤ × ℤ)) (x : Q[Γ]) : ℤ × ℤ :=
  (infraredTorus_minimal_lift Γ x).choose

/-- Every strictly short lift has the same position in the bulk and the
shortest-lift torus moment formulas. -/
theorem finiteVolumeJetShortestLift_eq_of_short
    (Γ : AddSubgroup (ℤ × ℤ)) (N : ℝ)
    (hperiod : ∀ γ : Γ, γ ≠ 0 → N ≤ momentumNorm (rgIntegerDisplacement γ.val))
    (x : ℤ × ℤ) (hx : 2 * momentumNorm (rgIntegerDisplacement x) < N) :
    finiteVolumeJetShortestLift Γ (x : Q[Γ]) = x := by
  by_contra hne
  let y := finiteVolumeJetShortestLift Γ (x : Q[Γ])
  have hy : (y : Q[Γ]) = (x : Q[Γ]) := (infraredTorus_minimal_lift Γ _).choose_spec.1
  have hyx : momentumNorm (rgIntegerDisplacement y) ≤
      momentumNorm (rgIntegerDisplacement x) :=
    (infraredTorus_minimal_lift Γ _).choose_spec.2 x rfl
  let γ : Γ := ⟨y - x, (QuotientAddGroup.eq_zero_iff _).mp (by
    change ((QuotientAddGroup.mk' Γ) (y - x)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hy)⟩
  have hg : γ ≠ 0 := by
    intro he
    exact hne (sub_eq_zero.mp (congrArg Subtype.val he))
  have htri := firstIntegration_momentumNorm_add_le (rgIntegerDisplacement y)
    (-rgIntegerDisplacement x)
  have hnormneg : momentumNorm (-rgIntegerDisplacement x) =
      momentumNorm (rgIntegerDisplacement x) := by
    simp [momentumNorm, Prod.fst_neg, Prod.snd_neg]
  have hdisp : rgIntegerDisplacement γ.val =
      rgIntegerDisplacement y + -rgIntegerDisplacement x := by
    ext <;> simp [γ, rgIntegerDisplacement, sub_eq_add_neg]
  have hlong := hperiod γ hg
  rw [hdisp] at hlong
  rw [hnormneg] at htri
  linarith

/-- A Taylor moment of order at most two spends a separate positive
part of the spatial reserve. The correction may use the same lifted
index as the untrimmed step. -/
theorem finiteVolumeBulkJetCorrection_tsum_le_of_moments
    {I F : Type*} [NormedAddCommGroup F]
    (correction : I → F) (length mass : I → ℝ)
    (N s c a : ℝ) (hc : 0 ≤ c) (ha : 0 < a)
    (hlength : ∀ i, 0 ≤ length i) (hmass : ∀ i, 0 ≤ mass i)
    (hshort : ∀ i, length i < Real.sqrt (N * s) → correction i = 0)
    (hcost : ∀ i, ‖correction i‖ ≤ (1 + (length i) ^ 2) ^ 2 * mass i)
    (hsum : Summable (fun i => Real.exp ((c + a) * length i) * mass i)) :
    ∃ K : ℝ, 0 < K ∧ Summable (fun i => ‖correction i‖) ∧
      ‖∑' i, correction i‖ ≤ K * Real.exp (-c * Real.sqrt (N * s)) *
        ∑' i, Real.exp ((c + a) * length i) * mass i := by
  obtain ⟨K, hK, hp⟩ := shortMemory_polynomial_le_stretched_exp a ha
  let C := K * Real.exp (-c * Real.sqrt (N * s))
  have hterm (i : I) :
      ‖correction i‖ ≤ C * (Real.exp ((c + a) * length i) * mass i) := by
    by_cases hi : length i < Real.sqrt (N * s)
    · rw [hshort i hi, norm_zero]
      exact mul_nonneg (by dsimp [C]; positivity)
        (mul_nonneg (Real.exp_pos _).le (hmass i))
    · have hpoly := hp (length i ^ 2) (sq_nonneg _)
      rw [Real.sqrt_sq (hlength i)] at hpoly
      have hexp : Real.exp (a * length i) ≤
          Real.exp (-c * Real.sqrt (N * s)) * Real.exp ((c + a) * length i) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_left (not_lt.mp hi) hc]
      calc
        _ ≤ (1 + length i ^ 2) ^ 2 * mass i := hcost i
        _ ≤ (K * (Real.exp (-c * Real.sqrt (N * s)) *
            Real.exp ((c + a) * length i))) * mass i :=
          mul_le_mul_of_nonneg_right (hpoly.trans (mul_le_mul_of_nonneg_left hexp hK.le))
            (hmass i)
        _ = _ := by dsimp [C]; ring
  have hmajor := hsum.mul_left C
  have habs := hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  exact ⟨K, hK, habs, (norm_tsum_le_tsum_norm habs).trans
    ((habs.tsum_le_tsum hterm hmajor).trans_eq tsum_mul_left)⟩

/-- For the same signed image coefficient, replacing its position by
the shortest lift changes the Taylor moment only when the position
can wrap. The factor in the mass is two for the two moment evaluations.
Twist factors are part of the signed image coefficient. -/
theorem finiteVolumeBulkJetCorrection_shortestLift_le
    {I : Type*} (Γ : AddSubgroup (ℤ × ℤ))
    (z : I → ℤ × ℤ) (value : I → ℂ) (moment : ℤ × ℤ → ℂ)
    (N s c a : ℝ) (hN : 0 ≤ N) (hs : 0 ≤ s) (hc : 0 ≤ c) (ha : 0 < a)
    (hperiod : ∀ γ : Γ, γ ≠ 0 → N ≤ momentumNorm (rgIntegerDisplacement γ.val))
    (hmoment : ∀ z, ‖moment z‖ ≤ (1 + s * momentumNorm (rgIntegerDisplacement z)) ^ 2)
    (hsum : Summable (fun i => Real.exp ((c + a) *
      Real.sqrt (2 * s * momentumNorm (rgIntegerDisplacement (z i)))) * ‖value i‖)) :
    ∃ K : ℝ, 0 < K ∧
      ‖∑' i, (moment (finiteVolumeJetShortestLift Γ (z i : Q[Γ])) - moment (z i)) * value i‖ ≤
        K * Real.exp (-c * Real.sqrt (N * s)) *
          ∑' i, Real.exp ((c + a) *
            Real.sqrt (2 * s * momentumNorm (rgIntegerDisplacement (z i)))) * ‖value i‖ := by
  let length (i : I) := Real.sqrt (2 * s * momentumNorm (rgIntegerDisplacement (z i)))
  let corr (i : I) := (moment (finiteVolumeJetShortestLift Γ (z i : Q[Γ])) - moment (z i)) *
    value i
  have hshort (i : I) (hi : length i < Real.sqrt (N * s)) : corr i = 0 := by
    have hz : 2 * momentumNorm (rgIntegerDisplacement (z i)) < N := by
      by_contra! h
      apply not_lt.mpr _ hi
      apply Real.sqrt_le_sqrt
      nlinarith [mul_le_mul_of_nonneg_left h hs]
    simp [corr, finiteVolumeJetShortestLift_eq_of_short Γ N hperiod (z i) hz]
  have hcost (i : I) : ‖corr i‖ ≤ (1 + length i ^ 2) ^ 2 * (2 * ‖value i‖) := by
    let r := momentumNorm (rgIntegerDisplacement (z i))
    let y := finiteVolumeJetShortestLift Γ (z i : Q[Γ])
    have hyr : momentumNorm (rgIntegerDisplacement y) ≤ r :=
      (infraredTorus_minimal_lift Γ _).choose_spec.2 (z i) rfl
    have hr : 0 ≤ r := momentumNorm_nonneg _
    have hly : 1 + s * momentumNorm (rgIntegerDisplacement y) ≤ 1 + length i ^ 2 := by
      dsimp [length]
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hyr hs, mul_nonneg hs hr]
    have hlz : 1 + s * r ≤ 1 + length i ^ 2 := by
      dsimp [length]
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [mul_nonneg hs hr]
    have hmy := (hmoment y).trans (pow_le_pow_left₀
      (add_nonneg zero_le_one (mul_nonneg hs (momentumNorm_nonneg _))) hly _)
    have hmz := (hmoment (z i)).trans (pow_le_pow_left₀ (by positivity) hlz _)
    rw [show corr i = (moment y - moment (z i)) * value i from rfl, norm_mul]
    refine (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hmy hmz))
      (norm_nonneg _)).trans_eq ?_
    ring
  have hsum' : Summable (fun i => Real.exp ((c + a) * length i) * (2 * ‖value i‖)) := by
    simpa only [length, mul_left_comm] using hsum.mul_left 2
  obtain ⟨K, hK, _, hbound⟩ := finiteVolumeBulkJetCorrection_tsum_le_of_moments
    corr length (fun i => 2 * ‖value i‖) N s c a hc ha (fun _ => Real.sqrt_nonneg _)
    (fun _ => by positivity) hshort hcost hsum'
  refine ⟨2 * K, by positivity, hbound.trans_eq ?_⟩
  simp_rw [mul_left_comm (Real.exp _) 2, tsum_mul_left]
  dsimp only [length]
  ring

/-- Subtracting the same prescribed bulk correction preserves the
pre-localization defect even after a linear change of scale. -/
theorem finiteVolumeBBF_shared_bulk_correction
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) (torus bulk correction : E) :
    T (torus - correction) - T (bulk - correction) = T (torus - bulk) := by
  rw [← map_sub]
  congr 1
  abel

/-- If the comparison uses its own correction, the difference from
the prescribed bulk correction is one additional term in the winding
recurrence. -/
theorem finiteVolumeBBF_winding_prefix_le_of_localized_step
    {E : Type*} [SeminormedAddCommGroup E]
    (a b c c' : ℝ) (ha : 0 < a) (hc' : 0 < c') (hcc' : c' < c) :
    ∃ C : ℝ, ∀ (x : ℕ → ℝ) (u v : ℕ → E) (step : ℕ → E → E)
      (bulkCorrection ownCorrection : ℕ → E) (A B : ℝ) (j : ℕ),
      0 ≤ A → 0 ≤ B →
      (∀ k < j, x (k + 1) * Real.exp (Real.log 2) = x k) →
      ‖u 0 - v 0‖ ≤ (A + B) * Real.exp (-c * Real.sqrt (x 0)) →
      (∀ k < j, u (k + 1) = step k (u k) - bulkCorrection k) →
      (∀ k < j, ‖step k (u k) - step k (v k)‖ ≤
        Real.exp (b * Real.log 2) * ‖u k - v k‖) →
      (∀ k < j, ‖(step k (v k) - ownCorrection k) - v (k + 1)‖ ≤
        A * Real.exp (-c * Real.sqrt (x (k + 1)))) →
      (∀ k < j, ‖ownCorrection k - bulkCorrection k‖ ≤
        B * Real.exp (-c * Real.sqrt (x (k + 1)))) →
      a ≤ x j → ‖u j - v j‖ ≤ (A + B) * C * Real.exp (-c' * Real.sqrt (x j)) := by
  obtain ⟨C, hC⟩ := finiteVolumeWinding_prefix_le_of_step a b c c' ha hc' hcc'
  refine ⟨C, ?_⟩
  intro x u v step bulkCorrection ownCorrection A B j hA hB hx h₀ hu hresponse hdefect hloc hj
  refine hC x (fun k => ‖u k - v k‖) (A + B) (add_nonneg hA hB) j
    (norm_nonneg _) hx h₀ (fun k hk => ?_) hj
  rw [hu k hk]
  have he : step k (u k) - bulkCorrection k - v (k + 1) =
      (step k (u k) - step k (v k)) +
        (((step k (v k) - ownCorrection k) - v (k + 1)) +
          (ownCorrection k - bulkCorrection k)) := by abel
  rw [he, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hresponse k hk)
    ((norm_add_le _ _).trans (add_le_add (hdefect k hk) (hloc k hk))))

end TiltedIsing.Impl.RG
