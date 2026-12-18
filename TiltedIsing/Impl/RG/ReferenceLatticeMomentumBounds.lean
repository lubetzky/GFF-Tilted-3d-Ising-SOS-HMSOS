-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShellPositionBounds
public import TiltedIsing.Impl.RG.ReferenceDensityShellBubble
public import TiltedIsing.Impl.RG.ReferenceLatticeShellBubble
import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Every half-integer is at least one half from zero. -/
private theorem halfShift_abs_lower (m : ℤ) :
    (1 / 2 : ℝ) ≤ |(m : ℝ) + 1 / 2| := by
  by_cases hm : m ≤ -1
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast hm
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hm' : 0 ≤ m := by omega
    have hm'' : (0 : ℝ) ≤ m := by exact_mod_cast hm'
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- The shifted integer coordinates have a uniform positive Euclidean norm. -/
theorem referenceLattice_shiftedMode_norm_lower (k : ℤ × ℤ) :
    (1 / 2 : ℝ) ≤ momentumNorm (referenceDensityModeCoordinate k) := by
  have h : (1 / 2 : ℝ) ≤ |(referenceDensityModeCoordinate k).1| := by
    simpa [referenceDensityModeCoordinate] using halfShift_abs_lower k.1
  have hc : |(referenceDensityModeCoordinate k).1| ≤
      momentumNorm (referenceDensityModeCoordinate k) := by
    unfold momentumNorm
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (referenceDensityModeCoordinate k).2]
  exact h.trans hc

/-- Compact period-matrix families have a common antiperiodic momentum gap. -/
theorem referenceLattice_compact_momentum_gap
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ B ∈ K, ∀ k : ℤ × ℤ,
      c ≤ momentumNorm (referenceLatticeModeMomentum B k) := by
  have ht : Continuous (fun B : Matrix (Fin 2) (Fin 2) ℝ => B.transpose) := by
    fun_prop
  obtain ⟨E, hE, hupper⟩ :=
    referenceLattice_compact_uniform_upper_bound (Matrix.transpose '' K) (hK.image ht)
  refine ⟨Real.pi / E, div_pos Real.pi_pos hE, ?_⟩
  intro B hB k
  have hbound := hupper B.transpose ⟨B, hB, rfl⟩ (referenceLatticeModeMomentum B k)
  have hc := referenceLattice_shiftedMode_norm_lower k
  rw [referenceDensityModeCoordinate_eq_of_latticeMomentum B (hdet B hB) k] at hc
  change (1 / 2 : ℝ) ≤ momentumNorm
    ((2 * Real.pi)⁻¹ * (referenceLatticeMatrixApply B.transpose
      (referenceLatticeModeMomentum B k)).1, (2 * Real.pi)⁻¹ *
      (referenceLatticeMatrixApply B.transpose (referenceLatticeModeMomentum B k)).2) at hc
  rw [momentumNorm_scale _ _ (inv_pos.mpr (by positivity))] at hc
  have hp : 0 < 2 * Real.pi := by positivity
  have hm : momentumNorm (referenceLatticeModeMomentum B k) ≥ 0 := momentumNorm_nonneg _
  apply (div_le_iff₀ hE).2
  rw [mul_comm] at hc
  apply (le_mul_inv_iff₀ hp).mp at hc
  nlinarith

/-- Dilation of the period matrix rescales every physical momentum inversely. -/
theorem referenceLatticeModeMomentum_dilate
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (t : ℝ) (ht : 0 < t) (k : ℤ × ℤ) :
    referenceLatticeModeMomentum (t • B) k =
      t⁻¹ • referenceLatticeModeMomentum B k := by
  have hinv : (t • B)⁻¹ = t⁻¹ • B⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_smul_comm, inv_mul_cancel₀ ht.ne', one_smul,
      Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)]
  rw [referenceLatticeModeMomentum, hinv, Matrix.transpose_smul,
    referenceLatticeMatrixApply_smul_matrix, smul_smul,
    referenceLatticeModeMomentum, smul_smul]
  congr 1
  ring

/-- The momentum gap is uniform over compact shapes and scales inversely with dilation. -/
theorem referenceLattice_compact_dilated_momentum_gap
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ k : ℤ × ℤ,
      c / t ≤ momentumNorm (referenceLatticeModeMomentum (t • B) k) := by
  obtain ⟨c, hc, hgap⟩ := referenceLattice_compact_momentum_gap K hK hdet
  refine ⟨c, hc, ?_⟩
  intro B hB t ht k
  rw [referenceLatticeModeMomentum_dilate B (hdet B hB) t ht k]
  change c / t ≤ momentumNorm
    (t⁻¹ * (referenceLatticeModeMomentum B k).1,
      t⁻¹ * (referenceLatticeModeMomentum B k).2)
  rw [momentumNorm_scale _ _ (inv_pos.mpr ht)]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hgap B hB k) (inv_nonneg.mpr ht.le)

/-- The antiperiodic modes in a physical momentum ball on a general period lattice. -/
def referenceLatticeShiftedBall (B : Matrix (Fin 2) (Fin 2) ℝ) (R : ℝ) : Set (ℤ × ℤ) :=
  {k | momentumNorm (referenceLatticeModeMomentum B k) ≤ R}

/-- Compact shapes admit a common quadratic bound on the number of shifted dual modes. -/
theorem referenceLattice_compact_dilated_shiftedBall_count
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ R : ℝ, 0 ≤ R →
      (referenceLatticeShiftedBall (t • B) R).Finite ∧
      ((referenceLatticeShiftedBall (t • B) R).ncard : ℝ) ≤ C * ((t * R) ^ 2 + 1) := by
  have ht : Continuous (fun B : Matrix (Fin 2) (Fin 2) ℝ => B.transpose) := by fun_prop
  obtain ⟨E, hE, hupper⟩ :=
    referenceLattice_compact_uniform_upper_bound (Matrix.transpose '' K) (hK.image ht)
  let A : ℝ := max E 1
  have hA : 1 ≤ A := le_max_right _ _
  have hEA : E ≤ A := le_max_left _ _
  refine ⟨100 * A ^ 2, by positivity, ?_⟩
  intro B hB t htpos R hR
  have hdet' : (t • B).det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ htpos.ne') (hdet B hB)
  have hsubset : referenceLatticeShiftedBall (t • B) R ⊆
      referenceDensityShiftedLatticeBall 1 (A * t * R) := by
    intro k hk
    have hcoord := referenceDensityModeCoordinate_eq_of_latticeMomentum (t • B) hdet' k
    have hq : referenceDensityShellMomentum 1 k =
        referenceLatticeMatrixApply (t • B).transpose
          (referenceLatticeModeMomentum (t • B) k) := by
      rw [referenceDensityShellMomentum_eq_physicalModeMomentum,
        referenceDensityPhysicalModeMomentum, hcoord]
      simp only [div_one, smul_smul,
        mul_inv_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity), one_smul]
    have hbound := hupper B.transpose ⟨B, hB, rfl⟩
      (referenceLatticeModeMomentum (t • B) k)
    change momentumNorm (referenceDensityShellMomentum 1 k) ≤ A * t * R
    rw [hq, Matrix.transpose_smul, referenceLatticeMatrixApply_smul_matrix]
    change momentumNorm (t * (referenceLatticeMatrixApply B.transpose
      (referenceLatticeModeMomentum (t • B) k)).1, t *
      (referenceLatticeMatrixApply B.transpose (referenceLatticeModeMomentum (t • B) k)).2) ≤ _
    rw [momentumNorm_scale _ _ htpos]
    have hk' : momentumNorm (referenceLatticeModeMomentum (t • B) k) ≤ R := hk
    have hn := momentumNorm_nonneg (referenceLatticeModeMomentum (t • B) k)
    calc
      t * momentumNorm (referenceLatticeMatrixApply B.transpose
          (referenceLatticeModeMomentum (t • B) k)) ≤
          t * (E * momentumNorm (referenceLatticeModeMomentum (t • B) k)) :=
        mul_le_mul_of_nonneg_left hbound htpos.le
      _ ≤ t * (A * R) := by
        apply mul_le_mul_of_nonneg_left _ htpos.le
        exact (mul_le_mul_of_nonneg_right hEA hn).trans
          (mul_le_mul_of_nonneg_left hk' (by linarith))
      _ = A * t * R := by ring
  have hsquare := referenceDensityShiftedLatticeBall_ncard_le 1 (A * t * R)
    (by norm_num) (by positivity)
  have hcount := Set.ncard_le_ncard hsubset hsquare.1
  have hc : ((referenceLatticeShiftedBall (t • B) R).ncard : ℝ) ≤
      ((referenceDensityShiftedLatticeBall 1 (A * t * R)).ncard : ℝ) := by exact_mod_cast hcount
  refine ⟨hsquare.1.subset hsubset, hc.trans ?_⟩
  have ha2 : 1 ≤ A ^ 2 := by nlinarith
  have hr : 0 ≤ (t * R) ^ 2 := sq_nonneg _
  have hb := hsquare.2
  simp only [one_mul] at hb
  nlinarith [sq_nonneg (t * R)]

/-- An active shell cannot lie below the uniformly controlled infrared scale. -/
theorem referenceLattice_compact_active_shell_scale_lower
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (χ : ReferenceLatticeProfile) (h : ℤ) (k : ℤ × ℤ),
        referenceLatticeTorusShellCutoff χ (t • B) h k ≠ 0 →
        c < t * (2 : ℝ) ^ h := by
  obtain ⟨c, hc, hgap⟩ := referenceLattice_compact_dilated_momentum_gap K hK hdet
  refine ⟨c / 2, by positivity, ?_⟩
  intro B hB t ht χ h k hk
  have hs := referenceLatticeShellCutoff_ne_zero_support χ
    (referenceLatticeModeMomentum (t • B)) h k hk
  have hg := hgap B hB t ht k
  have hl : c / t < (2 : ℝ) ^ (h + 1) := lt_of_le_of_lt hg hs.2
  have hm := (div_lt_iff₀ ht).mp hl
  have hp : (2 : ℝ) ^ (h + 1) = 2 * (2 : ℝ) ^ h := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  rw [hp] at hm
  nlinarith

/-- Active translated shell modes obey the enclosing shifted-ball count. -/
theorem referenceLatticeShellActiveModes_card_le
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (h : ℤ) (shift : ℤ × ℤ) :
    (Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
      referenceLatticeTorusShellCutoff χ B h (k.1 + shift) ≠ 0)).card ≤
      (referenceLatticeShiftedBall B ((2 : ℝ) ^ (h + 1))).ncard := by
  classical
  let active : Finset (ReferenceLatticeRetainedMode χ B hB N) :=
    Finset.univ.filter (fun k => referenceLatticeTorusShellCutoff χ B h (k.1 + shift) ≠ 0)
  let ball := referenceLatticeShiftedBall B ((2 : ℝ) ^ (h + 1))
  have hfinite : ball.Finite := by
    let K : Set (Matrix (Fin 2) (Fin 2) ℝ) := {B}
    obtain ⟨C, hC, hb⟩ := referenceLattice_compact_dilated_shiftedBall_count K
      (isCompact_singleton) (by simpa [K] using hB)
    simpa [K, ball] using (hb B (by simp [K]) 1 (by norm_num) _ (by positivity)).1
  let shifted : Finset (ℤ × ℤ) := active.image (fun k => k.1 + shift)
  have hinj : Set.InjOn (fun k : ReferenceLatticeRetainedMode χ B hB N => k.1 + shift)
      active := by
    intro a ha b hb hab
    apply Subtype.ext
    exact add_right_cancel hab
  have hcard : shifted.card = active.card := Finset.card_image_iff.mpr hinj
  have hsubset : shifted ⊆ hfinite.toFinset := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
    have hactive := (Finset.mem_filter.mp hk).2
    have hs := referenceLatticeShellCutoff_ne_zero_support χ (referenceLatticeModeMomentum B)
      h (k.1 + shift) hactive
    exact hfinite.mem_toFinset.mpr hs.2.le
  calc
    active.card = shifted.card := hcard.symm
    _ ≤ hfinite.toFinset.card := Finset.card_le_card hsubset
    _ = ball.ncard := by rw [← Set.ncard_eq_toFinset_card ball hfinite]

/-- A shell-pair sum is bounded by the number of modes active in both shells. -/
theorem referenceLatticeFiniteShellPairBubble_norm_le_active_card
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (h h' : ℤ) (chirality : Bool) (p : ℤ × ℤ) :
    ‖referenceLatticeFiniteShellPairBubble χ B hB N h h' chirality p‖ ≤
      (referenceLatticeVolume B)⁻¹ *
        (((Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
          referenceLatticeTorusShellCutoff χ B h (k.1 + p) ≠ 0)) ∩
        (Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
          referenceLatticeTorusShellCutoff χ B h' k.1 ≠ 0))).card : ℝ) *
        ((2 : ℝ) ^ (-(h - 1)) * (2 : ℝ) ^ (-(h' - 1))) := by
  classical
  let active : Finset (ReferenceLatticeRetainedMode χ B hB N) :=
    (Finset.univ.filter (fun k => referenceLatticeTorusShellCutoff χ B h (k.1 + p) ≠ 0)) ∩
    (Finset.univ.filter (fun k => referenceLatticeTorusShellCutoff χ B h' k.1 ≠ 0))
  let D : ℝ := (2 : ℝ) ^ (-(h - 1)) * (2 : ℝ) ^ (-(h' - 1))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsum : ‖∑ k : ReferenceLatticeRetainedMode χ B hB N,
      referenceLatticeTorusShellPropagator χ B h chirality (k.1 + p) *
        referenceLatticeTorusShellPropagator χ B h' chirality k.1‖ ≤ (active.card : ℝ) * D := by
    calc
      _ ≤ ∑ k : ReferenceLatticeRetainedMode χ B hB N,
          ‖referenceLatticeTorusShellPropagator χ B h chirality (k.1 + p) *
            referenceLatticeTorusShellPropagator χ B h' chirality k.1‖ := norm_sum_le _ _
      _ ≤ ∑ k : ReferenceLatticeRetainedMode χ B hB N,
          if k ∈ active then D else 0 := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases ha : k ∈ active
        · rw [if_pos ha, norm_mul]
          dsimp [D]
          exact mul_le_mul (referenceLatticeShellPropagator_norm_le χ _ h chirality (k.1 + p))
            (referenceLatticeShellPropagator_norm_le χ _ h' chirality k.1)
            (norm_nonneg _) (by positivity)
        · rw [if_neg ha]
          have hn : ¬ (referenceLatticeTorusShellCutoff χ B h (k.1 + p) ≠ 0 ∧
              referenceLatticeTorusShellCutoff χ B h' k.1 ≠ 0) := by
            intro hp
            apply ha
            exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩⟩
          rcases not_and_or.mp hn with hf | hs
          · have hz : referenceLatticeTorusShellCutoff χ B h (k.1 + p) = 0 := not_ne_iff.mp hf
            simp [referenceLatticeShellPropagator, hz]
          · have hz : referenceLatticeTorusShellCutoff χ B h' k.1 = 0 := not_ne_iff.mp hs
            simp [referenceLatticeShellPropagator, hz]
      _ = (active.card : ℝ) * D := by
        change (∑ k ∈ Finset.univ, if k ∈ active then D else 0) = _
        rw [← Finset.sum_filter]
        simp
  unfold referenceLatticeFiniteShellPairBubble
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (referenceLatticeVolume_pos B hB)]
  simpa [active, D, mul_assoc] using
    mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (referenceLatticeVolume_pos B hB).le)

/-- The number of modes active in both shells is controlled by the smaller scale,
uniformly over a compact family of shapes and all positive dilations. -/
theorem referenceLattice_compact_shellPair_active_count
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (χ : ReferenceLatticeProfile) (hB : (t • B).det ≠ 0)
        (N : ℕ) (h h' : ℤ) (p : ℤ × ℤ),
      (((Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ (t • B) hB N =>
        referenceLatticeTorusShellCutoff χ (t • B) h (k.1 + p) ≠ 0)) ∩
       (Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ (t • B) hB N =>
        referenceLatticeTorusShellCutoff χ (t • B) h' k.1 ≠ 0))).card : ℝ) ≤
        C * ((t * (2 : ℝ) ^ (min h h' + 1)) ^ 2 + 1) := by
  classical
  obtain ⟨C, hC, hcount⟩ := referenceLattice_compact_dilated_shiftedBall_count K hK hdet
  refine ⟨C, hC, ?_⟩
  intro B hB t ht χ hd N h h' p
  let active := (Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ (t • B) hd N =>
    referenceLatticeTorusShellCutoff χ (t • B) h (k.1 + p) ≠ 0)) ∩
    (Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ (t • B) hd N =>
    referenceLatticeTorusShellCutoff χ (t • B) h' k.1 ≠ 0))
  have hn : active.card ≤
      (referenceLatticeShiftedBall (t • B) ((2 : ℝ) ^ (min h h' + 1))).ncard := by
    by_cases ho : h ≤ h'
    · have hs : active ⊆ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ (t • B) hd N =>
          referenceLatticeTorusShellCutoff χ (t • B) h (k.1 + p) ≠ 0) := Finset.inter_subset_left
      simpa [min_eq_left ho] using (Finset.card_le_card hs).trans
        (referenceLatticeShellActiveModes_card_le χ (t • B) hd N h p)
    · have hs : active ⊆ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ (t • B) hd N =>
          referenceLatticeTorusShellCutoff χ (t • B) h' k.1 ≠ 0) := Finset.inter_subset_right
      have hc := referenceLatticeShellActiveModes_card_le χ (t • B) hd N h' (0, 0)
      have hp : ∀ k : ReferenceLatticeRetainedMode χ (t • B) hd N,
          k.1 + (0, 0) = k.1 := by
        intro k
        ext <;> simp
      simp_rw [hp] at hc
      simpa [min_eq_right (le_of_not_ge ho)] using (Finset.card_le_card hs).trans hc
  have hr : (active.card : ℝ) ≤
      ((referenceLatticeShiftedBall (t • B) ((2 : ℝ) ^ (min h h' + 1))).ncard : ℝ) := by
    exact_mod_cast hn
  exact hr.trans (hcount B hB t ht _ (by positivity)).2

/-- A nonempty shell pair has its smaller scale above the compact-family infrared gap. -/
theorem referenceLattice_compact_shellPair_scale_lower
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (χ : ReferenceLatticeProfile) (hB : (t • B).det ≠ 0)
        (N : ℕ) (h h' : ℤ) (p : ℤ × ℤ),
      (((Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ (t • B) hB N =>
        referenceLatticeTorusShellCutoff χ (t • B) h (k.1 + p) ≠ 0)) ∩
       (Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ (t • B) hB N =>
        referenceLatticeTorusShellCutoff χ (t • B) h' k.1 ≠ 0)))).Nonempty →
      c < t * (2 : ℝ) ^ (min h h') := by
  classical
  obtain ⟨c, hc, hgap⟩ := referenceLattice_compact_active_shell_scale_lower K hK hdet
  refine ⟨c, hc, ?_⟩
  intro B hB t ht χ hd N h h' p ⟨k, hk⟩
  have ha := Finset.mem_inter.mp hk
  by_cases ho : h ≤ h'
  · simpa [min_eq_left ho] using hgap B hB t ht χ h (k.1 + p)
      (Finset.mem_filter.mp ha.1).2
  · simpa [min_eq_right (le_of_not_ge ho)] using hgap B hB t ht χ h' k.1
      (Finset.mem_filter.mp ha.2).2

/-- The physical volume scales quadratically under positive dilation. -/
theorem referenceLatticeVolume_dilate (B : Matrix (Fin 2) (Fin 2) ℝ)
    (t : ℝ) : referenceLatticeVolume (t • B) = t ^ 2 * referenceLatticeVolume B := by
  rw [referenceLatticeVolume, Matrix.det_smul, Fintype.card_fin, abs_mul,
    abs_pow, sq_abs, ← referenceLatticeVolume]

/-- Compact shapes give a uniform counting estimate for each finite shell-pair bubble. -/
theorem referenceLattice_compact_shellPair_counting_bound
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (χ : ReferenceLatticeProfile) (hB : (t • B).det ≠ 0)
        (N : ℕ) (h h' : ℤ) (chirality : Bool) (p : ℤ × ℤ),
      ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p‖ ≤
        (referenceLatticeVolume (t • B))⁻¹ *
        (C * ((t * (2 : ℝ) ^ (min h h' + 1)) ^ 2 + 1)) *
        ((2 : ℝ) ^ (-(h - 1)) * (2 : ℝ) ^ (-(h' - 1))) := by
  obtain ⟨C, hC, hcount⟩ := referenceLattice_compact_shellPair_active_count K hK hdet
  refine ⟨C, hC, ?_⟩
  intro B hB t ht χ hd N h h' chirality p
  exact (referenceLatticeFiniteShellPairBubble_norm_le_active_card χ (t • B) hd N h h'
    chirality p).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcount B hB t ht χ hd N h h' p)
        (inv_nonneg.mpr (referenceLatticeVolume_pos (t • B) hd).le)) (by positivity))

/-- The product of inverse shell scales decays in their separation. -/
theorem referenceLattice_shell_scale_product (h h' : ℤ) :
    ((2 : ℝ) ^ min h h') ^ 2 *
      ((2 : ℝ) ^ (-(h - 1)) * (2 : ℝ) ^ (-(h' - 1))) =
        4 * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by
  let scaleBound : ℝ := (2 : ℝ) ^ (-(h - 1)) * (2 : ℝ) ^ (-(h' - 1))
  have hdiffX :
      ((2 : ℝ) ^ min h h') ^ 2 * scaleBound =
        4 * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by
    have hexp : 2 * min h h' - h - h' = -(Int.natAbs (h - h') : ℤ) := by
      by_cases horder : h ≤ h'
      · have hn : (Int.natAbs (h - h') : ℤ) = h' - h := by
          rw [Int.ofNat_natAbs_of_nonpos (by omega : h - h' ≤ 0)]
          omega
        rw [min_eq_left horder, hn]
        omega
      · have horder' : h' ≤ h := le_of_not_ge horder
        have hn : (Int.natAbs (h - h') : ℤ) = h - h' := by
          rw [Int.natAbs_of_nonneg (by omega : 0 ≤ h - h')]
        rw [min_eq_right horder', hn]
        omega
    have hprev (j : ℤ) :
        (2 : ℝ) ^ (-(j - 1)) = 2 * (2 : ℝ) ^ (-j) := by
      have he : -(j - 1) = -j + 1 := by omega
      rw [he, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    have hzpow (a b : ℤ) :
        (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ (a + b) :=
      (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) a b).symm
    calc
      ((2 : ℝ) ^ min h h') ^ 2 * scaleBound =
          4 * (2 : ℝ) ^ (2 * min h h' - h - h') := by
            dsimp [scaleBound]
            rw [hprev h, hprev h']
            calc
              ((2 : ℝ) ^ min h h') ^ 2 *
                  (2 * (2 : ℝ) ^ (-h) * (2 * (2 : ℝ) ^ (-h'))) =
                  4 * ((2 : ℝ) ^ min h h') ^ 2 *
                    (2 : ℝ) ^ (-h) * (2 : ℝ) ^ (-h') := by ring
              _ = 4 * (2 : ℝ) ^ (2 * min h h' - h - h') := by
                rw [pow_two]
                calc
                  4 * ((2 : ℝ) ^ min h h' * (2 : ℝ) ^ min h h') *
                      (2 : ℝ) ^ (-h) * (2 : ℝ) ^ (-h') =
                    4 * (((2 : ℝ) ^ min h h' * (2 : ℝ) ^ min h h') *
                      (2 : ℝ) ^ (-h) * (2 : ℝ) ^ (-h')) := by ring
                  _ = 4 * ((2 : ℝ) ^ (min h h' + min h h') *
                      (2 : ℝ) ^ (-h) * (2 : ℝ) ^ (-h')) := by
                        rw [hzpow (min h h') (min h h')]
                  _ = 4 * ((2 : ℝ) ^ (min h h' + min h h' - h) *
                      (2 : ℝ) ^ (-h')) := by
                        rw [hzpow (min h h' + min h h') (-h)]
                        congr 2
                  _ = 4 * (2 : ℝ) ^ (2 * min h h' - h - h') := by
                        rw [hzpow (min h h' + min h h' - h) (-h')]
                        congr 2
                        omega
      _ = 4 * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by rw [hexp]
  exact hdiffX

/-- Shell-pair bubbles decay geometrically in the difference of shell indices,
uniformly over a compact family of unit-volume shapes and positive dilations. -/
theorem referenceLattice_compact_shellPair_norm_le
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (χ : ReferenceLatticeProfile) (hB : (t • B).det ≠ 0)
        (N : ℕ) (h h' : ℤ) (chirality : Bool) (p : ℤ × ℤ),
      ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p‖ ≤
        C * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by
  classical
  obtain ⟨C, hC, hcount⟩ := referenceLattice_compact_shellPair_active_count K hK hdet
  obtain ⟨c, hc, hgap⟩ := referenceLattice_compact_shellPair_scale_lower K hK hdet
  refine ⟨4 * C * (4 + c⁻¹ ^ 2), by positivity, ?_⟩
  intro B hB t ht χ hd N h h' chirality p
  let active := (Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ (t • B) hd N =>
    referenceLatticeTorusShellCutoff χ (t • B) h (k.1 + p) ≠ 0)) ∩
    (Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ (t • B) hd N =>
    referenceLatticeTorusShellCutoff χ (t • B) h' k.1 ≠ 0))
  let x : ℝ := (2 : ℝ) ^ min h h'
  let d : ℝ := (2 : ℝ) ^ (-(h - 1)) * (2 : ℝ) ^ (-(h' - 1))
  have hx : 0 < x := by dsimp [x]; positivity
  have hdpos : 0 ≤ d := by dsimp [d]; positivity
  have hb := referenceLatticeFiniteShellPairBubble_norm_le_active_card χ (t • B) hd N h h' chirality p
  change ‖referenceLatticeFiniteShellPairBubble χ (t • B) hd N h h' chirality p‖ ≤
    (referenceLatticeVolume (t • B))⁻¹ * (active.card : ℝ) * d at hb
  rw [referenceLatticeVolume_dilate, hvol B hB, mul_one] at hb
  by_cases he : active.Nonempty
  · have hg : c < t * x := hgap B hB t ht χ hd N h h' p he
    have hmin : (2 : ℝ) ^ (min h h' + 1) = 2 * x := by
      dsimp [x]
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    have hct := hcount B hB t ht χ hd N h h' p
    change (active.card : ℝ) ≤ C * ((t * (2 : ℝ) ^ (min h h' + 1)) ^ 2 + 1) at hct
    rw [hmin] at hct
    have hy : 1 ≤ c⁻¹ ^ 2 * (t * x) ^ 2 := by
      have hy' : 1 ≤ c⁻¹ * (t * x) := by
        rw [← div_eq_inv_mul]
        exact (one_le_div hc).2 hg.le
      nlinarith [sq_nonneg (c⁻¹ * (t * x) - 1)]
    have hct' : (active.card : ℝ) ≤ C * (4 + c⁻¹ ^ 2) * (t * x) ^ 2 := by
      nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hy)]
    have hscale : x ^ 2 * d = 4 * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by
      exact referenceLattice_shell_scale_product h h'
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hct' (inv_nonneg.mpr (sq_nonneg t))) hdpos
    have htne : t ≠ 0 := ht.ne'
    have halg : (t ^ 2)⁻¹ * (C * (4 + c⁻¹ ^ 2) * (t * x) ^ 2) * d =
        (4 * C * (4 + c⁻¹ ^ 2)) * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by
      field_simp
      nlinarith [hscale]
    exact hb.trans (hm.trans_eq halg)
  · have hz : active = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    simp [hz] at hb
    rw [hb]
    simp
    positivity

end TiltedIsing.Impl.RG
