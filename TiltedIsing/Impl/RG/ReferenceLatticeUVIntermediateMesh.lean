-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVInfraredGap
import Mathlib.Tactic

/-! # Shell bounds at bounded mesh -/

@[expose] public section
namespace TiltedIsing.Impl.RG

theorem referenceLattice_compact_dilated_shell_position_bound_up_to
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ M : ℝ, 0 < M → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ h : ℤ,
      (2 : ℝ) ^ h * (t * a) ≤ M → ∀ (chirality : Bool) (x : ℝ × ℝ),
      ‖referenceLatticeTorusShellImageKernel χ (t • B) h chirality x‖ ≤
        C * (2 : ℝ) ^ h * Real.exp (c * Real.sqrt ((2 : ℝ) ^ h * momentumNorm x)) /
          ((2 : ℝ) ^ h * (t * a)) ^ 2 := by
  obtain ⟨a, ha, hcoerce⟩ := referenceLattice_compact_dilated_coercivity K hK hdet
  refine ⟨a, ha, ?_⟩
  intro M hM
  obtain ⟨C, c, hC, hc, hdec⟩ := referenceLatticeShellProfilePropagator_inverse_fourier_decay χ
  obtain ⟨D, hD, hsum⟩ := infrared_exp_sqrt_lattice_sum c M hc hM
  refine ⟨C * D, c, mul_pos hC hD, hc, ?_⟩
  intro B hB t ht h hmesh chirality x
  let s : ℝ := (2 : ℝ) ^ h
  let r : ℝ := s * (t * a)
  have hs : 0 < s := by dsimp [s]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨he, heb⟩ := hsum r hr hmesh
  let A : ℝ := C * s * Real.exp (c * Real.sqrt (s * momentumNorm x))
  let f : ℤ × ℤ → ℂ := fun n => referenceDensityTorusImageSign n *
    shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h chirality)
      (-x + referenceLatticeMatrixApply (t • B) ((n.1 : ℝ), (n.2 : ℝ)))
  have hb (n : ℤ × ℤ) : ‖f n‖ ≤ A * Real.exp
      (-c * Real.sqrt (r * momentumNorm ((n.1 : ℝ), (n.2 : ℝ)))) := by
    let v := referenceLatticeMatrixApply (t • B) ((n.1 : ℝ), (n.2 : ℝ))
    have hv : momentumNorm v ≤ momentumNorm (-x + v) + momentumNorm x := by
      have hid : v = (-x + v) + x := by abel
      have hn (q : ℝ × ℝ) : momentumNorm q = ‖(⟨q.1, q.2⟩ : ℂ)‖ := by
        simp [momentumNorm, Complex.norm_def, Complex.normSq_apply, pow_two]
      conv_lhs => rw [hid]
      rw [hn ((-x + v) + x), hn (-x + v), hn x]
      have heq : (⟨((-x + v) + x).1, ((-x + v) + x).2⟩ : ℂ) =
          (⟨(-x + v).1, (-x + v).2⟩ : ℂ) + (⟨x.1, x.2⟩ : ℂ) := rfl
      rw [heq]
      exact norm_add_le _ _
    have harg : r * momentumNorm ((n.1 : ℝ), (n.2 : ℝ)) ≤
        s * momentumNorm (-x + v) + s * momentumNorm x := by
      dsimp [r]
      nlinarith [hcoerce B hB t ht ((n.1 : ℝ), (n.2 : ℝ))]
    have hsqrt : Real.sqrt (r * momentumNorm ((n.1 : ℝ), (n.2 : ℝ))) ≤
        Real.sqrt (s * momentumNorm (-x + v)) + Real.sqrt (s * momentumNorm x) := by
      calc
        _ ≤ Real.sqrt (s * momentumNorm (-x + v) + s * momentumNorm x) := Real.sqrt_le_sqrt harg
        _ ≤ _ := by
          have h1 := Real.sq_sqrt (mul_nonneg hs.le (momentumNorm_nonneg (-x + v)))
          have h2 := Real.sq_sqrt (mul_nonneg hs.le (momentumNorm_nonneg x))
          have h3 := Real.sq_sqrt (add_nonneg
            (mul_nonneg hs.le (momentumNorm_nonneg (-x + v)))
            (mul_nonneg hs.le (momentumNorm_nonneg x)))
          nlinarith [Real.sqrt_nonneg (s * momentumNorm (-x + v)),
            Real.sqrt_nonneg (s * momentumNorm x),
            Real.sqrt_nonneg (s * momentumNorm (-x + v) + s * momentumNorm x)]
    have hexp : Real.exp (-c * Real.sqrt (s * momentumNorm (-x + v))) ≤
        Real.exp (c * Real.sqrt (s * momentumNorm x)) *
          Real.exp (-c * Real.sqrt (r * momentumNorm ((n.1 : ℝ), (n.2 : ℝ)))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hsign : ‖referenceDensityTorusImageSign n‖ = 1 := by
      by_cases hn : Even (n.1 + n.2) <;> simp [referenceDensityTorusImageSign, hn]
    dsimp [f]
    rw [norm_mul, hsign, one_mul]
    calc
      _ ≤ C * s * Real.exp (-c * Real.sqrt (s * momentumNorm (-x + v))) := by
        simpa [s, v] using hdec h chirality (-x + v)
      _ ≤ C * s * (Real.exp (c * Real.sqrt (s * momentumNorm x)) *
          Real.exp (-c * Real.sqrt (r * momentumNorm ((n.1 : ℝ), (n.2 : ℝ))))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by dsimp [A]; ring
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hm : Summable (fun n : ℤ × ℤ => A * Real.exp
      (-c * Real.sqrt (r * momentumNorm ((n.1 : ℝ), (n.2 : ℝ))))) := he.mul_left A
  have hf : Summable (fun n => ‖f n‖) := hm.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  calc
    ‖referenceLatticeTorusShellImageKernel χ (t • B) h chirality x‖ = ‖∑' n, f n‖ := rfl
    _ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hf
    _ ≤ ∑' n : ℤ × ℤ, A * Real.exp
        (-c * Real.sqrt (r * momentumNorm ((n.1 : ℝ), (n.2 : ℝ)))) := hf.tsum_le_tsum hb hm
    _ = A * (∑' n : ℤ × ℤ, Real.exp
        (-c * Real.sqrt (r * momentumNorm ((n.1 : ℝ), (n.2 : ℝ))))) := tsum_mul_left
    _ ≤ A * (D / r ^ 2) := mul_le_mul_of_nonneg_left heb hA
    _ = _ := by dsimp [A, s, r]; ring

theorem referenceLattice_compact_dilated_shell_cell_bound_up_to
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ h : ℤ,
      (2 : ℝ) ^ h * (t * a) ≤ M → ∀ (chirality : Bool) (u : ℝ × ℝ),
      momentumNorm u ≤ 1 →
      ‖referenceLatticeTorusShellImageKernel χ (t • B) h chirality
        (referenceLatticeMatrixApply (t • B) u)‖ ≤
        C * (2 : ℝ) ^ h / ((2 : ℝ) ^ h * (t * a)) ^ 2 := by
  obtain ⟨E, hE, hupper⟩ := referenceLattice_compact_uniform_upper_bound K hK
  obtain ⟨a, ha, hb⟩ := referenceLattice_compact_dilated_shell_position_bound_up_to χ K hK hdet
  refine ⟨a, ha, ?_⟩
  intro M hM
  obtain ⟨C, c, hC, hc, hb⟩ := hb M hM
  refine ⟨C * Real.exp (c * Real.sqrt (E * M / a)), by positivity, ?_⟩
  intro B hB t ht h hm chirality u hu
  have hmat : referenceLatticeMatrixApply (t • B) u =
      t • referenceLatticeMatrixApply B u := by
    ext <;> simp [referenceLatticeMatrixApply] <;> ring
  have hx : (2 : ℝ) ^ h * momentumNorm (referenceLatticeMatrixApply (t • B) u) ≤ E * M / a := by
    rw [hmat]
    change (2 : ℝ) ^ h * momentumNorm
      (t * (referenceLatticeMatrixApply B u).1, t * (referenceLatticeMatrixApply B u).2) ≤ E * M / a
    rw [momentumNorm_scale _ _ ht]
    have hbound : momentumNorm (referenceLatticeMatrixApply B u) ≤ E := by
      calc
        _ ≤ E * momentumNorm u := hupper B hB u
        _ ≤ E * 1 := mul_le_mul_of_nonneg_left hu hE.le
        _ = E := mul_one _
    have hs : 0 < (2 : ℝ) ^ h := by positivity
    apply (le_div_iff₀ ha).2
    nlinarith [mul_nonneg (mul_pos hs ht).le (sub_nonneg.mpr hbound),
      mul_nonneg hE.le (sub_nonneg.mpr hm)]
  have he : Real.exp (c * Real.sqrt ((2 : ℝ) ^ h *
      momentumNorm (referenceLatticeMatrixApply (t • B) u))) ≤
      Real.exp (c * Real.sqrt (E * M / a)) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) hc.le)
  calc
    _ ≤ C * (2 : ℝ) ^ h * Real.exp (c * Real.sqrt ((2 : ℝ) ^ h *
        momentumNorm (referenceLatticeMatrixApply (t • B) u))) /
          ((2 : ℝ) ^ h * (t * a)) ^ 2 := hb B hB t ht h hm chirality _
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      calc
        _ ≤ C * (2 : ℝ) ^ h * Real.exp (c * Real.sqrt (E * M / a)) :=
          mul_le_mul_of_nonneg_left he (by positivity)
        _ = _ := by ring

/-- The small-mesh estimate holds uniformly at every lattice coordinate. -/
theorem referenceLattice_compact_dilated_shell_all_coordinates_bound_up_to
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ h : ℤ,
      (2 : ℝ) ^ h * (t * a) ≤ M → ∀ (chirality : Bool) (u : ℝ × ℝ),
      ‖referenceLatticeTorusShellImageKernel χ (t • B) h chirality
        (referenceLatticeMatrixApply (t • B) u)‖ ≤
        C * (2 : ℝ) ^ h / ((2 : ℝ) ^ h * (t * a)) ^ 2 := by
  obtain ⟨a, ha, hb⟩ := referenceLattice_compact_dilated_shell_cell_bound_up_to χ K hK hdet
  refine ⟨a, ha, ?_⟩
  intro M hM
  obtain ⟨C, hC, hb⟩ := hb M hM
  refine ⟨C, hC, ?_⟩
  intro B hB t ht h hm chirality u
  obtain ⟨v, m, huv, hv⟩ := referenceLattice_centered_representative u
  have hmat : referenceLatticeMatrixApply (t • B) u =
      referenceLatticeMatrixApply (t • B) v +
        referenceLatticeMatrixApply (t • B) ((m.1 : ℝ), (m.2 : ℝ)) := by
    rw [huv]
    ext <;> simp [referenceLatticeMatrixApply] <;> ring
  rw [hmat, referenceLatticeTorusShellImageKernel_add_period, norm_mul,
    referenceLattice_imageSign_norm, one_mul]
  exact hb B hB t ht h hm chirality v hv

/-- Uniform small-mesh estimate at every physical position. -/
theorem referenceLattice_compact_dilated_shell_all_positions_bound_up_to
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ h : ℤ,
      (2 : ℝ) ^ h * (t * a) ≤ M → ∀ (chirality : Bool) (x : ℝ × ℝ),
      ‖referenceLatticeTorusShellImageKernel χ (t • B) h chirality x‖ ≤
        C * (2 : ℝ) ^ h / ((2 : ℝ) ^ h * (t * a)) ^ 2 := by
  obtain ⟨a, ha, hb⟩ := referenceLattice_compact_dilated_shell_all_coordinates_bound_up_to χ K hK hdet
  refine ⟨a, ha, ?_⟩
  intro M hM
  obtain ⟨C, hC, hb⟩ := hb M hM
  refine ⟨C, hC, ?_⟩
  intro B hB t ht h hm chirality x
  have hx : referenceLatticeMatrixApply (t • B)
      (t⁻¹ • referenceLatticeMatrixApply B⁻¹ x) = x := by
    rw [referenceLatticeMatrixApply_smul_matrix, referenceLatticeMatrixApply_smul,
      referenceLatticeMatrixApply_mul,
      Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr (hdet B hB)),
      referenceLatticeMatrixApply_one, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  simpa only [hx] using hb B hB t ht h hm chirality
    (t⁻¹ • referenceLatticeMatrixApply B⁻¹ x)

end TiltedIsing.Impl.RG
