-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShellPoisson
import Mathlib.Tactic

@[expose] public section
open MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff
namespace TiltedIsing.Impl.RG

/-- At the origin, shell image kernels on dilated compact shape families
have a common lattice-counting bound when the scaled mesh is at most one. -/
theorem referenceLattice_compact_dilated_shell_origin_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ h : ℤ, (2 : ℝ) ^ h * (t * a) ≤ 1 → ∀ chirality : Bool,
      ‖referenceLatticeTorusShellImageKernel χ (t • B) h chirality 0‖ ≤
        C * (2 : ℝ) ^ h / ((2 : ℝ) ^ h * (t * a)) ^ 2 := by
  obtain ⟨a, ha, hcoerce⟩ := referenceLattice_compact_dilated_coercivity K hK hdet
  obtain ⟨C, c, hC, hc, hdec⟩ := referenceLatticeShellProfilePropagator_inverse_fourier_decay χ
  obtain ⟨D, hD, hsum⟩ := infrared_exp_sqrt_lattice_sum c 1 hc zero_lt_one
  refine ⟨a, C * D, ha, mul_pos hC hD, ?_⟩
  intro B hB t ht h hmesh chirality
  let s : ℝ := (2 : ℝ) ^ h
  let r : ℝ := s * (t * a)
  have hs : 0 < s := by dsimp [s]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := hmesh
  obtain ⟨he, heb⟩ := hsum r hr hr1
  let f : ℤ × ℤ → ℂ := fun n => referenceDensityTorusImageSign n *
    shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h chirality)
      (-(0 : ℝ × ℝ) + referenceLatticeMatrixApply (t • B) ((n.1 : ℝ), (n.2 : ℝ)))
  have hb (n : ℤ × ℤ) : ‖f n‖ ≤ C * s * Real.exp
      (-c * Real.sqrt (r * momentumNorm ((n.1 : ℝ), (n.2 : ℝ)))) := by
    have hn := hcoerce B hB t ht ((n.1 : ℝ), (n.2 : ℝ))
    have he' : Real.exp (-c * Real.sqrt (s * momentumNorm
        (referenceLatticeMatrixApply (t • B) ((n.1 : ℝ), (n.2 : ℝ))))) ≤
        Real.exp (-c * Real.sqrt (r * momentumNorm ((n.1 : ℝ), (n.2 : ℝ)))) := by
      apply Real.exp_le_exp.mpr
      have hsq : Real.sqrt (r * momentumNorm ((n.1 : ℝ), (n.2 : ℝ))) ≤
          Real.sqrt (s * momentumNorm (referenceLatticeMatrixApply (t • B)
            ((n.1 : ℝ), (n.2 : ℝ)))) := Real.sqrt_le_sqrt (by dsimp [r]; nlinarith)
      nlinarith
    have hsign : ‖referenceDensityTorusImageSign n‖ = 1 := by
      by_cases hn : Even (n.1 + n.2) <;> simp [referenceDensityTorusImageSign, hn]
    dsimp [f]
    simp only [neg_zero, zero_add, norm_mul, hsign, one_mul]
    have hd := hdec h chirality
      (referenceLatticeMatrixApply (t • B) ((n.1 : ℝ), (n.2 : ℝ)))
    exact (show _ ≤ C * s * Real.exp (-c * Real.sqrt (s * momentumNorm
      (referenceLatticeMatrixApply (t • B) ((n.1 : ℝ), (n.2 : ℝ))))) by simpa [s] using hd).trans
      (mul_le_mul_of_nonneg_left he' (by positivity))
  have hm : Summable (fun n : ℤ × ℤ => C * s * Real.exp
      (-c * Real.sqrt (r * momentumNorm ((n.1 : ℝ), (n.2 : ℝ))))) := he.mul_left (C * s)
  have hf : Summable (fun n => ‖f n‖) := hm.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  calc
    ‖referenceLatticeTorusShellImageKernel χ (t • B) h chirality 0‖ = ‖∑' n, f n‖ := rfl
    _ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hf
    _ ≤ ∑' n : ℤ × ℤ, C * s * Real.exp
        (-c * Real.sqrt (r * momentumNorm ((n.1 : ℝ), (n.2 : ℝ)))) := hf.tsum_le_tsum hb hm
    _ = C * s * (∑' n : ℤ × ℤ, Real.exp
        (-c * Real.sqrt (r * momentumNorm ((n.1 : ℝ), (n.2 : ℝ))))) := tsum_mul_left
    _ ≤ C * s * (D / r ^ 2) := mul_le_mul_of_nonneg_left heb (by positivity)
    _ = _ := by dsimp [s, r]; ring

/-- A uniformly dilated compact family has a common shell image bound at
arbitrary positions, with the explicit cost of translating the decay centre. -/
theorem referenceLattice_compact_dilated_shell_position_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C c : ℝ, 0 < a ∧ 0 < C ∧ 0 < c ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ h : ℤ,
      (2 : ℝ) ^ h * (t * a) ≤ 1 → ∀ (chirality : Bool) (x : ℝ × ℝ),
      ‖referenceLatticeTorusShellImageKernel χ (t • B) h chirality x‖ ≤
        C * (2 : ℝ) ^ h * Real.exp (c * Real.sqrt ((2 : ℝ) ^ h * momentumNorm x)) /
          ((2 : ℝ) ^ h * (t * a)) ^ 2 := by
  obtain ⟨a, ha, hcoerce⟩ := referenceLattice_compact_dilated_coercivity K hK hdet
  obtain ⟨C, c, hC, hc, hdec⟩ := referenceLatticeShellProfilePropagator_inverse_fourier_decay χ
  obtain ⟨D, hD, hsum⟩ := infrared_exp_sqrt_lattice_sum c 1 hc zero_lt_one
  refine ⟨a, C * D, c, ha, mul_pos hC hD, hc, ?_⟩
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

/-- A uniformly dilated compact family has a common shell image bound at
arbitrary positions, in the large-mesh regime, with the cost of translating the decay centre. -/
theorem referenceLattice_compact_dilated_shell_position_large_mesh_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C c : ℝ, 0 < a ∧ 0 < C ∧ 0 < c ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ h : ℤ,
      1 ≤ (2 : ℝ) ^ h * (t * a) → ∀ (chirality : Bool) (x : ℝ × ℝ),
      ‖referenceLatticeTorusShellImageKernel χ (t • B) h chirality x‖ ≤
        C * (2 : ℝ) ^ h * Real.exp (c * Real.sqrt ((2 : ℝ) ^ h * momentumNorm x)) := by
  obtain ⟨a, ha, hcoerce⟩ := referenceLattice_compact_dilated_coercivity K hK hdet
  obtain ⟨C, c, hC, hc, hdec⟩ := referenceLatticeShellProfilePropagator_inverse_fourier_decay χ
  obtain ⟨D, hD, hsum⟩ := infrared_exp_sqrt_lattice_sum c 1 hc zero_lt_one
  refine ⟨a, C * D, c, ha, mul_pos hC hD, hc, ?_⟩
  intro B hB t ht h hmesh chirality x
  let s : ℝ := (2 : ℝ) ^ h
  let r : ℝ := 1
  have hs : 0 < s := by dsimp [s]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨he, heb⟩ := hsum r hr (by dsimp [r]; exact le_rfl)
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
      have hn := momentumNorm_nonneg ((n.1 : ℝ), (n.2 : ℝ))
      have hc₀ := hcoerce B hB t ht ((n.1 : ℝ), (n.2 : ℝ))
      have hm : 1 ≤ s * (t * a) := hmesh
      nlinarith [mul_nonneg (sub_nonneg.mpr hm) hn, mul_nonneg hs.le (sub_nonneg.mpr hc₀)]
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

/-- On a bounded scaled-position region, the small-mesh shell image estimate
has constants uniform over the compact family. -/
theorem referenceLattice_compact_dilated_shell_scaled_position_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) (R : ℝ) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ h : ℤ,
      (2 : ℝ) ^ h * (t * a) ≤ 1 → ∀ (chirality : Bool) (x : ℝ × ℝ),
      (2 : ℝ) ^ h * momentumNorm x ≤ R →
      ‖referenceLatticeTorusShellImageKernel χ (t • B) h chirality x‖ ≤
        C * (2 : ℝ) ^ h / ((2 : ℝ) ^ h * (t * a)) ^ 2 := by
  obtain ⟨a, C, c, ha, hC, hc, hb⟩ :=
    referenceLattice_compact_dilated_shell_position_bound χ K hK hdet
  refine ⟨a, C * Real.exp (c * Real.sqrt R), ha, by positivity, ?_⟩
  intro B hB t ht h hm chirality x hx
  have he : Real.exp (c * Real.sqrt ((2 : ℝ) ^ h * momentumNorm x)) ≤
      Real.exp (c * Real.sqrt R) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) hc.le)
  calc
    _ ≤ C * (2 : ℝ) ^ h * Real.exp (c * Real.sqrt ((2 : ℝ) ^ h * momentumNorm x)) /
          ((2 : ℝ) ^ h * (t * a)) ^ 2 := hb B hB t ht h hm chirality x
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      calc
        _ ≤ C * (2 : ℝ) ^ h * Real.exp (c * Real.sqrt R) :=
          mul_le_mul_of_nonneg_left he (by positivity)
        _ = _ := by ring

/-- On a bounded scaled-position region, the large-mesh shell image estimate
has constants uniform over the compact family. -/
theorem referenceLattice_compact_dilated_shell_scaled_position_large_mesh_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) (R : ℝ) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ h : ℤ,
      1 ≤ (2 : ℝ) ^ h * (t * a) → ∀ (chirality : Bool) (x : ℝ × ℝ),
      (2 : ℝ) ^ h * momentumNorm x ≤ R →
      ‖referenceLatticeTorusShellImageKernel χ (t • B) h chirality x‖ ≤
        C * (2 : ℝ) ^ h := by
  obtain ⟨a, C, c, ha, hC, hc, hb⟩ :=
    referenceLattice_compact_dilated_shell_position_large_mesh_bound χ K hK hdet
  refine ⟨a, C * Real.exp (c * Real.sqrt R), ha, by positivity, ?_⟩
  intro B hB t ht h hm chirality x hx
  have he : Real.exp (c * Real.sqrt ((2 : ℝ) ^ h * momentumNorm x)) ≤
      Real.exp (c * Real.sqrt R) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) hc.le)
  calc
    _ ≤ C * (2 : ℝ) ^ h * Real.exp (c * Real.sqrt ((2 : ℝ) ^ h * momentumNorm x)) :=
      hb B hB t ht h hm chirality x
    _ ≤ C * (2 : ℝ) ^ h * Real.exp (c * Real.sqrt R) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

/-- A compact family of matrices has a common upper bound on its action. -/
theorem referenceLattice_compact_uniform_upper_bound
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K) :
    ∃ E : ℝ, 0 < E ∧ ∀ B ∈ K, ∀ u : ℝ × ℝ,
      momentumNorm (referenceLatticeMatrixApply B u) ≤ E * momentumNorm u := by
  have hc : Continuous (referenceLatticeEntrySum : Matrix (Fin 2) (Fin 2) ℝ → ℝ) := by
    unfold referenceLatticeEntrySum
    fun_prop
  obtain ⟨M, hM⟩ := hK.bddAbove_image hc.continuousOn
  let E : ℝ := max M 1
  have hE : 0 < E := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨Real.sqrt 2 * E, by positivity, ?_⟩
  intro B hB u
  have hentry : referenceLatticeEntrySum B ≤ E :=
    (hM ⟨B, hB, rfl⟩).trans (le_max_left _ _)
  have hc₀ := referenceLatticeMatrixApply_abs_le B u
  have hv : ‖referenceLatticeMatrixApply B u‖ ≤ E * momentumNorm u := by
    rw [Prod.norm_def]
    apply max_le
    · rw [Real.norm_eq_abs]
      exact hc₀.1.trans (mul_le_mul_of_nonneg_right hentry (momentumNorm_nonneg u))
    · rw [Real.norm_eq_abs]
      exact hc₀.2.trans (mul_le_mul_of_nonneg_right hentry (momentumNorm_nonneg u))
  calc
    _ ≤ Real.sqrt 2 * ‖referenceLatticeMatrixApply B u‖ :=
      momentumNorm_le_sqrt_two_mul_productNorm _
    _ ≤ Real.sqrt 2 * (E * momentumNorm u) :=
      mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- Uniform small-mesh estimate on the image of the unit coordinate ball. -/
theorem referenceLattice_compact_dilated_shell_cell_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ h : ℤ,
      (2 : ℝ) ^ h * (t * a) ≤ 1 → ∀ (chirality : Bool) (u : ℝ × ℝ),
      momentumNorm u ≤ 1 →
      ‖referenceLatticeTorusShellImageKernel χ (t • B) h chirality
        (referenceLatticeMatrixApply (t • B) u)‖ ≤
        C * (2 : ℝ) ^ h / ((2 : ℝ) ^ h * (t * a)) ^ 2 := by
  obtain ⟨E, hE, hupper⟩ := referenceLattice_compact_uniform_upper_bound K hK
  obtain ⟨a, C, c, ha, hC, hc, hb⟩ :=
    referenceLattice_compact_dilated_shell_position_bound χ K hK hdet
  refine ⟨a, C * Real.exp (c * Real.sqrt (E / a)), ha, by positivity, ?_⟩
  intro B hB t ht h hm chirality u hu
  have hmat : referenceLatticeMatrixApply (t • B) u =
      t • referenceLatticeMatrixApply B u := by
    ext <;> simp [referenceLatticeMatrixApply] <;> ring
  have hx : (2 : ℝ) ^ h * momentumNorm (referenceLatticeMatrixApply (t • B) u) ≤ E / a := by
    rw [hmat]
    change (2 : ℝ) ^ h * momentumNorm
      (t * (referenceLatticeMatrixApply B u).1, t * (referenceLatticeMatrixApply B u).2) ≤ E / a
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
      Real.exp (c * Real.sqrt (E / a)) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) hc.le)
  calc
    _ ≤ C * (2 : ℝ) ^ h * Real.exp (c * Real.sqrt ((2 : ℝ) ^ h *
        momentumNorm (referenceLatticeMatrixApply (t • B) u))) /
          ((2 : ℝ) ^ h * (t * a)) ^ 2 := hb B hB t ht h hm chirality _
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      calc
        _ ≤ C * (2 : ℝ) ^ h * Real.exp (c * Real.sqrt (E / a)) :=
          mul_le_mul_of_nonneg_left he (by positivity)
        _ = _ := by ring

/-- The small-mesh estimate holds uniformly at every lattice coordinate. -/
theorem referenceLattice_compact_dilated_shell_all_coordinates_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ h : ℤ,
      (2 : ℝ) ^ h * (t * a) ≤ 1 → ∀ (chirality : Bool) (u : ℝ × ℝ),
      ‖referenceLatticeTorusShellImageKernel χ (t • B) h chirality
        (referenceLatticeMatrixApply (t • B) u)‖ ≤
        C * (2 : ℝ) ^ h / ((2 : ℝ) ^ h * (t * a)) ^ 2 := by
  obtain ⟨a, C, ha, hC, hb⟩ := referenceLattice_compact_dilated_shell_cell_bound χ K hK hdet
  refine ⟨a, C, ha, hC, ?_⟩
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
theorem referenceLattice_compact_dilated_shell_all_positions_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ h : ℤ,
      (2 : ℝ) ^ h * (t * a) ≤ 1 → ∀ (chirality : Bool) (x : ℝ × ℝ),
      ‖referenceLatticeTorusShellImageKernel χ (t • B) h chirality x‖ ≤
        C * (2 : ℝ) ^ h / ((2 : ℝ) ^ h * (t * a)) ^ 2 := by
  obtain ⟨a, C, ha, hC, hb⟩ :=
    referenceLattice_compact_dilated_shell_all_coordinates_bound χ K hK hdet
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hB t ht h hm chirality x
  have hx : referenceLatticeMatrixApply (t • B)
      (t⁻¹ • referenceLatticeMatrixApply B⁻¹ x) = x := by
    rw [referenceLatticeMatrixApply_smul_matrix, referenceLatticeMatrixApply_smul,
      referenceLatticeMatrixApply_mul,
      Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr (hdet B hB)),
      referenceLatticeMatrixApply_one, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  simpa only [hx] using hb B hB t ht h hm chirality
    (t⁻¹ • referenceLatticeMatrixApply B⁻¹ x)

/-- The stretched-exponential lattice sum is uniformly bounded when its centre
lies in the unit coordinate ball. -/
theorem referenceLattice_shifted_exp_sqrt_sum_bound (c : ℝ) (hc : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ u : ℝ × ℝ, momentumNorm u ≤ 1 →
      Summable (fun n : ℤ × ℤ => Real.exp
        (-c * Real.sqrt (momentumNorm (((n.1 : ℝ), (n.2 : ℝ)) - u)))) ∧
      (∑' n : ℤ × ℤ, Real.exp
        (-c * Real.sqrt (momentumNorm (((n.1 : ℝ), (n.2 : ℝ)) - u)))) ≤ D := by
  obtain ⟨D, hD, hsum⟩ := infrared_exp_sqrt_lattice_sum c 1 hc zero_lt_one
  obtain ⟨he, heb⟩ := hsum 1 zero_lt_one le_rfl
  refine ⟨Real.exp c * D, mul_pos (Real.exp_pos _) hD, ?_⟩
  intro u hu
  have hb (n : ℤ × ℤ) : Real.exp
      (-c * Real.sqrt (momentumNorm (((n.1 : ℝ), (n.2 : ℝ)) - u))) ≤
      Real.exp c * Real.exp (-c * Real.sqrt (momentumNorm ((n.1 : ℝ), (n.2 : ℝ)))) := by
    have hn (q : ℝ × ℝ) : momentumNorm q = ‖(⟨q.1, q.2⟩ : ℂ)‖ := by
      simp [momentumNorm, Complex.norm_def, Complex.normSq_apply, pow_two]
    have htri : momentumNorm ((n.1 : ℝ), (n.2 : ℝ)) ≤
        momentumNorm (((n.1 : ℝ), (n.2 : ℝ)) - u) + momentumNorm u := by
      rw [hn, hn, hn]
      have h := norm_add_le (⟨(((n.1 : ℝ), (n.2 : ℝ)) - u).1,
        (((n.1 : ℝ), (n.2 : ℝ)) - u).2⟩ : ℂ) (⟨u.1, u.2⟩ : ℂ)
      have heq : (⟨(((n.1 : ℝ), (n.2 : ℝ)) - u).1,
          (((n.1 : ℝ), (n.2 : ℝ)) - u).2⟩ : ℂ) + (⟨u.1, u.2⟩ : ℂ) =
          (⟨(n.1 : ℝ), (n.2 : ℝ)⟩ : ℂ) := by
        apply Complex.ext <;> simp <;> ring
      rw [heq] at h
      exact h
    have hsqrt : Real.sqrt (momentumNorm ((n.1 : ℝ), (n.2 : ℝ))) ≤
        Real.sqrt (momentumNorm (((n.1 : ℝ), (n.2 : ℝ)) - u)) + 1 := by
      have h1 := Real.sq_sqrt (momentumNorm_nonneg (((n.1 : ℝ), (n.2 : ℝ)) - u))
      have h2 := Real.sq_sqrt (momentumNorm_nonneg ((n.1 : ℝ), (n.2 : ℝ)))
      nlinarith [Real.sqrt_nonneg (momentumNorm (((n.1 : ℝ), (n.2 : ℝ)) - u)),
        Real.sqrt_nonneg (momentumNorm ((n.1 : ℝ), (n.2 : ℝ)))]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hm : Summable (fun n : ℤ × ℤ => Real.exp c *
      Real.exp (-c * Real.sqrt (momentumNorm ((n.1 : ℝ), (n.2 : ℝ))))) := by
    simpa using he.mul_left (Real.exp c)
  have hf := hm.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hb
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∑' n : ℤ × ℤ, Real.exp c *
        Real.exp (-c * Real.sqrt (momentumNorm ((n.1 : ℝ), (n.2 : ℝ)))) := hf.tsum_le_tsum hb hm
    _ = Real.exp c * (∑' n : ℤ × ℤ,
        Real.exp (-c * Real.sqrt (momentumNorm ((n.1 : ℝ), (n.2 : ℝ))))) := tsum_mul_left
    _ ≤ Real.exp c * D := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      simpa using heb

/-- In the large-mesh regime the shell image is uniformly bounded on a
centred coordinate cell, with constants common to a compact shape family. -/
theorem referenceLattice_compact_dilated_shell_large_mesh_cell_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ h : ℤ,
      1 ≤ (2 : ℝ) ^ h * (t * a) → ∀ (chirality : Bool) (u : ℝ × ℝ),
      momentumNorm u ≤ 1 →
      ‖referenceLatticeTorusShellImageKernel χ (t • B) h chirality
        (referenceLatticeMatrixApply (t • B) u)‖ ≤ C * (2 : ℝ) ^ h := by
  obtain ⟨a, ha, hcoerce⟩ := referenceLattice_compact_dilated_coercivity K hK hdet
  obtain ⟨C, c, hC, hc, hdec⟩ := referenceLatticeShellProfilePropagator_inverse_fourier_decay χ
  obtain ⟨D, hD, hsum⟩ := referenceLattice_shifted_exp_sqrt_sum_bound c hc
  refine ⟨a, C * D, ha, mul_pos hC hD, ?_⟩
  intro B hB t ht h hmesh chirality u hu
  obtain ⟨he, heb⟩ := hsum u hu
  let s : ℝ := (2 : ℝ) ^ h
  have hs : 0 < s := by dsimp [s]; positivity
  let f : ℤ × ℤ → ℂ := fun n => referenceDensityTorusImageSign n *
    shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h chirality)
      (-referenceLatticeMatrixApply (t • B) u +
        referenceLatticeMatrixApply (t • B) ((n.1 : ℝ), (n.2 : ℝ)))
  have hb (n : ℤ × ℤ) : ‖f n‖ ≤ C * s * Real.exp
      (-c * Real.sqrt (momentumNorm (((n.1 : ℝ), (n.2 : ℝ)) - u))) := by
    let v : ℝ × ℝ := ((n.1 : ℝ), (n.2 : ℝ)) - u
    have hmat : -referenceLatticeMatrixApply (t • B) u +
        referenceLatticeMatrixApply (t • B) ((n.1 : ℝ), (n.2 : ℝ)) =
        referenceLatticeMatrixApply (t • B) v := by
      dsimp [v]
      ext <;> simp [referenceLatticeMatrixApply] <;> ring
    have hv : momentumNorm v ≤ s * momentumNorm (referenceLatticeMatrixApply (t • B) v) := by
      have hn := momentumNorm_nonneg v
      have hcv := hcoerce B hB t ht v
      have hm : 1 ≤ s * (t * a) := hmesh
      nlinarith [mul_nonneg (sub_nonneg.mpr hm) hn,
        mul_nonneg hs.le (sub_nonneg.mpr hcv)]
    have hexp : Real.exp (-c * Real.sqrt
        (s * momentumNorm (referenceLatticeMatrixApply (t • B) v))) ≤
        Real.exp (-c * Real.sqrt (momentumNorm v)) := by
      apply Real.exp_le_exp.mpr
      have := Real.sqrt_le_sqrt hv
      nlinarith
    have hsign : ‖referenceDensityTorusImageSign n‖ = 1 := by
      by_cases hn : Even (n.1 + n.2) <;> simp [referenceDensityTorusImageSign, hn]
    dsimp [f]
    rw [norm_mul, hsign, one_mul, hmat]
    calc
      _ ≤ C * s * Real.exp (-c * Real.sqrt
          (s * momentumNorm (referenceLatticeMatrixApply (t • B) v))) := by
        simpa [s] using hdec h chirality (referenceLatticeMatrixApply (t • B) v)
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  have hm : Summable (fun n : ℤ × ℤ => C * s * Real.exp
      (-c * Real.sqrt (momentumNorm (((n.1 : ℝ), (n.2 : ℝ)) - u)))) := he.mul_left (C * s)
  have hf : Summable (fun n => ‖f n‖) := hm.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  calc
    ‖referenceLatticeTorusShellImageKernel χ (t • B) h chirality
        (referenceLatticeMatrixApply (t • B) u)‖ = ‖∑' n, f n‖ := rfl
    _ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hf
    _ ≤ ∑' n : ℤ × ℤ, C * s * Real.exp
        (-c * Real.sqrt (momentumNorm (((n.1 : ℝ), (n.2 : ℝ)) - u))) := hf.tsum_le_tsum hb hm
    _ = C * s * (∑' n : ℤ × ℤ, Real.exp
        (-c * Real.sqrt (momentumNorm (((n.1 : ℝ), (n.2 : ℝ)) - u)))) := tsum_mul_left
    _ ≤ C * s * D := mul_le_mul_of_nonneg_left heb (by positivity)
    _ = _ := by dsimp [s]; ring

/-- The large-mesh estimate is uniform at every physical position. -/
theorem referenceLattice_compact_dilated_shell_large_mesh_all_positions_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ h : ℤ,
      1 ≤ (2 : ℝ) ^ h * (t * a) → ∀ (chirality : Bool) (x : ℝ × ℝ),
      ‖referenceLatticeTorusShellImageKernel χ (t • B) h chirality x‖ ≤
        C * (2 : ℝ) ^ h := by
  obtain ⟨a, C, ha, hC, hb⟩ :=
    referenceLattice_compact_dilated_shell_large_mesh_cell_bound χ K hK hdet
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hB t ht h hm chirality x
  let u := t⁻¹ • referenceLatticeMatrixApply B⁻¹ x
  have hx : referenceLatticeMatrixApply (t • B) u = x := by
    dsimp [u]
    rw [referenceLatticeMatrixApply_smul_matrix, referenceLatticeMatrixApply_smul,
      referenceLatticeMatrixApply_mul,
      Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr (hdet B hB)),
      referenceLatticeMatrixApply_one, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  obtain ⟨v, m, huv, hv⟩ := referenceLattice_centered_representative u
  have hmat : referenceLatticeMatrixApply (t • B) u =
      referenceLatticeMatrixApply (t • B) v +
        referenceLatticeMatrixApply (t • B) ((m.1 : ℝ), (m.2 : ℝ)) := by
    rw [huv]
    ext <;> simp [referenceLatticeMatrixApply] <;> ring
  rw [← hx, hmat, referenceLatticeTorusShellImageKernel_add_period, norm_mul,
    referenceLattice_imageSign_norm, one_mul]
  exact hb B hB t ht h hm chirality v hv

/-- The small-mesh image estimate also bounds the normalized finite shell sum. -/
theorem referenceLattice_compact_dilated_finite_shell_small_mesh_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, ∀ ht : 0 < t, ∀ hB : (t • B).det ≠ 0,
      ∀ (N : ℕ) (h : ℤ), h ≤ N →
      (2 : ℝ) ^ h * (t * a) ≤ 1 → ∀ (chirality : Bool) (x : ℝ × ℝ),
      ‖(∑ k ∈ (referenceLatticeRetainedModeSet_finite χ (t • B) hB N).toFinset,
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum (t • B)) h chirality k *
          Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum (t • B) k) x : ℝ))) /
          (referenceLatticeVolume (t • B) : ℂ)‖ ≤
        C * (2 : ℝ) ^ h / ((2 : ℝ) ^ h * (t * a)) ^ 2 := by
  obtain ⟨a, C, ha, hC, hb⟩ :=
    referenceLattice_compact_dilated_shell_all_positions_bound χ K hK hdet
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hBK t ht hB N h hh hm chirality x
  rw [referenceLattice_shell_finite_poisson_normalized χ (t • B) hB N h hh chirality x]
  exact hb B hBK t ht h hm chirality x

/-- The large-mesh image estimate also bounds the normalized finite shell sum. -/
theorem referenceLattice_compact_dilated_finite_shell_large_mesh_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, ∀ ht : 0 < t, ∀ hB : (t • B).det ≠ 0,
      ∀ (N : ℕ) (h : ℤ), h ≤ N →
      1 ≤ (2 : ℝ) ^ h * (t * a) → ∀ (chirality : Bool) (x : ℝ × ℝ),
      ‖(∑ k ∈ (referenceLatticeRetainedModeSet_finite χ (t • B) hB N).toFinset,
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum (t • B)) h chirality k *
          Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum (t • B) k) x : ℝ))) /
          (referenceLatticeVolume (t • B) : ℂ)‖ ≤ C * (2 : ℝ) ^ h := by
  obtain ⟨a, C, ha, hC, hb⟩ :=
    referenceLattice_compact_dilated_shell_large_mesh_all_positions_bound χ K hK hdet
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hBK t ht hB N h hh hm chirality x
  rw [referenceLattice_shell_finite_poisson_normalized χ (t • B) hB N h hh chirality x]
  exact hb B hBK t ht h hm chirality x

end TiltedIsing.Impl.RG
