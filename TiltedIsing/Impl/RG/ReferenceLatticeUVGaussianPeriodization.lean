-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVDistanceWeight
public import TiltedIsing.Impl.RG.ReferenceUVGaussianPotential
import TiltedIsing.Impl.RG.SharpTwoEdgeWardRiemannSum

/-! # Periodization of the Gaussian on a general period lattice -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The unit-width Gaussian periodized over the physical lattice. -/
@[expose] noncomputable def referenceLatticePeriodizedGaussian
    (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑' n : ℤ × ℤ, Real.pi⁻¹ * Real.exp (-((x + referenceLatticePeriodHom B n).1 ^ 2 +
    (x + referenceLatticePeriodHom B n).2 ^ 2))

/-- The periodized Gaussian is invariant under translations by lattice periods. -/
theorem referenceLatticePeriodizedGaussian_add_period
    (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) (m : ℤ × ℤ) :
    referenceLatticePeriodizedGaussian B (x + referenceLatticePeriodHom B m) =
      referenceLatticePeriodizedGaussian B x := by
  unfold referenceLatticePeriodizedGaussian
  calc
    _ = ∑' n : ℤ × ℤ, Real.pi⁻¹ * Real.exp (-((x + referenceLatticePeriodHom B (n + m)).1 ^ 2 +
        (x + referenceLatticePeriodHom B (n + m)).2 ^ 2)) := by
      apply tsum_congr
      intro n
      have he : (x + referenceLatticePeriodHom B m) + referenceLatticePeriodHom B n =
          x + referenceLatticePeriodHom B (n + m) := by rw [map_add]; abel
      rw [he]
    _ = _ := by
      simpa only [Equiv.coe_addRight] using (Equiv.addRight m).tsum_eq (fun n : ℤ × ℤ =>
        Real.pi⁻¹ * Real.exp (-((x + referenceLatticePeriodHom B n).1 ^ 2 +
          (x + referenceLatticePeriodHom B n).2 ^ 2)))

/-- Central inversion preserves the periodized Gaussian. -/
theorem referenceLatticePeriodizedGaussian_neg
    (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) :
    referenceLatticePeriodizedGaussian B (-x) = referenceLatticePeriodizedGaussian B x := by
  unfold referenceLatticePeriodizedGaussian
  calc
    _ = ∑' n : ℤ × ℤ, Real.pi⁻¹ * Real.exp (-((x + referenceLatticePeriodHom B (-n)).1 ^ 2 +
        (x + referenceLatticePeriodHom B (-n)).2 ^ 2)) := by
      apply tsum_congr
      intro n
      simp only [map_neg, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
      congr 2 <;> ring
    _ = _ := by
      simpa only [Equiv.neg_apply] using (Equiv.neg (ℤ × ℤ)).tsum_eq (fun n : ℤ × ℤ =>
        Real.pi⁻¹ * Real.exp (-((x + referenceLatticePeriodHom B n).1 ^ 2 +
          (x + referenceLatticePeriodHom B n).2 ^ 2)))

/-- On square lattices the general periodization is the established square
Gaussian potential. -/
theorem referenceLatticePeriodizedGaussian_smul_one_eq
    (L : ℝ) (hL : 1 ≤ L) (x : ℝ × ℝ) :
    (referenceLatticePeriodizedGaussian (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x : ℂ) =
      referenceUV_gaussianTorusPotential L (referenceUV_toSquareTorus L x) := by
  rw [referenceUV_gaussianTorusPotential_eq_tsum hL]
  congr 1
  unfold referenceLatticePeriodizedGaussian
  apply tsum_congr
  intro n
  simp [referenceLatticePeriodHom, referenceLatticeMatrixApply, Matrix.smul_apply,
    Matrix.one_apply, Fin.sum_univ_two]

/-- The absolute centered Gaussian, as a nonnegative integration weight. -/
@[expose] noncomputable def referenceLatticeCenteredGaussianWeight
    (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |referenceLatticePeriodizedGaussian B x - referenceLatticePeriodizedGaussian B 0|

/-- The centered Gaussian weight is even. -/
theorem referenceLatticeCenteredGaussianWeight_neg
    (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) :
    referenceLatticeCenteredGaussianWeight B (-x) = referenceLatticeCenteredGaussianWeight B x := by
  simp [referenceLatticeCenteredGaussianWeight, referenceLatticePeriodizedGaussian_neg]

/-- The centered Gaussian weight is periodic. -/
theorem referenceLatticeCenteredGaussianWeight_add_period
    (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) (n : ℤ × ℤ) :
    referenceLatticeCenteredGaussianWeight B (x + referenceLatticePeriodHom B n) =
      referenceLatticeCenteredGaussianWeight B x := by
  simp [referenceLatticeCenteredGaussianWeight, referenceLatticePeriodizedGaussian_add_period]

@[simp] theorem referenceLatticeCenteredGaussianWeight_zero
    (B : Matrix (Fin 2) (Fin 2) ℝ) : referenceLatticeCenteredGaussianWeight B 0 = 0 := by
  simp [referenceLatticeCenteredGaussianWeight]

/-- A quadratic estimate for the centered Gaussian implies the uniform
shell-pair bound, with the remaining Gaussian estimate stated explicitly. -/
theorem referenceLatticeTorusShellPair_centeredGaussian_bound_of_quadratic
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ hB : (t • B).det ≠ 0, ∀ N : ℕ, ∀ h j : ℤ, j ≤ N → ∀ ω ν : Bool,
      ∀ A : ℝ≥0∞, A ≠ ∞ →
      (∀ x, referenceLatticeCenteredGaussianWeight (t • B) x ≤
        A * ENNReal.ofReal ‖x‖ ^ 2) →
      (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
        referenceLatticeCenteredGaussianWeight (t • B) x *
          ‖referenceLatticeTorusShellPair χ (t • B) h j ω ν
            (QuotientAddGroup.mk x)‖ₑ) ≤
        A * ENNReal.ofReal (C * (2 : ℝ)^j * (2 : ℝ)^(-3*h)) := by
  obtain ⟨C, hC, h⟩ := referenceLatticeTorusShellPair_probe_bound_of_even_periodic χ K hK hdet
  refine ⟨C, hC, ?_⟩
  intro B hBK t ht hB N a j hj ω ν A hA hquad
  exact h B hBK t ht hB N a j hj ω ν _ A hA
    (referenceLatticeCenteredGaussianWeight_neg _)
    (referenceLatticeCenteredGaussianWeight_add_period _) hquad

/-- The Gaussian image sum converges absolutely on every invertible period lattice. -/
theorem referenceLatticePeriodizedGaussian_summable
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (x : ℝ × ℝ) :
    Summable (fun n : ℤ × ℤ => Real.pi⁻¹ * Real.exp (-((x +
      referenceLatticePeriodHom B n).1 ^ 2 + (x + referenceLatticePeriodHom B n).2 ^ 2))) := by
  let E := referenceLatticeEntrySum B⁻¹ + 1
  let C := Real.sqrt 2 * E * Real.sqrt 2
  have hE : 0 < E := by dsimp [E, referenceLatticeEntrySum]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hb (n : ℤ × ℤ) := referenceLatticeMatrixApply_coercive_of_inverse_bound B hB E hE.le
    (by dsimp [E]; linarith) ((n.1 : ℝ), (n.2 : ℝ))
  let a := (2 * C ^ 2)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hs := (summable_lattice_gaussian ha).mul_left
    (Real.pi⁻¹ * Real.exp (2 * (x.1 ^ 2 + x.2 ^ 2)))
  apply Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hs
  have hn := hb n
  have hn0 := momentumNorm_nonneg ((n.1 : ℝ), (n.2 : ℝ))
  have hp0 := momentumNorm_nonneg (referenceLatticePeriodHom B n)
  change momentumNorm ((n.1 : ℝ), (n.2 : ℝ)) ≤ C *
    momentumNorm (referenceLatticePeriodHom B n) at hn
  have hsq : (n.1 : ℝ)^2 + (n.2 : ℝ)^2 ≤ C^2 *
      ((referenceLatticePeriodHom B n).1^2 + (referenceLatticePeriodHom B n).2^2) := by
    have h1 : momentumNorm ((n.1 : ℝ), (n.2 : ℝ))^2 =
        (n.1 : ℝ)^2 + (n.2 : ℝ)^2 := by
      unfold momentumNorm
      exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have h2 : momentumNorm (referenceLatticePeriodHom B n)^2 =
        (referenceLatticePeriodHom B n).1^2 + (referenceLatticePeriodHom B n).2^2 := by
      unfold momentumNorm
      exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    nlinarith [sq_nonneg (C * momentumNorm (referenceLatticePeriodHom B n) -
      momentumNorm ((n.1 : ℝ), (n.2 : ℝ)))]
  have hx : ((referenceLatticePeriodHom B n).1^2 + (referenceLatticePeriodHom B n).2^2) ≤
      2 * ((x + referenceLatticePeriodHom B n).1^2 +
        (x + referenceLatticePeriodHom B n).2^2) + 2 * (x.1^2 + x.2^2) := by
    simp only [Prod.fst_add, Prod.snd_add]
    nlinarith [sq_nonneg (2*x.1 + (referenceLatticePeriodHom B n).1),
      sq_nonneg (2*x.2 + (referenceLatticePeriodHom B n).2)]
  have hd : ((n.1 : ℝ)^2 + (n.2 : ℝ)^2) / (2*C^2) ≤
      ((x + referenceLatticePeriodHom B n).1^2 +
        (x + referenceLatticePeriodHom B n).2^2) + (x.1^2 + x.2^2) := by
    apply (div_le_iff₀ (by positivity : 0 < 2*C^2)).2
    nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg C)]
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr Real.pi_pos.le)
  apply Real.exp_le_exp.mpr
  dsimp [a]
  rw [div_eq_mul_inv] at hd
  simp only [Prod.fst_add, Prod.snd_add] at hd
  nlinarith [sq_nonneg x.1, sq_nonneg x.2]

/-- Every invertible-lattice Gaussian periodization is strictly positive. -/
theorem referenceLatticePeriodizedGaussian_pos
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (x : ℝ × ℝ) :
    0 < referenceLatticePeriodizedGaussian B x := by
  unfold referenceLatticePeriodizedGaussian
  apply (referenceLatticePeriodizedGaussian_summable B hB x).tsum_pos
    (fun _ => by positivity) (0 : ℤ × ℤ)
  positivity

/-- Any one image gives a lower bound for the periodized Gaussian. -/
theorem referenceLatticePeriodizedGaussian_image_le
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (x : ℝ × ℝ) (n : ℤ × ℤ) :
    Real.pi⁻¹ * Real.exp (-((x + referenceLatticePeriodHom B n).1 ^ 2 +
      (x + referenceLatticePeriodHom B n).2 ^ 2)) ≤
      referenceLatticePeriodizedGaussian B x := by
  exact (referenceLatticePeriodizedGaussian_summable B hB x).le_tsum n
    (fun _ _ => by positivity)

/-- The value at the origin has a lattice-independent positive lower bound. -/
theorem referenceLatticePeriodizedGaussian_zero_lower
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    Real.pi⁻¹ ≤ referenceLatticePeriodizedGaussian B 0 := by
  simpa using referenceLatticePeriodizedGaussian_image_le B hB 0 0

end TiltedIsing.Impl.RG
