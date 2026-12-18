-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTaylorMass
import Mathlib.Tactic

/-!
# Spatial mass of the actual quadratic Taylor coefficients
 The source-position sum is
retained inside the complex coefficient. The factorial of the Taylor
order and the next-scale derivative power are explicit.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The sole free relative coordinate in a quadratic sector. -/
@[expose] def jetQuadraticRelativeEquiv : RGAnchoredPositionTuple 1 ≃ ℤ × ℤ where
  toFun x := x.val 1
  invFun z := ⟨![0, z], rfl⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [x.property] <;> rfl
  right_inv z := rfl

/-- A quadratic sampled output has the original anchor and the sample. -/
theorem jetTaylorOutput_quadratic (z y : ℤ × ℤ) :
    jetTaylorOutput (jetQuadraticRelativeEquiv.symm z) 1 y = ![0, y] := by
  funext i
  fin_cases i <;> simp [jetTaylorOutput, jetQuadraticRelativeEquiv]

/-- A single actual quadratic Taylor branch, before the finite sum
over input derivative labels and remainder multi-indices. -/
@[expose] noncomputable def jetQuadraticTaylorTerm
    (A : ℤ × ℤ → ℂ) (D : InfraredShellData) (k : ℕ) (m : JetMultiIndex)
    (y : ℤ × ℤ) : ℂ :=
  ∑' z : ℤ × ℤ, A z * jetTaylorMonomial z m *
    (Nat.factorial m.order : ℂ) * jetTaylorSampling D k m.order z y

/-- Full spatial mass estimate, prior to summing
the finite derivative-label choices. The row bound is instantiated
with the actual input coefficients and their actual position sum. -/
theorem jetQuadraticTaylorTerm_mass_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ M : ℝ, 0 < M ∧ ∀ (D : InfraredShellData) (h : ℕ),
        JetSamplingKernel.Valid D (h + 1) → ∀ (A : ℤ × ℤ → ℂ) (m : JetMultiIndex),
        (∑' y : ℤ × ℤ,
          ENNReal.ofReal ((infraredScale D (h + 1)) ^ m.order *
            jetPositionWeight κ (infraredScale D (h + 1)) ![0, y]) *
            ‖jetQuadraticTaylorTerm A D (h + 1) m y‖ₑ) ≤
          ENNReal.ofReal (C * M * (Nat.factorial m.order : ℝ)) *
            ∑' z : ℤ × ℤ,
              ENNReal.ofReal (jetPositionWeight κ (infraredScale D h) ![0, z]) *
                ‖A z‖ₑ := by
  obtain ⟨C, c, hC, hc, hb⟩ := jetTaylorSampling_moment_mass_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro κ hκ hκc
  obtain ⟨M, hM, hm⟩ := hb κ hκ hκc
  refine ⟨M, hM, ?_⟩
  intro D h hd A m
  let t := infraredScale D (h + 1)
  have ht : 0 ≤ t :=
    (div_pos D.dStar.property (by positivity : (0 : ℝ) < 2 ^ (h + 1))).le
  let B := fun z y : ℤ × ℤ => jetTaylorMonomial z m *
    (Nat.factorial m.order : ℂ) * jetTaylorSampling D (h + 1) m.order z y
  have hrow (z : ℤ × ℤ) :
      (∑' y : ℤ × ℤ,
        ENNReal.ofReal (t ^ m.order * jetPositionWeight κ t ![0, y]) * ‖B z y‖ₑ) ≤
        ENNReal.ofReal (C * M * (Nat.factorial m.order : ℝ)) *
          ENNReal.ofReal (jetPositionWeight κ (infraredScale D h) ![0, z]) := by
    have hh := hm D h hd 1 (jetQuadraticRelativeEquiv.symm z) 1 m
    simp only [jetTaylorOutput_quadratic] at hh
    have hf : ‖(Nat.factorial m.order : ℂ)‖ₑ = (Nat.factorial m.order : ENNReal) := by
      simp [enorm]
    calc
      _ = (Nat.factorial m.order : ENNReal) *
          (ENNReal.ofReal (t ^ m.order * ‖jetTaylorMonomial z m‖) *
            ∑' y : ℤ × ℤ, ENNReal.ofReal (jetPositionWeight κ t ![0, y]) *
              ‖jetTaylorSampling D (h + 1) m.order z y‖ₑ) := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro y
        simp only [B, enorm_mul, hf, ENNReal.ofReal_mul (pow_nonneg ht _), ofReal_norm]
        ac_rfl
      _ ≤ (Nat.factorial m.order : ENNReal) *
          ENNReal.ofReal (C * M * jetPositionWeight κ (infraredScale D h) ![0, z]) :=
        mul_le_mul_right hh _
      _ = _ := by
        rw [ENNReal.ofReal_mul (mul_pos hC hM).le,
          ENNReal.ofReal_mul (mul_pos hC hM).le]
        simp only [ENNReal.ofReal_natCast]
        ac_rfl
  have hh := jetWeightedSeriesRow_bound A B
    (fun z => ENNReal.ofReal (jetPositionWeight κ (infraredScale D h) ![0, z]))
    (fun y => ENNReal.ofReal (t ^ m.order * jetPositionWeight κ t ![0, y]))
    (ENNReal.ofReal (C * M * (Nat.factorial m.order : ℝ))) hrow
  convert hh using 1
  congr 1
  funext y
  congr 1
  congr 1
  unfold jetQuadraticTaylorTerm
  apply tsum_congr
  intro z
  dsimp [B]
  ring

end TiltedIsing.Impl.RG
