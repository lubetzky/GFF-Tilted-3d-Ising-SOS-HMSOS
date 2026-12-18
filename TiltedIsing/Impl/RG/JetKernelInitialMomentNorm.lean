-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelInitialEmbedding
public import TiltedIsing.Impl.RG.JetKernelRelativeMass
public import TiltedIsing.Impl.RG.JetKernelSectorPartition
import Mathlib.Tactic

/-!
# Initial moment masses with the source nonroot factorial

 This intermediate norm
uses the diameter spatial weight of jet kernels. Its comparison with
the source minimum-tree weight is a separate geometric statement.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- The input weight retains exactly two initial localization moments. -/
@[expose] noncomputable def jetInitialMomentWeight {n : ℕ} (κ s : ℝ)
    (x : Fin n → ℤ × ℤ) : ℝ :=
  (1 + s * jetPositionDiameter x) ^ 2 * jetPositionWeight κ s x

/-- Raw initial moment mass, before any factorial is divided out. -/
@[expose] noncomputable def JetKernel.initialMomentMass {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (n : ℕ) : ENNReal :=
  ∑' a : Fin (n + 2) → JetLeg, ∑' z : RGAnchoredPositionTuple (n + 1),
    ‖K.value (n + 2) a z.val‖ₑ *
      ENNReal.ofReal (s ^ jetWordOrder a * jetInitialMomentWeight κ s z.val)

/-- The nonroot factorial of the source endpoint, with the jet
spatial weight. This is an intermediate norm, not a redefinition of E. -/
@[expose] noncomputable def JetKernel.initialMomentNorm {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ ρ s : ℝ) : ENNReal :=
  ∑' n : ℕ, ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
    ((Nat.factorial (n + 1) : ENNReal)⁻¹ * K.initialMomentMass κ s n)

/-- Initial masses partition exactly into retained and Taylor inputs. -/
theorem JetKernel.initialMomentMass_partition {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (n : ℕ) :
    K.retainIrrelevant.initialMomentMass κ s n + K.nonIrrelevant.initialMomentMass κ s n =
      K.initialMomentMass κ s n := by
  unfold initialMomentMass
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro a
  by_cases ha : jetIrrelevantWord a
  · simp [retainIrrelevant, nonIrrelevant, ha]
  · simp [retainIrrelevant, nonIrrelevant, ha]

/-- The two initial diameter moments dominate the ordinary spatial
weight with constant one. -/
theorem jetPositionWeight_le_initialMomentWeight {n : ℕ} (κ s : ℝ) (hs : 0 ≤ s)
    (x : Fin n → ℤ × ℤ) : jetPositionWeight κ s x ≤ jetInitialMomentWeight κ s x := by
  have hz : 0 ≤ s * (jetPositionDiameter x : ℝ) := mul_nonneg hs (NNReal.coe_nonneg _)
  have hm : 1 ≤ (1 + s * (jetPositionDiameter x : ℝ)) ^ 2 := by
    generalize s * (jetPositionDiameter x : ℝ) = t at *
    nlinarith [sq_nonneg t]
  exact le_mul_of_one_le_left (Real.exp_pos _).le hm

/-- The ordinary raw degree mass is bounded by the input moment mass. -/
theorem JetKernel.degreeNorm_le_initialMomentMass {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    K.degreeNorm κ s n ≤ (Nat.factorial (n + 2) : ENNReal)⁻¹ *
      K.initialMomentMass κ s n := by
  unfold degreeNorm initialMomentMass
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro a
  rw [K.sectorNorm_eq_at κ s (n + 1) a 0]
  apply ENNReal.tsum_le_tsum
  intro z
  simp only [add_zero, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (jetPositionWeight_le_initialMomentWeight κ s hs z.val)
      (pow_nonneg hs _))) _

/-- The source's nonroot factorial supplies the factor two needed
for the literal constant three in the initial bound. -/
theorem jetInitial_factorial_reserve (n : ℕ) :
    (Nat.factorial (n + 2) : ENNReal)⁻¹ * 6 ≤
      3 * (Nat.factorial (n + 1) : ENNReal)⁻¹ := by
  have hfac : (Nat.factorial (n + 2) : ENNReal) =
      (n + 2 : ENNReal) * (Nat.factorial (n + 1) : ENNReal) := by
    rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  rw [hfac, ENNReal.mul_inv (by simp) (by simp)]
  have hh : (n + 2 : ENNReal)⁻¹ * 6 ≤ 3 := by
    apply (ENNReal.inv_mul_le_iff (by norm_num : (n + 2 : ENNReal) ≠ 0)
      (by simp : (n + 2 : ENNReal) ≠ ⊤)).mpr
    have hn : (2 : ENNReal) ≤ n + 2 := by simp
    have h := mul_le_mul_left hn 3
    norm_num at h ⊢
    exact h
  calc
    _ = ((n + 2 : ENNReal)⁻¹ * 6) * (Nat.factorial (n + 1) : ENNReal)⁻¹ := by ac_rfl
    _ ≤ _ := mul_le_mul_left hh _

end TiltedIsing.Impl.RG
