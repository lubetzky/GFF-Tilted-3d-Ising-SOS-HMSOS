-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernel
import Mathlib.Tactic

/-!
# Weighted norms of unpinned jet kernels

Eq. (5.13) [`eq:infrared-endpoint-norm`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Extended nonnegative
sums prevent a divergent series from being assigned norm zero. All
position fixing occurs in the norm, never in the kernel representation.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Diameter of the full tuple in the position norm. The empty diameter is zero. -/
@[expose] noncomputable def jetPositionDiameter {n : ℕ} (x : Fin n → ℤ × ℤ) : NNReal :=
  Finset.univ.sup (fun ij : Fin n × Fin n => ‖rgIntegerDisplacement (x ij.1 - x ij.2)‖₊)

/-- Diameter weights. -/
@[expose] noncomputable def jetPositionWeight {n : ℕ} (κ s : ℝ)
    (x : Fin n → ℤ × ℤ) : ℝ :=
  Real.exp (κ * Real.sqrt (s * jetPositionDiameter x))

/-- Translation leaves every pairwise displacement unchanged. -/
theorem jetPositionDiameter_translate {n : ℕ} (x : Fin n → ℤ × ℤ) (z : ℤ × ℤ) :
    jetPositionDiameter (fun i => x i + z) = jetPositionDiameter x := by
  simp only [jetPositionDiameter, add_sub_add_right_eq_sub]

/-- W1: retaining a subtuple cannot increase its diameter. -/
theorem jetPositionDiameter_comap_le {n m : ℕ} (x : Fin n → ℤ × ℤ)
    (slots : Fin m → Fin n) : jetPositionDiameter (x ∘ slots) ≤ jetPositionDiameter x := by
  unfold jetPositionDiameter
  refine Finset.sup_le (fun ij _ => ?_)
  exact Finset.le_sup (s := Finset.univ) (f := fun ab : Fin n × Fin n =>
    ‖rgIntegerDisplacement (x ab.1 - x ab.2)‖₊)
    (b := (slots ij.1, slots ij.2)) (Finset.mem_univ _)

/-- W1 for the actual exponential weight. -/
theorem jetPositionWeight_comap_le {n m : ℕ} (x : Fin n → ℤ × ℤ)
    (slots : Fin m → Fin n) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    jetPositionWeight κ s (x ∘ slots) ≤ jetPositionWeight κ s x := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hκ
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast jetPositionDiameter_comap_le x slots) hs

/-- W3, constant one: decreasing the scale decreases the weight. -/
theorem jetPositionWeight_scale_mono {n : ℕ} (x : Fin n → ℤ × ℤ)
    {κ s t : ℝ} (hκ : 0 ≤ κ) (hts : t ≤ s) :
    jetPositionWeight κ t x ≤ jetPositionWeight κ s x := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hκ
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hts (NNReal.coe_nonneg _))

/-- The spatial weighted mass of one sector. The supremum is over the anchor
only; derivative labels remain in the kernel and their scale powers are weights. -/
@[expose] noncomputable def JetKernel.sectorNorm {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (κ s : ℝ) (n : ℕ) (a : Fin (n + 1) → JetLeg) : ENNReal :=
  (K.sector (n + 1) a).pinnedNorm
    (fun z => s ^ jetWordOrder a * jetPositionWeight κ s z.val)

/-- The supremum over the anchor is attained at every anchor, with constant one. -/
theorem JetKernel.sectorNorm_eq_at {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (κ s : ℝ) (n : ℕ) (a : Fin (n + 1) → JetLeg) (anchor : ℤ × ℤ) :
    K.sectorNorm κ s n a = ∑' z : RGAnchoredPositionTuple n,
      ENNReal.ofReal (‖K.value (n + 1) a (fun i => z.val i + anchor)‖ *
        (s ^ jetWordOrder a * jetPositionWeight κ s z.val)) :=
  (K.sector (n + 1) a).pinnedNorm_eq_anchorMass _ anchor

/-- The factorial-normalized degree norm, including the finite label sum. -/
@[expose] noncomputable def JetKernel.degreeNorm {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (κ s : ℝ) (n : ℕ) : ENNReal :=
  (Nat.factorial (n + 2) : ENNReal)⁻¹ *
    ∑' a : Fin (n + 2) → JetLeg, K.sectorNorm κ s (n + 1) a

/-- The dimensionless norm `𝓝_h`, with the degree reserve ρ. -/
@[expose] noncomputable def JetKernel.normAt {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (κ ρ s : ℝ) : ENNReal :=
  ∑' n : ℕ, ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
    K.degreeNorm κ s n

/-- Finiteness is an analytic conclusion about a carrier element at a scale. -/
@[expose] def JetKernel.FiniteAt {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (κ ρ s : ℝ) : Prop := K.normAt κ ρ s < ⊤

/-- The zero kernel has norm zero, including all degree and position sums. -/
@[simp] theorem JetKernel.zero_normAt (p : Fin 2 → ℝ × ℝ) (κ ρ s : ℝ) :
    (JetKernel.zero p).normAt κ ρ s = 0 := by
  simp [normAt, degreeNorm, sectorNorm, RenormalizedCovariantKernel.pinnedNorm,
    RenormalizedCovariantKernel.anchorMass, sector, zero]

end TiltedIsing.Impl.RG
