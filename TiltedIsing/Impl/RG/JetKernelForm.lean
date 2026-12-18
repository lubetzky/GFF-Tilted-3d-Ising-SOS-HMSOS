-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSymbol
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-!
# Absolute convergence of the unpinned kernel form

§5.4.1 [`sec:infrared-scales`]. The anchor is a summation
variable of the form, never part of the kernel carrier. This module
justifies the relative-position change of variables before Fourier
pairing. The bounded factor can be a product of any number of low fields.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- All positions are equivalent to one freely summed anchor and a full
relative tuple whose first position is zero. -/
@[expose] def jetPositionAnchorEquiv (n : ℕ) :
    (Fin (n + 1) → ℤ × ℤ) ≃ (ℤ × ℤ) × RGAnchoredPositionTuple n where
  toFun x := (x 0, ⟨fun i => x i - x 0, by ext <;> simp⟩)
  invFun az i := az.2.val i + az.1
  left_inv x := by funext i; simp
  right_inv az := by
    rcases az with ⟨a, z, hz⟩
    have hz' : z 0 = 0 := hz
    simp only [Prod.mk.injEq, Subtype.mk.injEq]
    constructor
    · simpa only [hz', zero_add]
    · funext i
      simp only [hz', zero_add, add_sub_cancel_right]

/-- One ordered sector of the full position-space form. Derivatives of
the fields are included in `φ` and `F`, rather than moved onto the kernel. -/
@[expose] noncomputable def JetKernel.sectorForm {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (n : ℕ) (a : Fin (n + 1) → JetLeg)
    (φ : ℤ × ℤ → ℂ) (F : (Fin (n + 1) → ℤ × ℤ) → ℂ) : ℂ :=
  ∑' x, K.value (n + 1) a x * φ (x 0) * F x

/-- Absolute convergence in anchor/relative coordinates. It uses the
summability of just one field and the pinned kernel mass, with no
summability requirement on any other field. -/
theorem JetKernel.sectorForm_relative_summable {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (n : ℕ) (a : Fin (n + 1) → JetLeg)
    (hK : Summable (fun z : RGAnchoredPositionTuple n => ‖K.value (n + 1) a z.val‖))
    (φ : ℤ × ℤ → ℂ) (hφ : Summable (fun b => ‖φ b‖))
    (F : (Fin (n + 1) → ℤ × ℤ) → ℂ) (B : ℝ)
    (hF : ∀ x, ‖F x‖ ≤ B) :
    Summable (fun az : (ℤ × ℤ) × RGAnchoredPositionTuple n =>
      ‖K.value (n + 1) a (fun i => az.2.val i + az.1) *
        φ az.1 * F (fun i => az.2.val i + az.1)‖) := by
  have hm : Summable (fun az : (ℤ × ℤ) × RGAnchoredPositionTuple n =>
      ‖φ az.1‖ * ‖K.value (n + 1) a az.2.val‖) :=
    hφ.mul_of_nonneg hK (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply (hm.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro az
  rw [norm_mul, norm_mul, K.norm_translate]
  calc
    _ ≤ ‖K.value (n + 1) a az.2.val‖ * ‖φ az.1‖ * B :=
      mul_le_mul_of_nonneg_left (hF _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- The full unpinned position sum is absolutely convergent; thus its
value is not an arbitrary value of `tsum` for a divergent family. -/
theorem JetKernel.sectorForm_summable {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (n : ℕ) (a : Fin (n + 1) → JetLeg)
    (hK : Summable (fun z : RGAnchoredPositionTuple n => ‖K.value (n + 1) a z.val‖))
    (φ : ℤ × ℤ → ℂ) (hφ : Summable (fun b => ‖φ b‖))
    (F : (Fin (n + 1) → ℤ × ℤ) → ℂ) (B : ℝ)
    (hF : ∀ x, ‖F x‖ ≤ B) :
    Summable (fun x => ‖K.value (n + 1) a x * φ (x 0) * F x‖) := by
  have h := (K.sectorForm_relative_summable n a hK φ hφ F B hF).comp_injective
    (jetPositionAnchorEquiv n).injective
  apply h.congr
  intro x
  change ‖K.value (n + 1) a (fun i => x i - x 0 + x 0) * φ (x 0) *
    F (fun i => x i - x 0 + x 0)‖ = _
  simp only [sub_add_cancel]

/-- Covariance and Fubini give the actual freely summed anchor character.
This identity retains the relative-position dependence of every field. -/
theorem JetKernel.sectorForm_eq_relative {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (n : ℕ) (a : Fin (n + 1) → JetLeg)
    (hK : Summable (fun z : RGAnchoredPositionTuple n => ‖K.value (n + 1) a z.val‖))
    (φ : ℤ × ℤ → ℂ) (hφ : Summable (fun b => ‖φ b‖))
    (F : (Fin (n + 1) → ℤ × ℤ) → ℂ) (B : ℝ)
    (hF : ∀ x, ‖F x‖ ≤ B) :
    K.sectorForm n a φ F = ∑' z : RGAnchoredPositionTuple n,
      K.value (n + 1) a z.val * ∑' b : ℤ × ℤ,
        renormalizedLatticeCharacter (jetWordMomentum p a) b * φ b *
          F (fun i => z.val i + b) := by
  let H := fun az : (ℤ × ℤ) × RGAnchoredPositionTuple n =>
    K.value (n + 1) a (fun i => az.2.val i + az.1) *
      φ az.1 * F (fun i => az.2.val i + az.1)
  have hs : Summable H :=
    (K.sectorForm_relative_summable n a hK φ hφ F B hF).of_norm
  have he : K.sectorForm n a φ F = ∑' az, H az := by
    rw [← (jetPositionAnchorEquiv n).tsum_eq H]
    apply tsum_congr
    intro x
    change K.value (n + 1) a x * φ (x 0) * F x =
      K.value (n + 1) a (fun i => x i - x 0 + x 0) * φ (x 0) *
        F (fun i => x i - x 0 + x 0)
    simp only [sub_add_cancel]
  rw [he, hs.tsum_prod, ← hs.tsum_comm]
  congr 1
  funext z
  rw [← tsum_mul_left]
  congr 1
  funext b
  dsimp [H]
  rw [K.translate]
  ring

end TiltedIsing.Impl.RG
