-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelExteriorForm
import Mathlib.Tactic

/-! # Absolute forms before exterior projection
 The Taylor coefficients are ordered and
covariant before exterior projection. These anchor identities require
covariance and summable relative masses, independently of antisymmetry.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Absolute convergence in anchor/relative coordinates. It uses the
summability of just one field and the pinned kernel mass, with no
summability requirement on any other field. -/
theorem jetCoefficient_sectorForm_relative_summable
    (n : ℕ) (f : (Fin (n + 1) → ℤ × ℤ) → ℂ)
    (htranslate : ∀ x z, ‖f (fun i => x i + z)‖ = ‖f x‖)
    (hK : Summable (fun z : RGAnchoredPositionTuple n => ‖f z.val‖))
    (φ : ℤ × ℤ → ℂ) (hφ : Summable (fun b => ‖φ b‖))
    (F : (Fin (n + 1) → ℤ × ℤ) → ℂ) (B : ℝ)
    (hF : ∀ x, ‖F x‖ ≤ B) :
    Summable (fun az : (ℤ × ℤ) × RGAnchoredPositionTuple n =>
      ‖f (fun i => az.2.val i + az.1) *
        φ az.1 * F (fun i => az.2.val i + az.1)‖) := by
  have hm : Summable (fun az : (ℤ × ℤ) × RGAnchoredPositionTuple n =>
      ‖φ az.1‖ * ‖f az.2.val‖) :=
    hφ.mul_of_nonneg hK (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply (hm.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro az
  rw [norm_mul, norm_mul, htranslate]
  calc
    _ ≤ ‖f az.2.val‖ * ‖φ az.1‖ * B :=
      mul_le_mul_of_nonneg_left (hF _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- The full unpinned position sum is absolutely convergent; thus its
value is not an arbitrary value of `tsum` for a divergent family. -/
theorem jetCoefficient_sectorForm_summable
    (n : ℕ) (f : (Fin (n + 1) → ℤ × ℤ) → ℂ)
    (htranslate : ∀ x z, ‖f (fun i => x i + z)‖ = ‖f x‖)
    (hK : Summable (fun z : RGAnchoredPositionTuple n => ‖f z.val‖))
    (φ : ℤ × ℤ → ℂ) (hφ : Summable (fun b => ‖φ b‖))
    (F : (Fin (n + 1) → ℤ × ℤ) → ℂ) (B : ℝ)
    (hF : ∀ x, ‖F x‖ ≤ B) :
    Summable (fun x => ‖f x * φ (x 0) * F x‖) := by
  have h := (jetCoefficient_sectorForm_relative_summable n f htranslate hK φ hφ F B hF).comp_injective
    (jetPositionAnchorEquiv n).injective
  apply h.congr
  intro x
  change ‖f (fun i => x i - x 0 + x 0) * φ (x 0) *
    F (fun i => x i - x 0 + x 0)‖ = _
  simp only [sub_add_cancel]

/-- Covariance and Fubini give the actual freely summed anchor character.
This identity retains the relative-position dependence of every field. -/
theorem jetCoefficient_sectorForm_eq_relative
    (n : ℕ) (f : (Fin (n + 1) → ℤ × ℤ) → ℂ) (P : ℝ × ℝ)
    (htranslate : ∀ x z, f (fun i => x i + z) = f x * renormalizedLatticeCharacter P z)
    (hK : Summable (fun z : RGAnchoredPositionTuple n => ‖f z.val‖))
    (φ : ℤ × ℤ → ℂ) (hφ : Summable (fun b => ‖φ b‖))
    (F : (Fin (n + 1) → ℤ × ℤ) → ℂ) (B : ℝ)
    (hF : ∀ x, ‖F x‖ ≤ B) :
    (∑' x, f x * φ (x 0) * F x) = ∑' z : RGAnchoredPositionTuple n,
      f z.val * ∑' b : ℤ × ℤ,
        renormalizedLatticeCharacter P b * φ b *
          F (fun i => z.val i + b) := by
  let H := fun az : (ℤ × ℤ) × RGAnchoredPositionTuple n =>
    f (fun i => az.2.val i + az.1) *
      φ az.1 * F (fun i => az.2.val i + az.1)
  have hnorm (x : Fin (n + 1) → ℤ × ℤ) (z : ℤ × ℤ) :
      ‖f (fun i => x i + z)‖ = ‖f x‖ := by
    rw [htranslate, norm_mul, renormalizedLatticeCharacter_norm, mul_one]
  have hs : Summable H :=
    (jetCoefficient_sectorForm_relative_summable n f hnorm hK φ hφ F B hF).of_norm
  have he : (∑' x, f x * φ (x 0) * F x) = ∑' az, H az := by
    rw [← (jetPositionAnchorEquiv n).tsum_eq H]
    apply tsum_congr
    intro x
    change f x * φ (x 0) * F x =
      f (fun i => x i - x 0 + x 0) * φ (x 0) *
        F (fun i => x i - x 0 + x 0)
    simp only [sub_add_cancel]
  rw [he, hs.tsum_prod, ← hs.tsum_comm]
  congr 1
  funext z
  rw [← tsum_mul_left]
  congr 1
  funext b
  dsimp [H]
  rw [htranslate]
  ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetCoefficient_sectorForm_relative_summable`

```lean
theorem jetCoefficient_sectorForm_relative_summable
 (n: ℕ) (f: (Fin (n + 1) → ℤ × ℤ) → ℂ)
 (htranslate: ∀ x z, ‖f (fun i => x i + z)‖ = ‖f x‖)
 (hK: Summable (fun z: RGAnchoredPositionTuple n => ‖f z.val‖))
 (φ : ℤ × ℤ → ℂ) (hφ : Summable (fun b => ‖φ b‖))
 (F: (Fin (n + 1) → ℤ × ℤ) → ℂ) (B: ℝ)
 (hF: ∀ x, ‖F x‖ ≤ B):
 Summable (fun az: (ℤ × ℤ) × RGAnchoredPositionTuple n =>
 ‖f (fun i => az.2.val i + az.1) *
 φ az.1 * F (fun i => az.2.val i + az.1)‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetCoefficient_sectorForm_summable`

```lean
theorem jetCoefficient_sectorForm_summable
 (n: ℕ) (f: (Fin (n + 1) → ℤ × ℤ) → ℂ)
 (htranslate: ∀ x z, ‖f (fun i => x i + z)‖ = ‖f x‖)
 (hK: Summable (fun z: RGAnchoredPositionTuple n => ‖f z.val‖))
 (φ : ℤ × ℤ → ℂ) (hφ : Summable (fun b => ‖φ b‖))
 (F: (Fin (n + 1) → ℤ × ℤ) → ℂ) (B: ℝ)
 (hF: ∀ x, ‖F x‖ ≤ B):
 Summable (fun x => ‖f x * φ (x 0) * F x‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetCoefficient_sectorForm_eq_relative`

```lean
theorem jetCoefficient_sectorForm_eq_relative
 (n: ℕ) (f: (Fin (n + 1) → ℤ × ℤ) → ℂ) (P: ℝ × ℝ)
 (htranslate: ∀ x z, f (fun i => x i + z) = f x * renormalizedLatticeCharacter P z)
 (hK: Summable (fun z: RGAnchoredPositionTuple n => ‖f z.val‖))
 (φ : ℤ × ℤ → ℂ) (hφ : Summable (fun b => ‖φ b‖))
 (F: (Fin (n + 1) → ℤ × ℤ) → ℂ) (B: ℝ)
 (hF: ∀ x, ‖F x‖ ≤ B):
 (∑' x, f x * φ (x 0) * F x) = ∑' z: RGAnchoredPositionTuple n,
 f z.val * ∑' b: ℤ × ℤ,
 renormalizedLatticeCharacter P b * φ b *
 F (fun i => z.val i + b)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
