-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ergodic.ProductSineCompleteness
public import TiltedIsing.Frozen.Defs.TestPairing
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Rectangle negative Sobolev fields

Field-valued spectral interface for §6.2 [`sec:transfer-criteria`]; §6.1 [`sec:quantitative-coordinate-change`],
with the Dirichlet convention. The coordinates stored in the
Hilbert space are weighted sine coefficients, not unweighted samples.
The basis is the complete `CorrectionRectangle.sineBasis`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

/-- `H^{-s}(U)` in the complete Dirichlet spectrum. An element stores
`(1 + λ_j)^(-s/2) ⟨g,e_j⟩` in `ℓ²`. This uses a genuine Hilbert space;
divergent coefficient series are excluded by its carrier. -/
abbrev HmsosRectangleSobolevField (_U : CorrectionRectangle) (_s : ℝ) : Type :=
  lp (fun _ : ℕ × ℕ => ℝ) 2

instance (U : CorrectionRectangle) (s : ℝ) :
    NormedAddCommGroup (HmsosRectangleSobolevField U s) :=
  inferInstanceAs (NormedAddCommGroup (lp (fun _ : ℕ × ℕ => ℝ) 2))

instance (U : CorrectionRectangle) (s : ℝ) :
    NormedSpace ℝ (HmsosRectangleSobolevField U s) :=
  inferInstanceAs (NormedSpace ℝ (lp (fun _ : ℕ × ℕ => ℝ) 2))

instance (U : CorrectionRectangle) (s : ℝ) :
    CompleteSpace (HmsosRectangleSobolevField U s) :=
  inferInstanceAs (CompleteSpace (lp (fun _ : ℕ × ℕ => ℝ) 2))

instance (U : CorrectionRectangle) (s : ℝ) :
    MeasurableSpace (HmsosRectangleSobolevField U s) := borel _

instance (U : CorrectionRectangle) (s : ℝ) :
    BorelSpace (HmsosRectangleSobolevField U s) := ⟨rfl⟩

/-- The positive square-root spectral weight. -/
def hmsosSobolevWeight (U : CorrectionRectangle) (s : ℝ) (j : ℕ × ℕ) : ℝ :=
  (1 + U.eigenvalue j) ^ (-s / 2)

theorem hmsosSobolevWeight_pos (U : CorrectionRectangle) (s : ℝ) (j : ℕ × ℕ) :
    0 < hmsosSobolevWeight U s j :=
  Real.rpow_pos_of_pos (by linarith [U.eigenvalue_pos j]) _

/-- Recover the unweighted distribution coefficient `⟨g,e_j⟩`. -/
abbrev HmsosRectangleSobolevField.coefficient {U : CorrectionRectangle} {s : ℝ}
    (g : HmsosRectangleSobolevField U s) (j : ℕ × ℕ) : ℝ :=
  (g : lp (fun _ : ℕ × ℕ => ℝ) 2) j / hmsosSobolevWeight U s j

/-- The norm is exactly the spectral norm, on the entire carrier. -/
theorem hmsosRectangleSobolevField_norm_sq (U : CorrectionRectangle) (s : ℝ)
    (g : HmsosRectangleSobolevField U s) :
    ‖g‖ ^ 2 = ∑' j : ℕ × ℕ,
      (1 + U.eigenvalue j) ^ (-s) * HmsosRectangleSobolevField.coefficient g j ^ 2 := by
  have hw (j : ℕ × ℕ) : hmsosSobolevWeight U s j ^ 2 =
      (1 + U.eigenvalue j) ^ (-s) := by
    rw [hmsosSobolevWeight, ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith [U.eigenvalue_pos j])]
    congr 1
    ring
  have ht : ∀ j : ℕ × ℕ,
      (1 + U.eigenvalue j) ^ (-s) * HmsosRectangleSobolevField.coefficient g j ^ 2 =
        ‖(g : lp (fun _ : ℕ × ℕ => ℝ) 2) j‖ ^ (2 : ℝ) := by
    intro j
    rw [← hw, HmsosRectangleSobolevField.coefficient]
    have hn := (hmsosSobolevWeight_pos U s j).ne'
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    field_simp
  simp_rw [ht]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      (g : lp (fun _ : ℕ × ℕ => ℝ) 2))

/-- The norm's source series is summable for every element. -/
theorem hmsosRectangleSobolevField_summable (U : CorrectionRectangle) (s : ℝ)
    (g : HmsosRectangleSobolevField U s) :
    Summable (fun j : ℕ × ℕ =>
      (1 + U.eigenvalue j) ^ (-s) * HmsosRectangleSobolevField.coefficient g j ^ 2) := by
  have hw (j : ℕ × ℕ) :
      (1 + U.eigenvalue j) ^ (-s) * HmsosRectangleSobolevField.coefficient g j ^ 2 =
        ‖(g : lp (fun _ : ℕ × ℕ => ℝ) 2) j‖ ^ (2 : ℝ) := by
    have he : hmsosSobolevWeight U s j ^ 2 =
        (1 + U.eigenvalue j) ^ (-s) := by
      rw [hmsosSobolevWeight, ← Real.rpow_natCast,
        ← Real.rpow_mul (by linarith [U.eigenvalue_pos j])]
      congr 1
      ring
    rw [← he, HmsosRectangleSobolevField.coefficient,
      Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have hn := (hmsosSobolevWeight_pos U s j).ne'
    field_simp
  simp_rw [hw]
  exact (lp.memℓp (g : lp (fun _ : ℕ × ℕ => ℝ) 2)).summable (by norm_num)

/-- Embed an actual rectangle `L²` field into `H^{-s}` for nonnegative s.
Its coordinates use the complete sine transform, rather than a family of
possibly incomplete observations. -/
def hmsosRectangleSobolevOfL2 (U : CorrectionRectangle) (s : ℝ) (hs : 0 ≤ s)
    (f : Lp ℝ 2 U.measure) : HmsosRectangleSobolevField U s := by
  refine ⟨fun j => hmsosSobolevWeight U s j * U.sineBasis.repr f j, ?_⟩
  apply (lp.memℓp (U.sineBasis.repr f)).mono'
  intro j
  rw [norm_mul]
  have hw : ‖hmsosSobolevWeight U s j‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (hmsosSobolevWeight_pos U s j)]
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [U.eigenvalue_pos j]) (by linarith)
  simpa using mul_le_mul_of_nonneg_right hw (norm_nonneg (U.sineBasis.repr f j))

/-- The embedded coefficient is the actual spatial sine integral. -/
theorem hmsosRectangleSobolevOfL2_coefficient (U : CorrectionRectangle)
    (s : ℝ) (hs : 0 ≤ s) (f : Lp ℝ 2 U.measure) (j : ℕ × ℕ) :
    HmsosRectangleSobolevField.coefficient (hmsosRectangleSobolevOfL2 U s hs f) j =
      ∫ z, U.sineMode j z * f z ∂U.measure := by
  change (hmsosSobolevWeight U s j * U.sineBasis.repr f j) /
    hmsosSobolevWeight U s j = _
  rw [mul_div_cancel_left₀ _ (hmsosSobolevWeight_pos U s j).ne']
  exact U.sineBasis_repr f j

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction helpers

The source norm is that of §6.2 [`sec:transfer-criteria`]. `U` is an arbitrary nondegenerate rectangle and `s` is an arbitrary real order. The norm and summability statements hold on the entire Hilbert carrier. The L² embedding requires exactly s≥0; its coefficient conclusion is the ordinary complete-basis sine integral.

Lean statements, verbatim:

```lean
theorem hmsosSobolevWeight_pos (U: CorrectionRectangle) (s: ℝ) (j: ℕ × ℕ):
 0 < hmsosSobolevWeight U s j
```

```lean
theorem hmsosRectangleSobolevField_norm_sq (U: CorrectionRectangle) (s: ℝ)
 (g: HmsosRectangleSobolevField U s):
 ‖g‖ ^ 2 = ∑' j: ℕ × ℕ,
 (1 + U.eigenvalue j) ^ (-s) * HmsosRectangleSobolevField.coefficient g j ^ 2
```

```lean
theorem hmsosRectangleSobolevField_summable (U: CorrectionRectangle) (s: ℝ)
 (g: HmsosRectangleSobolevField U s):
 Summable (fun j: ℕ × ℕ =>
 (1 + U.eigenvalue j) ^ (-s) * HmsosRectangleSobolevField.coefficient g j ^ 2)
```

```lean
theorem hmsosRectangleSobolevOfL2_coefficient (U: CorrectionRectangle)
 (s: ℝ) (hs: 0 ≤ s) (f: Lp ℝ 2 U.measure) (j: ℕ × ℕ):
 HmsosRectangleSobolevField.coefficient (hmsosRectangleSobolevOfL2 U s hs f) j =
 ∫ z, U.sineMode j z * f z ∂U.measure
```
-/
