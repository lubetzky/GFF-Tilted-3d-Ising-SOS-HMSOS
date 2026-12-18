-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCarry
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceWeightedDifference
import Mathlib.Tactic

/-! # Source-anchored spatial reserve for a single marked endpoint -/

public section

namespace TiltedIsing.Impl.RG

/-- The spatial weight on the field positions together with the fixed source
site controls the displacement of each field leg from the source. The
constant converts the Euclidean Fourier distance to the position norm
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem exp_sourceShellSite_displacement_le_anchoredWeight
    {n : ℕ} (x : Fin n → ℤ × ℤ) (i : Fin n) {c s : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) :
    Real.exp (c * Real.sqrt (s * ‖jetShellSite (x i)‖)) ≤
      jetPositionWeight (c * Real.sqrt (Real.sqrt 2)) s (Fin.cons 0 x) := by
  let y : Fin (n + 1) → ℤ × ℤ := Fin.cons 0 x
  have hrad : ‖rgIntegerDisplacement (x i)‖₊ ≤ jetPositionDiameter y := by
    calc
      _ = ‖rgIntegerDisplacement (y i.succ - y 0)‖₊ := by simp [y]
      _ ≤ _ := Finset.le_sup (s := Finset.univ)
        (f := fun ij : Fin (n + 1) × Fin (n + 1) =>
          ‖rgIntegerDisplacement (y ij.1 - y ij.2)‖₊)
        (b := (i.succ, 0)) (Finset.mem_univ _)
  have hrad' : ‖rgIntegerDisplacement (x i)‖ ≤ (jetPositionDiameter y : ℝ) := by
    exact_mod_cast hrad
  have hnorm : ‖jetShellSite (x i)‖ ≤ Real.sqrt 2 * ‖rgIntegerDisplacement (x i)‖ := by
    rw [← jetKernelOneStep_momentumNorm (jetShellSite (x i))]
    exact momentumNorm_le_sqrt_two_mul_productNorm (rgIntegerDisplacement (x i))
  have hscaled : s * ‖jetShellSite (x i)‖ ≤ Real.sqrt 2 * (s * jetPositionDiameter y) := by
    calc
      _ ≤ s * (Real.sqrt 2 * ‖rgIntegerDisplacement (x i)‖) :=
        mul_le_mul_of_nonneg_left hnorm hs
      _ = Real.sqrt 2 * (s * ‖rgIntegerDisplacement (x i)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad' hs)
        (Real.sqrt_nonneg _)
  unfold jetPositionWeight
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ c * Real.sqrt (Real.sqrt 2 * (s * jetPositionDiameter y)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hscaled) hc
    _ = _ := by rw [Real.sqrt_mul (Real.sqrt_nonneg 2)]; ring

/-- Adding a spatial reserve anchored at the marked source leaves the free
remainder carry factor unchanged. The field positions are relative to the
source edge and the new weight has a separate reserve parameter. -/
@[expose] noncomputable def sourceRGRawAnchoredRemainderWeight
    (κ κa ρ s : ℝ) (i : SourceRGRawSourceIndex) : ℝ :=
  sourceRGRawRemainderWeight κ ρ s i * jetPositionWeight κa s (Fin.cons 0 i.2.2)

/-- The new anchored remainder weight still contracts by (289/512) in
the normalized half-scale carry (Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawAnchoredRemainderWeight_normalized_half_le
    {κ κa ρ s a : ℝ} (hκ : 0 ≤ κ) (hκa : 0 ≤ κa) (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (ha' : a ≤ 17 / 16) (i : SourceRGRawSourceIndex) :
    sourceRGRawAnchoredRemainderWeight κ κa ρ (s / 2) i * a ^ (i.1 + 1) ≤
      (289 / 512) * sourceRGRawAnchoredRemainderWeight κ κa ρ s i := by
  have hg := sourceRGRawRemainderWeight_normalized_half_le hκ hρ hs ha ha' i
  have hw := jetPositionWeight_scale_mono (Fin.cons 0 i.2.2) hκa
    (show s / 2 ≤ s by linarith)
  have hn : 0 ≤ sourceRGRawRemainderWeight κ ρ s i := by
    unfold sourceRGRawRemainderWeight sourceRGRawSourceWeight jetPositionWeight
    apply mul_nonneg (by positivity)
    split <;> positivity
  unfold sourceRGRawAnchoredRemainderWeight
  calc
    _ = (sourceRGRawRemainderWeight κ ρ (s / 2) i * a ^ (i.1 + 1)) *
          jetPositionWeight κa (s / 2) (Fin.cons 0 i.2.2) := by ring
    _ ≤ ((289 / 512) * sourceRGRawRemainderWeight κ ρ s i) *
          jetPositionWeight κa s (Fin.cons 0 i.2.2) :=
      mul_le_mul hg hw (Real.exp_nonneg _) (by positivity)
    _ = _ := by ring

/-! ## Statement

The source site is prepended at zero to the relative field tuple. Its
distance to each field is among the pairs in the augmented diameter.
The displacement factor from the spatial line estimate is absorbed by
this weight after converting norms. The free carry multiplies by the
same field-normalization ratio as before and the anchored weight
decreases with the cutoff. The rooted spatial gluing estimate for this
weight remains a separate part of the contracted step.
-/

end TiltedIsing.Impl.RG
