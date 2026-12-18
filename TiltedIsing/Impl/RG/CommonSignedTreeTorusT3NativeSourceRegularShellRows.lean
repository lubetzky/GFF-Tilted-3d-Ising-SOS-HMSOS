-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularWinding
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledScalar
import Mathlib.Tactic

/-! # Regular-shell Taylor rows from earliest-change rows

The regular-prefix consumer `physicalT3_nativeSourceScalarPieces_of_taylorRows`
reads, for every shell `j < J`, scalar Taylor rows with the factor
`dyadicSourceTerm (1/2) c (N · A.shell.dStar) j`. This file turns coefficient
decompositions by the earliest changed shell `l ≤ j`, each row paying
`L^(m+1) 2^(b l) 2^(-(j-l)/2) exp(-c √(N s_(j-l)))`, into those rows, using
`physicalT3_regularSource_winding_le_of_earliestShellRows` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer

/-- Taylor rows persist when the row constant is enlarged. -/
noncomputable def hmsosSampledScalarTaylorRows_mono {E : Finset CoefficientRgEdge}
    {r B B' factor : ℝ} {f : CoefficientRgFiniteSource E → ℂ}
    (h : HmsosSampledScalarTaylorRows E r B factor f) (hB : 0 ≤ B) (hBB : B ≤ B')
    (hfactor : 0 ≤ factor) : HmsosSampledScalarTaylorRows E r B' factor f where
  coefficient := h.coefficient
  bound m e := (h.bound m e).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB hBB _) hfactor)
  expansion := h.expansion

/-- The native shell chart keeps the scale of its input chart. -/
theorem physicalNativeShellChart_infraredScale (A : AdaptedInfraredCutoffData) (j : ℕ) :
    infraredScale (physicalNativeShellChart A).shell j = A.shell.dStar.val / 2 ^ j :=
  rfl

/-- The dyadic source factor at half-power gain, written with the shell scale. -/
theorem dyadicSourceTerm_half_eq_shellScale (c N δ : ℝ) (j : ℕ) :
    dyadicSourceTerm (1 / 2) c (N * δ) j =
      (2 : ℝ) ^ (-(j : ℝ) / 2) * Real.exp (-c * Real.sqrt (N * (δ / 2 ^ j))) := by
  unfold dyadicSourceTerm
  rw [dyadicWeight_eq_rpow, dyadicScale_eq_rpow]
  congr 1
  · congr 1
    ring
  · congr 3
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    field_simp

/-- Earliest-change rows on one regular shell give the shell's scalar Taylor
rows in the form read by `physicalT3_nativeSourceScalarPieces_of_taylorRows`.
For every source order `m` and label tuple `e`, the coefficient is a sum over
the earliest changed shell `l ≤ j` of rows paying the scale cost `2^(b l)`,
the half-power gain `2^(-(j-l)/2)` and the winding factor at shell `j - l`.
The constant `C` precedes the chart, torus, shell, support and rows. -/
theorem physicalT3_regularShellTaylorRows_of_earliestShellRows
    (lo b c c' : ℝ) (hlo : 0 < lo) (hc' : 0 < c') (hcc' : c' < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : AdaptedInfraredCutoffData) (T : RGTorusShape) (j : ℕ)
        {E : Finset CoefficientRgEdge} (r L : ℝ) (_hL : 0 ≤ L)
        (f : CoefficientRgFiniteSource E → ℂ)
        (coef : (m : ℕ) → (Fin (m + 1) → E) → ℂ)
        (row : (m : ℕ) → (Fin (m + 1) → E) → ℕ → ℂ),
        let s := infraredScale (physicalNativeShellChart A).shell
        let N : ℝ := (T.scale : ℕ)
        lo ≤ N * s j →
        (∀ m e, coef m e = ∑ l ∈ Finset.range (j + 1), row m e l) →
        (∀ m e, ∀ l ≤ j, ‖row m e l‖ ≤
          L ^ (m + 1) * (2 : ℝ) ^ (b * (l : ℝ)) * (2 : ℝ) ^ (-((j - l : ℕ) : ℝ) / 2) *
            Real.exp (-c * Real.sqrt (N * s (j - l)))) →
        (∀ X, ‖X‖ ≤ r → f X = ∑' m, hmsosSampledScalarOrder m (coef m) X) →
        Nonempty (HmsosSampledScalarTaylorRows E r (max C 1 * L)
          (dyadicSourceTerm (1 / 2) c' (N * A.shell.dStar.val) j) f) := by
  obtain ⟨C, hC, hWind⟩ := physicalT3_regularSource_winding_le_of_earliestShellRows lo b c c'
    hlo hc' hcc'
  refine ⟨C, hC, ?_⟩
  intro A T j E r L hL f coef row s N hsize hcoef hrow hf
  have hRate : dyadicSourceTerm (1 / 2) c' (N * A.shell.dStar.val) j =
      (2 : ℝ) ^ (-(j : ℝ) / 2) * Real.exp (-c' * Real.sqrt (N * s j)) :=
    dyadicSourceTerm_half_eq_shellScale c' N A.shell.dStar.val j
  refine ⟨⟨coef, fun m e => ?_, hf⟩⟩
  have h := hWind A T j (m + 1) L hL (row m e) hsize (hrow m e)
  rw [← hcoef m e] at h
  have hC1 : C ≤ max C 1 ^ (m + 1) :=
    (le_max_left C 1).trans (le_self_pow₀ (le_max_right C 1) (Nat.succ_ne_zero m))
  have hR : 0 ≤ (2 : ℝ) ^ (-(j : ℝ) / 2) * Real.exp (-c' * Real.sqrt (N * s j)) := by
    positivity
  rw [hRate, mul_pow]
  calc ‖coef m e‖ ≤ C * L ^ (m + 1) * (2 : ℝ) ^ (-(j : ℝ) / 2) *
        Real.exp (-c' * Real.sqrt (N * s j)) := h
    _ = C * L ^ (m + 1) * ((2 : ℝ) ^ (-(j : ℝ) / 2) *
        Real.exp (-c' * Real.sqrt (N * s j))) := by ring
    _ ≤ max C 1 ^ (m + 1) * L ^ (m + 1) * ((2 : ℝ) ^ (-(j : ℝ) / 2) *
        Real.exp (-c' * Real.sqrt (N * s j))) := by
      gcongr

end TiltedIsing.Impl.RG.Packet3
