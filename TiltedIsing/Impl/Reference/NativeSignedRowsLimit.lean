-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeLagRows
import all TiltedIsing.Impl.Reference.NativeColumnProbeLimit

/-! # The signed density recursion from qualitative column limits -/

public section

open Filter Finset
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- Qualitative signed limits of the finite columns give the signed recursion.
The initial column is included at the maximal lag using the calibrated UV
density. The recurrence uses a finite sum at each observation depth. -/
theorem nativeSignedRows_of_column_limits
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {k : ℕ → ℕ → ℂ} {u : ℕ → ℂ}
    (hcal : packet7C3ComplexOutgoingDensity D g 0 w ≠ 0)
    (hdiv : ∀ j, nativeDivisor D g j ≠ 0)
    (hzero : Tendsto (fun L : ℝ => nativeFiniteDensity D g w L 0) atTop
      (𝓝 (packet7C3ComplexDensity D g 0 w)))
    (hk : ∀ j t, t ≤ j → Tendsto (fun L : ℝ => nativeBirthColumn D g w L j t) atTop
      (𝓝 (k j t)))
    (hu : ∀ j, Tendsto (fun L : ℝ => nativeInitialColumn D g w L j) atTop (𝓝 (u j))) :
    let q := fun j => packet7C3ComplexDensity D g j w
    let K := fun j l => k j (j - l) + if l = j then u j else 0
    ∀ j, q (j + 1) = nativeCarry D j g * q j +
      ∑ l ∈ range (j + 1), K j l * q (j - l) := by
  intro q K
  have hfield (j : ℕ) : gmt20NativeField (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g j ≠ 0 := by
    unfold gmt20NativeField
    rw [packet7C3_bareField_eq_one, Complex.ofReal_one, one_mul]
    exact prod_ne_zero_iff.mpr fun j _ => hdiv j
  have hq (j : ℕ) : Tendsto (fun L : ℝ => nativeFiniteDensity D g w L j) atTop (𝓝 (q j)) := by
    induction j using Nat.strong_induction_on with
    | h j prior =>
      cases j with
      | zero => exact hzero
      | succ j =>
        have hPrevious (t : ℕ) (ht : t ≤ j) := prior t (Nat.lt_succ_of_le ht)
        have hSum := tendsto_finsetSum (range (j+1)) (fun t ht =>
          (hk j t (Nat.le_of_lt_succ (mem_range.mp ht))).mul
            (hPrevious t (Nat.le_of_lt_succ (mem_range.mp ht))))
        have h := ((hPrevious j le_rfl).const_mul (nativeCarry D j g)).add hSum |>.add (hu j)
        exact nativeFiniteDensity_tendsto_actual_of_tendsto D g w (j+1)
          hcal (hdiv (j+1)) (hfield (j+1))
          (h.congr fun L => (nativeFiniteDensity_succ_eq_receiving_rows D g w L j).symm)
  exact nativeComplexDensity_succ_of_receiving_limits D g w hcal hq hk hu

end TiltedIsing.Impl.Reference.Packet7R1
