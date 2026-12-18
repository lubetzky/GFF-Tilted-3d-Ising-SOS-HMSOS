-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceScalar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceVacuumOrders
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceVacuumOrders
import Mathlib.Tactic

/-! # Signed sourced scalar increments on the actual native prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

/-- At every regular shell the based scalar increment of the actual
native integration is the signed difference of the connected order
sums at the two source values. The same prescribed bulk history is
used in both moments. -/
theorem physicalT3_nativeRegularSourceScalar_eq_orderDifference_of_summable
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (UV : Bool → Algebra G.modes) (j : ℕ)
    (hEven : ∀ b, GrassmannEven (UV b))
    (hUV : ∀ b, grassmannScalarPart G.modes (UV b) ≠ 0)
    (hSum : ∀ b k, k ≤ j → Summable (fun r =>
      ‖physicalT3NativeRegularVacuumOrder G A u (UV b) k r‖)) :
    let a b k := grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV b) k)
    let ord b r := physicalT3NativeRegularVacuumOrder G A u (UV b) j r
    let Δ := ∑' r, (ord true r - ord false r)
    ‖Δ‖ < Real.pi →
    physicalT3NativeSourceScalarIncrement (a false j) (a true j)
      (a false (j+1)) (a true (j+1)) = Δ := by
  intro a ord Δ hΔ
  have hPrefix b := physicalT3_nativeRegularVacuum_of_summableOrders G A u (UV b)
    (hEven b) (j+1) (Complex.log (grassmannScalarPart G.modes (UV b)))
    (Complex.exp_log (hUV b)).symm (fun k hk => hSum b k (Nat.lt_succ_iff.mp hk))
  have hStep (b : Bool) : a b (j+1) / a b j = Complex.exp (∑' r, ord b r) := by
    have h₀ := (hPrefix b j (Nat.le_succ j)).1
    have h₁ := (hPrefix b (j+1) le_rfl).1
    rw [Finset.sum_range_succ, ← add_assoc, Complex.exp_add, ← h₀] at h₁
    rw [show a b (j+1) = a b j * Complex.exp (∑' r, ord b r) from h₁,
      mul_comm, mul_div_cancel_right₀ _ (hPrefix b j (Nat.le_succ j)).2]
  rw [physicalT3NativeSourceScalarIncrement, hStep true, hStep false, ← Complex.exp_sub,
    ← (hSum true j le_rfl).of_norm.tsum_sub (hSum false j le_rfl).of_norm]
  exact log_exp_of_norm_lt_pi hΔ

end TiltedIsing.Impl.RG.Packet3
