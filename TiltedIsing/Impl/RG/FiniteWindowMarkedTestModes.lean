-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceRows
import all TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open MeasureTheory
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private theorem markedDensityPhase_prod {m : ℕ} (T : ℝ) (q : Fin m → ℤ × ℤ)
    (z : ReferenceUVSquareTorus T) :
    (∏ i, referenceUV_densityPhase T (q i) z) =
      referenceUV_densityPhase T (∑ i, q i) z := by
  classical
  suffices ∀ S : Finset (Fin m), (∏ i ∈ S, referenceUV_densityPhase T (q i) z) =
      referenceUV_densityPhase T (∑ i ∈ S, q i) z from this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [referenceUV_densityPhase]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, densityPhase_indexAdd]

/-- Restoring the single common translation keeps precisely the ordered
tuples of transfers whose sum is zero, with one Haar area. -/
theorem packet9MarkedPeriodTest_eq_zeroTransfer_sum
    (D : AdaptedInfraredCutoffData) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (χ : Fin m → Bool)
    (L : ℝ) (hL : 0 < L) (S : Fin m → Finset (ℤ × ℤ))
    (hS : ∀ i q, q ∉ S i →
      packet7C3WardPeriodizedFourier D L (packet8ProfileFourier (J i (χ i))) q = 0)
    (x : Pos 0 m) :
    let T := packet7InitialRadius D / 2 * L
    let A (i : Fin m) := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier (J i (χ i)))
    let y (i : Fin m) := referenceUV_toSquareTorus T (x (.inr i) - x (.inr anchor))
    packet9MarkedPeriodTest D anchor J χ L x =
      (T : ℂ)^2 * ∑ q ∈ (Fintype.piFinset S).filter (fun q => ∑ i, q i = 0),
        ∏ i, A i (q i) * referenceUV_densityPhase T (-q i) (y i) := by
  classical
  intro T A y
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let f (q : Fin m → ℤ × ℤ) (z : ReferenceUVSquareTorus T) :=
    ∏ i, A i (q i) * referenceUV_densityPhase T (-q i) (z + y i)
  have hf (q : Fin m → ℤ × ℤ) : Continuous (f q) :=
    continuous_finsetProd _ fun i _ => continuous_const.mul
      ((continuous_densityPhase T (-q i)).comp (continuous_id.add continuous_const))
  have hExp : packet9MarkedPeriodTest D anchor J χ L x =
      ∫ z, ∑ q ∈ Fintype.piFinset S, f q z := by
    rw [packet9MarkedPeriodTest, dif_pos hL]
    apply integral_congr_ae
    filter_upwards with z
    have hF (i : Fin m) :
        (∑' q, A i q * referenceUV_densityPhase T (-q) (z + y i)) =
          ∑ q ∈ S i, A i q * referenceUV_densityPhase T (-q) (z + y i) :=
      tsum_eq_sum fun q hq => by rw [show A i q = 0 from hS i q hq, zero_mul]
    change (∏ i, ∑' q, A i q * referenceUV_densityPhase T (-q) (z + y i)) = _
    simp_rw [hF]
    rw [Finset.prod_univ_sum]
  rw [hExp, integral_finset_sum _ (fun q _ => (hf q).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)), Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  let b := ∏ i, A i (q i) * referenceUV_densityPhase T (-q i) (y i)
  have he (z : ReferenceUVSquareTorus T) :
      f q z = b * referenceUV_densityPhase T (-(∑ i, q i)) z := by
    simp only [f, b, densityPhase_add]
    simp_rw [show ∀ i : Fin m, A i (q i) *
      (referenceUV_densityPhase T (-q i) z * referenceUV_densityPhase T (-q i) (y i)) =
      (A i (q i) * referenceUV_densityPhase T (-q i) (y i)) *
        referenceUV_densityPhase T (-q i) z from fun i => by ac_rfl]
    rw [Finset.prod_mul_distrib, markedDensityPhase_prod, Finset.sum_neg_distrib]
  simp_rw [he]
  rw [integral_const_mul, referenceUV_densityPhase_integral]
  by_cases hq : ∑ i, q i = 0 <;> simp [hq, b, mul_comm]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
