-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePlaneSeed
public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVOrdinaryBudget
import all TiltedIsing.Impl.RG.ReferenceUVCoefficientLimit
import Mathlib.Algebra.BigOperators.Fin

/-! # Setwise sum of the bare ordinary rows of the derivative-labelled seed -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The positive cutoff orders sum setwise to the bare word of the
prepared seed. The order-zero coefficient vanishes in every
positive ordinary field degree. -/
theorem packet9RouteB_derivativeOrdinaryBareSeed_hasSum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (hV : V.PinnedViaUV D)
    {f : ℕ} (hf : 2 ≤ f) (he : Even f) (β : Fin f → Bool × Bool) (E : Set (Pos f 0)) :
    let γ := (g : ℂ) / (packet7C3Parameters D).discriminant
    let ζ := (1 + nativeStepRatio D g 0)⁻¹ ^ (f / 2)
    HasSum (fun r : ℕ => ((ζ * γ^(r+1)) • V f 0 hf Fin.elim0 β (r+1)) E)
      (prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin) f 0
        (fun l => (β l, JetMultiIndex.zero)) Fin.elim0 E) := by
  classical
  intro γ ζ
  let a := fun l : Fin f => (β l, JetMultiIndex.zero)
  let S := packet9RouteBReferencePlaneSeed D g c V hfin
  let U := routeBReferenceUVMeasure D g V f 0 hf Fin.elim0 β (hfin f 0 hf Fin.elim0 β)
  have hS : S f 0 a Fin.elim0 = U := by
    change packet9RouteBReferencePlaneSeed D g c V hfin f 0 a Fin.elim0 = U
    rw [packet9RouteBReferencePlaneSeed_apply D g c V hfin hf he]
    simp [a, U, Finset.univ_unique]
    congr 1
  have hPrepared : prepared D g 0 S f 0 a Fin.elim0 = ζ • S f 0 a Fin.elim0 := by
    obtain _ | _ | _ | f := f
    · omega
    · omega
    · simp [prepared, ζ, a, selectedPlaneDirections, JetMultiIndex.zero]
    · simp [prepared, ζ]
  rw [hPrepared, hS, _root_.smul_apply, smul_eq_mul]
  let F (r : ℕ) := γ^r • V f 0 hf Fin.elim0 β r
  have hF : HasSum (fun r => F r E) (U E) :=
    (referenceUV_measureSeries_summable F (hfin f 0 hf Fin.elim0 β) E).of_norm.hasSum
  have hzero : F 0 E = 0 := by
    simp [F, hV.ordinary_zero f hf β]
  have hTail : HasSum (fun r : ℕ => F (r+1) E) (U E) := by
    simpa [Finset.sum_range_one, hzero] using (hasSum_nat_add_iff' 1).mpr hF
  apply (hTail.mul_left ζ).congr_fun
  intro r
  simp only [F, mul_smul, _root_.smul_apply, smul_eq_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
