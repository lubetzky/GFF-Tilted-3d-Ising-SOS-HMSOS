-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
import TiltedIsing.Impl.RG.RouteBReferencePinnedUVOrdinaryBudget
import TiltedIsing.Impl.Reference.C3SeedChiralitySupport

/-! # Chirality support of the fixed-price reference table -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter MeasureTheory
open Weak51.FiniteWindow
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped Topology

/-- Each coefficient in a pinned reference table inherits the separate
chirality conservation of the finite UV coefficients. -/
theorem RouteBReferenceOrders.PinnedViaUV.eq_zero_of_chiralityCharge
    {D : AdaptedInfraredCutoffData} {V : RouteBReferenceOrders} (hV : V.PinnedViaUV D)
    (f m : ℕ) (hf : 2 ≤ f) (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (ω : Bool)
    (hα : (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0)
    (r : ℕ) :
    V f m hf χ α r = 0 := by
  by_cases hOcc : 0 < r + m
  · ext E _
    let width := packet7InitialRadius D / 2
    have hw : 0 < width := half_pos (packet7InitialRadius_pos D)
    have hLimit := ((hV f m hf χ α r).2 E).2
    refine tendsto_nhds_unique hLimit ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 / width)] with L hL
    have hL₀ : 0 < L := (one_div_pos.mpr hw).trans_le hL
    have hSize : 1 ≤ width * L := by
      rw [mul_comm]
      exact (div_le_iff₀ hw).mp hL
    simp only [dite_eq_left hL₀, VectorMeasure.zero_apply]
    symm
    apply Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr fun M => ?_
    let hT := mul_pos hw hL₀
    letI : Fact (0 < width * L) := ⟨hT⟩
    rw [packet7C3TopCoefficient_eq_zero_of_retainedChiralityCharge hOcc
      (width * L) width hT hw hSize _ 0 M χ α _ ω hα, VectorMeasure.zero_apply]
  · obtain rfl : r = 0 := by omega
    obtain rfl : m = 0 := by omega
    have hχ : χ = Fin.elim0 := Subsingleton.elim _ _
    subst χ
    exact hV.ordinary_zero f hf α

end TiltedIsing.Impl.RG.Packet3
