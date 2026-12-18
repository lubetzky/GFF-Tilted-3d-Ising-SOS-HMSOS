-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
import TiltedIsing.Impl.Reference.C3SeedChiralitySupport
import TiltedIsing.Impl.RG.RouteBReferencePinnedUVOrdinaryBudget

/-! # Separate chirality conservation of the pinned UV family -/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference Weak51.FiniteWindow

/-- The pinned UV-first limits preserve the finite-cutoff chirality
selection rule, including the empty ordinary coefficient at coupling
order zero. This supplies the support of the selected reference seed. -/
theorem RouteBReferenceOrders.neutral_of_pinnedViaUV
    {V : RouteBReferenceOrders} {D : AdaptedInfraredCutoffData} (hV : V.PinnedViaUV D)
    (f m : ℕ) (hf : 2 ≤ f) (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (ω : Bool)
    (hα : (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0)
    (r : ℕ) : V f m hf χ α r = 0 := by
  by_cases hOcc : 0 < r + m
  swap
  · obtain rfl : r = 0 := by omega
    obtain rfl : m = 0 := by omega
    have hχ : χ = Fin.elim0 := funext fun i => i.elim0
    rw [hχ]
    exact hV.ordinary_zero f hf α
  ext E _
  let o : Fin f ⊕ Fin m := .inl ⟨0, by omega⟩
  let w := packet7InitialRadius D / 2
  have hw : 0 < w := packet7C3PositionScale_pos D
  let v (L : ℝ) (hL : 0 < L) (M : ℕ) : ℂ :=
    let hT := mul_pos hw hL
    letI : Fact (0 < w * L) := ⟨hT⟩
    nativeUVC3TopCoefficient (w * L) w hT hw ⟨1, by norm_num⟩ 0 M r χ α o E
  let a (L : ℝ) : ℕ → ℂ := if hL : 0 < L then v L hL else fun _ => 0
  have hLim : Tendsto (fun L => limUnder atTop (a L)) atTop (𝓝 (V f m hf χ α r E)) :=
    ((hV f m hf χ α r).2 E).2
  have hLrg : ∀ᶠ L : ℝ in atTop, 1 ≤ w * L :=
    (tendsto_id.const_mul_atTop hw).eventually_ge_atTop 1
  have hZero : ∀ᶠ L : ℝ in atTop, limUnder atTop (a L) = 0 := by
    filter_upwards [hLrg, eventually_gt_atTop (0 : ℝ)] with L hLarge hL
    have hv (M : ℕ) : a L M = 0 := by
      change (if h : 0 < L then v L h else fun _ => 0) M = 0
      rw [dif_pos hL]
      dsimp only [v]
      letI : Fact (0 < w * L) := ⟨mul_pos hw hL⟩
      rw [show nativeUVC3TopCoefficient (w * L) w (mul_pos hw hL) hw
        ⟨1, by norm_num⟩ 0 M r χ α o = 0 from ?_, VectorMeasure.zero_apply]
      exact packet7C3TopCoefficient_eq_zero_of_retainedChiralityCharge hOcc
        (w * L) w (mul_pos hw hL) hw hLarge _ 0 M χ α o ω hα
    exact (show Tendsto (a L) atTop (𝓝 0) by
      rw [show a L = fun _ => 0 from funext hv]
      exact tendsto_const_nhds).limUnder_eq
  exact tendsto_nhds_unique hLim (tendsto_const_nhds.congr' (hZero.mono fun _ h => h.symm))

end TiltedIsing.Impl.RG.Packet3
