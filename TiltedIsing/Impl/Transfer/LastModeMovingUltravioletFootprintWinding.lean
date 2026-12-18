-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletWinding
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPortReserve
import Mathlib.Tactic

/-! # Winding of the full lifted ultraviolet footprint -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped BigOperators

/-- A collision between two lifted input cells pays the winding
rate from the tree-line lengths and the input sizes alone. This also
covers trees with no residual pairs. The charge at each input is at
most twice its size (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_footprintWinding_le
    {Ξ : Type} {V : Type*} [TopologicalSpace Ξ] [Fintype V] [DecidableEq V]
    (A : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ A.tori)
    (G : SimpleGraph V) (hG : G.Connected) (root : V)
    (p : V → RGPlanarPattern) (Z : V → rgPeriodLattice T.basis)
    (x₀ : ℂ) (child parent : {v : V // v ≠ root} → ℂ) (a : ℝ) (ha : 0 ≤ a) :
    let R := torusFirstStepModeCoordinates
    let port (i : V) (v : HexVertex) := jetShellSite (R (-v.1) - R (Z i).val)
    let ports (i : V) := {x | ∃ v ∈ rgPlanarPatternSupportFinset (p i), x = port i v}
    x₀ ∈ ports root →
    (∀ v, child v ∈ ports v.val) →
    (∀ v, parent v ∈ ports (renormalizedAnchorParent G hG root v)) →
    ∀ i j (v w : HexVertex),
      v ∈ rgPlanarPatternSupportFinset (p i) →
      w ∈ rgPlanarPatternSupportFinset (p j) →
      let x := v.1 + (Z i).val
      let y := w.1 + (Z j).val
      (x : HexCoord ⧸ rgPeriodLattice T.basis) = (y : HexCoord ⧸ rgPeriodLattice T.basis) →
      x ≠ y →
      Real.exp (a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) ≤
        (∏ i, Real.exp (2 * a * (rgPlanarPatternSize (p i) : ℝ))) *
          ∏ e, Real.exp (2 * a * Real.sqrt ‖child e - parent e‖) := by
  intro R port ports hx₀ hchild hparent i j v w hv hw x y hq hxy
  let e := torusFirstStep_periodModeEquiv T
  let γ := e ⟨x - y, QuotientAddGroup.eq_iff_sub_mem.mp hq⟩
  have hγ : γ ≠ 0 := by
    intro h
    have he : e ⟨x - y, QuotientAddGroup.eq_iff_sub_mem.mp hq⟩ = e 0 :=
      h.trans (map_zero e).symm
    exact hxy (sub_eq_zero.mp (congrArg Subtype.val (e.injective he)))
  have hhop (i : V) (c d : ℂ) (hc : c ∈ ports i) (hd : d ∈ ports i) :
      Real.sqrt ‖c - d‖ ≤ (rgPlanarPatternSize (p i) : ℝ) := by
    obtain ⟨v, hv, rfl⟩ := hc
    obtain ⟨w, hw, rfl⟩ := hd
    exact lastMode_liftedPatternPort_sqrtDist_le_size (p i) hv hw (R (Z i).val)
  have hz : port i v - port j w + jetShellSite γ.val = 0 := by
    have hval : γ.val = R (x - y) := rfl
    rw [hval, show R (x - y) = R x - R y from map_sub R x y]
    have hport (i : V) (v : HexVertex) : port i v = jetShellSite (-(R (v.1 + (Z i).val))) := by
      dsimp only [port]
      rw [map_neg R, map_add R]
      congr 1
      abel
    rw [hport, hport]
    change jetShellSite (-(R x)) - jetShellSite (-(R y)) + jetShellSite (R x - R y) = 0
    apply Complex.ext <;> simp [jetShellSite] <;> ring
  have h := lastMode_liftedPort_modePeriodRate_le A hT G hG root ports x₀ hx₀ child parent
    hchild hparent (fun i => (rgPlanarPatternSize (p i) : ℝ)) (fun _ => Nat.cast_nonneg _)
    hhop i j (port i v) (port j w) ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ γ hγ a ha
  simpa only [hz, norm_zero, Real.sqrt_zero, mul_zero, Real.exp_zero, one_mul, mul_assoc] using h

end TiltedIsing.Impl.Transfer
