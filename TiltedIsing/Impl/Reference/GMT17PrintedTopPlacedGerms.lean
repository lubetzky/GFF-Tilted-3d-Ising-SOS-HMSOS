-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopPlacementSum
public import TiltedIsing.Impl.Reference.GMT17PrintedTopTestSum
import Mathlib.Tactic

/-! # From normal summability of whole top placements to their conserving germ -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The tested symbol of a whole placement of (6.58), p. 58, is
continuous before eliminating the conserving delta of (6.17). -/
theorem continuous_topPlacementFastSymbol (a : ℝ) {s : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint) (t : Fin s → Position) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) :
    Continuous (topPlacementFastSymbol a endpoints t d c) := by
  classical
  change Continuous (fun k => topPlacementFastSymbol a endpoints t d c k)
  simp only [topPlacementFastSymbol]
  apply Continuous.const_mul
  refine continuous_finsetSum _ fun e _ => ?_
  unfold topSelectionSymbol
  dsimp only
  split_ifs
  · exact continuous_const
  · exact (continuous_wordSymbol _ _).const_mul _

private theorem bareEndpoint_countable : Countable BareEndpoint := by
  let f : BareEndpoint → Unit ⊕ (Bool × ℕ)
    | .plaquette => .inl ()
    | .contour b k => .inr (b, k)
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> simp_all [f]
  exact hf.countable

/-- Normal summability of the bare placement symbols yields the
continuous conserving germ of the tested fast successor. The proof
uses the original inner and outer sums in (6.57)–(6.59), pp. 58–59. -/
theorem Step.top_fast_conservingGerm_of_placement_bound {a w : ℝ} {U : Action 1}
    (h : Step a 0 (fun _ => (w, 0)) U) {d : ℕ}
    {c : Fin (2 * (d + 1)) → Fin 4} {m : Position}
    (hc : ∑ i, fermiPoint (c i) = GMT17Native.momentumShift m)
    {b : (Σ τ : GN 0 d, Fin τ.1 → Position) → ℝ} (hb : Summable b)
    (hbound : ∀ (i : Σ τ : GN 0 d, Fin τ.1 → Position) k,
      ‖topPlacementFastSymbol a i.1.2 i.2 d c k‖ ≤ b i) :
    HasConservingGerm
      (fun q : Probe 1 (2 * (d + 1)) => U d q - torusPairing q (bareSymbol a d q.color))
      c (fun p => ∑' i : (Σ τ : GN 0 d, Fin τ.1 → Position),
        topPlacementFastSymbol a i.1.2 i.2 d c (conservingMomenta p)) := by
  let endpointCountable : Countable BareEndpoint := bareEndpoint_countable
  let treeCountable : Countable (GN 0 d) :=
    show Countable (Σ s : ℕ, Fin (s + 1) → BareEndpoint) from inferInstance
  let placedCountable : Countable (Σ τ : GN 0 d, Fin τ.1 → Position) := inferInstance
  let F (i : Σ τ : GN 0 d, Fin τ.1 → Position) :=
    topPlacementFastSymbol a i.1.2 i.2 d c
  have hF (i) : Continuous (F i) :=
    continuous_topPlacementFastSymbol a i.1.2 i.2 d c
  apply hasConservingGerm_of_torusPairing_hasSum (n := 2 * d + 1) hc F hF hb hbound
  intro q hq
  have hpair := torusPairing_hasSum_of_norm_bound q F hF hb hbound
  have houter := hpair.sigma fun τ => (hpair.summable.sigma_factor τ).hasSum
  have hid := h.top_fast_hasSum_nested d q
  have he :
      (fun τ : GN 0 d => ∑' t : Fin τ.1 → Position, torusPairing q (F ⟨τ, t⟩)) =
      fun τ : GN 0 d => ∑' t : Fin τ.1 → Position,
        torusPairing q (topPlacementFastSymbol a τ.2 t d q.color) := by
    simp only [F, hq]
  rw [he] at houter
  exact (houter.unique hid) ▸ hpair

end TiltedIsing.Impl.Reference.GMT17Printed
