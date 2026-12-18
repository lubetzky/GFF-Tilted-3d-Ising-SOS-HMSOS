-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingMarginal
import Mathlib.Tactic

/-! # Root summability at a fixed retained coefficient -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem centeredWeight_contact_pos {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (a : Fin (2*n+2) → JetLeg) (ha : n + jetWordOrder a ≠ 0) :
    0 < sourceRGRawAnchoredRemainderWeight 0 κ ρ (s/2) ⟨n, a, 0⟩ := by
  unfold sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
    sourceRGRawSourceWeight
  simp only [ha, if_false, mul_one]
  unfold jetPositionWeight
  positivity

/-- At a nonconstant-jet word the centered estimate controls the
coincident coefficient as well as all other source positions. -/
theorem routeB_translatedRoots_summable_of_centeredMass_of_order
    {I : Type*} {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (T : SourceRGRawSourceIndex → I → ℂ)
    (hT : Summable fun v : SourceRGRawSourceIndex × I =>
      sourceRGRawAnchoredRemainderWeight 0 κ ρ (s/2) v.1 * ‖T v.1 v.2‖)
    (n : ℕ) (a : Fin (2*n+2) → JetLeg) (x : Fin (2*n+2) → Pt)
    (ha : n + jetWordOrder a ≠ 0) :
    Summable fun z : Pt × I => ‖T ⟨n, a, fun l => x l - z.1⟩ z.2‖ := by
  have hw := centeredWeight_contact_pos (κ := κ) hρ hs n a ha
  refine routeB_translatedRoots_summable_of_centeredMass hκ hρ hs T hT n a x ?_
  have h := (hT.prod_factor (⟨n,a,0⟩ : SourceRGRawSourceIndex)).mul_left
    (sourceRGRawAnchoredRemainderWeight 0 κ ρ (s/2) ⟨n,a,0⟩)⁻¹
  simpa only [← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul] using h

end TiltedIsing.Impl.RG.Packet3
