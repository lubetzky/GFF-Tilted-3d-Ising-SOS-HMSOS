-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeTarget
public import TiltedIsing.Impl.Lozenge.TorusHeight

/-! # Matching agreement from the encoded patch

The base field records the matching orientation at black vertices
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). A white orientation is determined
by the three neighboring black orientations. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge
open scoped Classical

/-- Common encoded data identify matching orientations on any patch whose
white vertices have all three neighboring black coordinates in the encoding. -/
theorem interfaceKernelLaw_matching_eq_of_patch_neighbors {C₀ : ℕ}
    {U : InterfacePerturbation C₀} {β : ℝ} {margin : ℕ}
    {A : Finset (ℤ × ℤ)} {r : ℕ}
    {b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV}
    (q q' : InterfaceKernelLawRealization U β margin A r b)
    (S : Finset HexVertex)
    (hblack : ∀ v ∈ S, v.2 = true → v.1 ∈ interfaceKernelLawPatch margin A r)
    (hwhite : ∀ v ∈ S, v.2 = false →
      ∀ i : Fin 3, honeycombWhiteNeighborCoord v.1 i ∈ interfaceKernelLawPatch margin A r) :
    ∀ v ∈ S, (physicalMatchingEquiv q.n q.a q.c q.M.1).val v =
      (physicalMatchingEquiv q'.n q'.a q'.c q'.M.1).val v := by
  let M := physicalMatchingEquiv q.n q.a q.c q.M.1
  let N := physicalMatchingEquiv q'.n q'.a q'.c q'.M.1
  have hb (x : ℤ × ℤ) (hx : x ∈ interfaceKernelLawPatch margin A r) :
      M.val (blackVertex x) = N.val (blackVertex x) := by
    have h := congrFun (q.patch_eq.trans q'.patch_eq.symm) ⟨x, hx⟩
    exact h
  intro v hv
  rcases v with ⟨x, color⟩
  cases color with
  | true =>
    exact hb x (hblack (x, true) hv rfl)
  | false =>
    have hneighbor (i : Fin 3) : M.val (lozengeNeighbor (whiteVertex x) i) =
        N.val (lozengeNeighbor (whiteVertex x) i) := by
      exact hb _ (hwhite (x, false) hv rfl i)
    have hm := (M.choice_neighbor_iff (whiteVertex x) (M.val (whiteVertex x))).2 rfl
    rw [hneighbor] at hm
    exact ((N.choice_neighbor_iff (whiteVertex x) (M.val (whiteVertex x))).1 hm).symm

end TiltedIsing.Impl.Interface
