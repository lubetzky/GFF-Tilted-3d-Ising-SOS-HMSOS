-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceFiniteRepresentatives

/-! # Refining a finite cover with a common representative -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Refine the cells of a finite cover inside the original family. The
diameter condition keeps the first comparison after choosing the
representative for the second comparison. -/
theorem exists_finite_representatives_of_refined_cover
    {X I : Type*} [Finite I] {U : Set X} {R R' : I → X → X → Prop} {S : X → X → Prop}
    (hR : ∀ i, ∃ T ⊆ U, T.Finite ∧ ∀ x ∈ U, ∃ z ∈ T, R i x z)
    (hSpan : ∀ i ⦃x y z⦄, R i x z → R i y z → R' i x y)
    (hS : ∀ V : Set X, V ⊆ U → ∃ T ⊆ V, T.Finite ∧ ∀ x ∈ V, ∃ y ∈ T, S x y) :
    ∃ T ⊆ U, T.Finite ∧ ∀ x ∈ U, ∃ y ∈ T, (∀ i, R' i x y) ∧ S x y := by
  classical
  choose T hSub hT hCover using hR
  letI (i : I) : Finite (T i) := (hT i).to_subtype
  let K := (i : I) → T i
  let cell (z : K) := {x ∈ U | ∀ i, R i x (z i).val}
  have hCell (z : K) : cell z ⊆ U := fun _ h => h.1
  choose Q hQ hQFin hQCover using fun z => hS (cell z) (hCell z)
  refine ⟨⋃ z : K, Q z, ?_, Set.finite_iUnion hQFin, ?_⟩
  · intro x hx
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hx
    exact hCell z (hQ z hz)
  · intro x hx
    choose z hz hRz using fun i => hCover i x hx
    let k : K := fun i => ⟨z i, hz i⟩
    obtain ⟨y, hy, hSxy⟩ := hQCover k x ⟨hx, hRz⟩
    exact ⟨y, Set.mem_iUnion.mpr ⟨k, hy⟩, fun i => hSpan i (hRz i) ((hQ k hy).2 i), hSxy⟩

end TiltedIsing.Impl.RG.Packet3
