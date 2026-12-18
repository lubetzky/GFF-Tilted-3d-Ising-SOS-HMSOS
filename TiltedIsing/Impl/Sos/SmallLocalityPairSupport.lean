-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalitySupport

/-! # Exact inner supports when both surfaces change

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The inner reference is the intermediate configuration.
Both it and the inner state are copied relative to the original reference;
their disagreement support is nevertheless transported exactly.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

namespace LocalCopy
/-- Copying two modifications preserves their entire pairwise disagreement
set, even though neither of them need equal the original reference. -/
theorem copy_pair_disagreement_support {X Y : Type*} (π : X → Y) (f : Y → Bool)
    (S : Set X) (hS : Set.InjOn π S) (σ τ : LiftedState π f S) :
    {y | (copy π f S σ).1 y ≠ (copy π f S τ).1 y} =
      π '' {x | σ.1 x ≠ τ.1 x} := by
  ext y
  constructor
  · intro hy
    have hm : y ∈ π '' S := by
      by_contra hn
      exact hy (((copy π f S σ).2 y hn).trans ((copy π f S τ).2 y hn).symm)
    obtain ⟨x, hx, rfl⟩ := hm
    exact ⟨x, by simpa only [Set.mem_setOf_eq, copy_on_patch π f S hS σ hx,
      copy_on_patch π f S hS τ hx] using hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hm : x ∈ S := by
      by_contra hn
      exact hx ((σ.2 x hn).trans (τ.2 x hn).symm)
    simpa only [Set.mem_setOf_eq, copy_on_patch π f S hS σ hm, copy_on_patch π f S hS τ hm] using hx
end LocalCopy

/-- Exact quotient support transport with an actual modified intermediate
reference. No sorting or monotonicity assumption on that reference is needed. -/
theorem sosSmallLocality_copy_axisDefectSupport_pair
    (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube)
    (hS : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) S)
    (σ τ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) :
    (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) ''
        axisDefectSupport i
          (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c))
          (fun c => (LocalCopy.copy _ f S τ).1 (QuotientAddGroup.mk c)) =
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) ''
        axisDefectSupport i σ.1 τ.1 := by
  rw [axisDefectSupport_eq_changedCube_image, axisDefectSupport_eq_changedCube_image]
  ext q
  constructor
  · rintro ⟨v, ⟨c, hc, rfl⟩, rfl⟩
    have hs := LocalCopy.copy_pair_disagreement_support _ f S hS σ τ
    have hm : (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
          {x | σ.1 x ≠ τ.1 x} := by
      rw [← hs]
      exact hc
    obtain ⟨x, hx, he⟩ := hm
    exact ⟨axisPlanePoint i x, ⟨x, hx, rfl⟩,
      physicalQuotient_eq_implies_axisQuotient_eq n Θ₁ Θ₂ i x c he⟩
  · rintro ⟨v, ⟨c, hc, rfl⟩, rfl⟩
    have hcs : c ∈ S := by
      by_contra hn
      exact hc ((σ.2 c hn).trans (τ.2 c hn).symm)
    refine ⟨axisPlanePoint i c, ⟨c, ?_, rfl⟩, rfl⟩
    change (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c) ≠
      (LocalCopy.copy _ f S τ).1 (QuotientAddGroup.mk c)
    rwa [LocalCopy.copy_on_patch _ f S hS σ hcs,
      LocalCopy.copy_on_patch _ f S hS τ hcs]

/-- On the embedded sheet the inner support agrees literally, not only after
projection. This retains the actual changed intermediate in both fiber tests. -/
theorem sosSmallLocality_copy_axisDefectSupport_pair_on_patch
    (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube) (V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ τ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) (v : Square) (hv : v ∈ V) :
    v ∈ axisDefectSupport i
        (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c))
        (fun c => (LocalCopy.copy _ f S τ).1 (QuotientAddGroup.mk c)) ↔
      v ∈ axisDefectSupport i σ.1 τ.1 := by
  have hb : axisPlanePoint i (axisDefectSupport.axisFiberBase i v) ∈ V := by
    fin_cases i <;> exact hv
  have he := sosSmallLocality_copy_fiber n Θ₁ Θ₂ i f S V hSV hV σ _ hb
  have he' := sosSmallLocality_copy_fiber n Θ₁ Θ₂ i f S V hSV hV τ _ hb
  change (fiber i _ _ ≠ fiber i _ _) ↔ (fiber i _ _ ≠ fiber i _ _)
  rw [he, he']

end
end TiltedIsing.Impl.Sos
end
