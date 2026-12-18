-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlanarWindowMaskFastRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionPlaneNestedLength
import Mathlib.Tactic

/-! # Fast addresses over a pattern subset embed into those over a larger set (M1.1, step 2)

The fast addresses `UVPlaneFastRawAddress Zs O₁ d` over a subset `Zs ⊆ Z` of patterns and a subset
`O₁ ⊆ O₂` of primitive orders embed into those over `Z` and `O₂`, preserving the weight. The image
is the set of addresses whose patterns lie in `Zs` and whose order lies in `O₁`. Consequently the
masked child of every primitive order is a sum over one common carrier of the addresses of that
order whose patterns lie in `Zs`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

/-- The embedding of fast addresses over `Zs` and `O₁` into those over `Z` and `O₂`. -/
@[expose] def uvPlaneFastAddressEmbed {Zs Z : Finset TorusFirstTreesPlanarInput} (hZ : Zs ⊆ Z)
    {O₁ O₂ : Finset ℕ} (hO : O₁ ⊆ O₂) {d : ℕ} :
    UVPlaneFastRawAddress Zs O₁ d → UVPlaneFastRawAddress Z O₂ d
  | .inl u => .inl u
  | .inr ⟨k, J, P, h⟩ =>
    .inr ⟨⟨k.val, hO k.property⟩, J, fun i => ⟨(P i).val, hZ (P i).property⟩, h⟩

/-- Addresses whose order lies in `O₁` and whose patterns lie in `Zs`. -/
@[expose] def uvPlaneFastAddressInRange (Zs : Finset TorusFirstTreesPlanarInput) (O₁ : Finset ℕ)
    {Z : Finset TorusFirstTreesPlanarInput} {O₂ : Finset ℕ} {d : ℕ} :
    UVPlaneFastRawAddress Z O₂ d → Prop
  | .inl _ => True
  | .inr ⟨k, _, P, _⟩ => k.val ∈ O₁ ∧ ∀ i, (P i).val ∈ Zs

/-- Addresses all of whose patterns lie in `Zs` (the compensator address always does). -/
@[expose] def uvPlaneFastAddressInPatterns (Zs : Finset TorusFirstTreesPlanarInput)
    {Z : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ} {d : ℕ} :
    UVPlaneFastRawAddress Z O d → Prop
  | .inl _ => True
  | .inr ⟨_, _, P, _⟩ => ∀ i, (P i).val ∈ Zs

/-- The total primitive order of an address: zero for the compensator. -/
@[expose] def uvPlaneFastAddressOrder {Z : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ}
    {d : ℕ} : UVPlaneFastRawAddress Z O d → ℕ
  | .inl _ => 0
  | .inr ⟨k, _, _, _⟩ => k.val + 1

theorem uvPlaneFastAddress_sum_embed {A : Type*} [AddCommMonoid A]
    {Zs Z : Finset TorusFirstTreesPlanarInput} (hZ : Zs ⊆ Z) {O₁ O₂ : Finset ℕ} (hO : O₁ ⊆ O₂)
    {d : ℕ} (f : UVPlaneFastRawAddress Z O₂ d → A) :
    ∑ h : UVPlaneFastRawAddress Zs O₁ d, f (uvPlaneFastAddressEmbed hZ hO h) =
      ∑ h : UVPlaneFastRawAddress Z O₂ d, if uvPlaneFastAddressInRange Zs O₁ h then f h else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun h _ => uvPlaneFastAddressEmbed hZ hO h) ?_ ?_ ?_ ?_
  · intro h _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases h with u | ⟨k, J, P, h⟩
    · trivial
    · exact ⟨k.property, fun i => (P i).property⟩
  · intro h₁ _ h₂ _ h
    rcases h₁ with u₁ | ⟨k₁, J₁, P₁, h₁⟩ <;> rcases h₂ with u₂ | ⟨k₂, J₂, P₂, h₂⟩
    · cases u₁; cases u₂; rfl
    · cases h
    · cases h
    · have h' := Sum.inr.inj h
      injection h' with h1 h2
      have hk' : k₁ = k₂ := Subtype.ext (congrArg (fun x : ↥O₂ => x.val) h1)
      subst hk'
      have h2' := eq_of_heq h2
      injection h2' with h3 h4
      subst h3
      injection h4 with h5 h6
      have hP' : P₁ = P₂ := funext fun i =>
        Subtype.ext (congrArg (fun x : ↥Z => x.val) (congrFun h5 i))
      subst hP'
      rw [eq_of_heq h6]
  · intro h hh
    obtain ⟨-, hh⟩ := Finset.mem_filter.mp hh
    rcases h with u | ⟨k, J, P, hist⟩
    · exact ⟨.inl u, Finset.mem_univ _, rfl⟩
    · obtain ⟨hk, hP⟩ := hh
      exact ⟨.inr ⟨⟨k.val, hk⟩, J, fun i => ⟨(P i).val, hP i⟩, hist⟩, Finset.mem_univ _, rfl⟩
  · intro h _; rfl

/-- The weight is unchanged by the embedding. -/
theorem uvPlaneFastAddress_weight_embed [LinearOrder FieldOccurrence] {n d m : ℕ}
    {p : Fin 2 → ℝ × ℝ} {Zs Z : Finset TorusFirstTreesPlanarInput} (hZ : Zs ⊆ Z)
    {O₁ O₂ : Finset ℕ} (hO : O₁ ⊆ O₂)
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (amp : TorusFirstTreesPlanarInput → ℂ) (sites : ℕ ≃ HexCoord) (J : JetKernel p)
    (w : SourceWord) (α : Fin m → JetLeg) (x : Fin m → Pt)
    (h : UVPlaneFastRawAddress Zs O₁ d) :
    UVPlaneFastRawAddress.weight C loc emit amp sites J w m α x (uvPlaneFastAddressEmbed hZ hO h) =
      UVPlaneFastRawAddress.weight C loc emit amp sites J w m α x h := by
  rcases h with u | ⟨k, I, P, h⟩ <;> rfl

end TiltedIsing.Impl.RG.Packet3
