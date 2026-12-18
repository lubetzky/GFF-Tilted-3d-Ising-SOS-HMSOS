-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkFixedOutputCover
import Mathlib.Tactic

/-! # A fixed output chart inside large quotient tori -/

public section
open Classical Filter
open scoped Topology

namespace TiltedIsing.Impl.RG
open Lozenge

/-- Output labels in the physical planar coordinates used by the
torus convention. -/
@[expose] def torusFirstTreesBulkOutput {d : ℕ} (site : Fin d → HexCoord)
    (j : Fin (2*d)) : HexVertex :=
  let z := torusFirstTreesPlanarChartOutput site j
  (torusFirstStepModeCoordinates.symm z.1,z.2)

/-- Eventually the finite output window embeds in a complete ordered
quotient listing, and all edges of the fixed source set project injectively. -/
theorem torusFirstTrees_bulkOutputChart_eventually
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ m, T m ∈ A.tori)
    (hscale : Tendsto (fun m => ((T m).scale : ℝ)) atTop atTop)
    (F : Finset TorusFirstTreesPlanarSourceEdge)
    {d : ℕ} (p : Fin (2*d) → HexVertex) (hp : Function.Injective p) :
    ∀ᶠ n : ℕ in atTop,
      let Γ := rgPeriodLattice (T n).basis
      let N := Nat.card (HexCoord ⧸ Γ)
      Function.Injective (fun f : F => rgPlanarEdgeOrbit (T n) f.val.val) ∧
      ∃ out : Fin (2*N) ≃ QuotientHexVertex Γ, ∃ f : Fin (2*d) ↪o Fin (2*N),
        out ∘ f = quotientHex Γ ∘ p := by
  let H := F.biUnion (fun e => {e.val.1, e.val.2})
  let W := ((Finset.univ.image p) ∪ H).image Prod.fst
  filter_upwards [torusFirstTrees_eventually_injective_planarPositions
    (torusFirstTreesAdmissibleTorusFamily A T hT hscale) W] with n hn
  intro Γ N
  have hv : Set.InjOn (quotientHex Γ) (↑((Finset.univ.image p) ∪ H) : Set HexVertex) := by
    intro x hx y hy hxy
    have hmem {z : HexVertex} (hz : z ∈ (Finset.univ.image p) ∪ H) : z.1 ∈ W :=
      Finset.mem_image.mpr ⟨z,hz,rfl⟩
    exact Prod.ext (hn (hmem hx) (hmem hy) (congrArg Prod.fst hxy))
      ((quotientHex_eq_iff Γ _ _).mp hxy).2
  constructor
  · intro e f h
    obtain ⟨h₁,h₂⟩ := torusFirstTrees_orbitEndpoints_eq_of_blackFirst (T n)
      e.val.property.1 f.val.property.1 e.val.property.2 f.val.property.2 h
    have he (f : F) : f.val.val.1 ∈ (Finset.univ.image p) ∪ H ∧
        f.val.val.2 ∈ (Finset.univ.image p) ∪ H :=
      ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f.val,f.property,by simp⟩),
       Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f.val,f.property,by simp⟩)⟩
    exact Subtype.ext (Subtype.ext (Prod.ext (hv (he e).1 (he f).1 h₁)
      (hv (he e).2 (he f).2 h₂)))
  · let V := QuotientHexVertex Γ
    letI : Fintype V := Fintype.ofFinite V
    have hcard : Fintype.card V = 2*N := by
      rw [← Nat.card_eq_fintype_card]
      change Nat.card ((HexCoord ⧸ Γ) × Bool) = 2*N
      rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,mul_comm]
    apply torusFirstTrees_extend_ordered_output (quotientHex Γ ∘ p) _ hcard
    intro i j hij
    apply hp
    exact hv (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) hij

end TiltedIsing.Impl.RG
