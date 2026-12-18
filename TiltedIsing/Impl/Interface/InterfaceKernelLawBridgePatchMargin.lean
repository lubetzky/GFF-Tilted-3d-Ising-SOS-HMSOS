-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeRootedComparison

/-! # A finite encoded margin for the rooted comparison

The rooted tiling patch at §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] fits in a finite base-field
square after adding the black neighbours of its white vertices. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- A margin depending only on the radius and inverse temperature contains a
connected rooted comparison patch and all its required black neighbours. -/
theorem interfaceKernelLaw_rootedPatch_of_margin (β : ℝ) (r : ℕ) :
    ∃ m : ℕ, ∀ margin ≥ m, ∀ A : Finset (ℤ × ℤ),
      ∃ (S : Finset HexVertex) (root : ↥S),
        (honeycomb.induce (S : Set HexVertex)).Connected ∧
        (∀ v, periodDistance true (triangleCenter v) (0 : DiagonalPoint) ≤
          (r : ℝ) + historyRadius β + 9 → v ∈ S) ∧
        (∀ v ∈ S, v.2 = true → v.1 ∈ interfaceKernelLawPatch margin A r) ∧
        (∀ v ∈ S, v.2 = false → ∀ i : Fin 3,
          honeycombWhiteNeighborCoord v.1 i ∈ interfaceKernelLawPatch margin A r) := by
  obtain ⟨S, root, _, hconn, hcover⟩ :=
    interfaceRootedTilingPatch_exists 0 ((r : ℝ) + historyRadius β + 9)
  let T : Finset (ℤ × ℤ) := S.image Prod.fst ∪
    S.biUnion (fun v => Finset.univ.image (honeycombWhiteNeighborCoord v.1))
  let m : ℕ := T.sup (fun x => max x.1.natAbs x.2.natAbs)
  refine ⟨m, ?_⟩
  intro margin hm A
  have hT : ∀ x ∈ T, x ∈ interfaceKernelLawPatch margin A r := by
    intro x hx
    have hbound : max x.1.natAbs x.2.natAbs ≤ margin :=
      (Finset.le_sup (f := fun x : ℤ × ℤ => max x.1.natAbs x.2.natAbs) hx).trans hm
    have h1 : (x.1.natAbs : ℤ) ≤ (r + margin : ℕ) := by
      exact_mod_cast (le_trans (le_max_left _ _) (le_trans hbound (Nat.le_add_left _ _)))
    have h2 : (x.2.natAbs : ℤ) ≤ (r + margin : ℕ) := by
      exact_mod_cast (le_trans (le_max_right _ _) (le_trans hbound (Nat.le_add_left _ _)))
    rcases x with ⟨x₁, x₂⟩
    change (x₁, x₂) ∈ (Finset.Icc (-(↑(r + margin) : ℤ)) (↑(r + margin) : ℤ)).product
      (Finset.Icc (-(↑(r + margin) : ℤ)) (↑(r + margin) : ℤ))
    rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    simp only [Int.natCast_natAbs] at h1 h2
    exact ⟨⟨by linarith [neg_abs_le x₁], by linarith [le_abs_self x₁]⟩,
      ⟨by linarith [neg_abs_le x₂], by linarith [le_abs_self x₂]⟩⟩
  refine ⟨S, root, hconn, hcover, ?_, ?_⟩
  · intro v hv _
    apply hT
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  · intro v hv _ i
    apply hT
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨v, hv, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)

/-- Equal encoded patches therefore agree on a connected rooted patch once the
margin is sufficiently large. -/
theorem interfaceKernelLaw_matching_rootedPatch_of_margin {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) (r : ℕ) :
    ∃ m : ℕ, ∀ margin ≥ m, ∀ (A : Finset (ℤ × ℤ))
      (b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV)
      (q q' : InterfaceKernelLawRealization U β margin A r b),
      ∃ (S : Finset HexVertex) (root : ↥S),
        (honeycomb.induce (S : Set HexVertex)).Connected ∧
        (∀ v, periodDistance true (triangleCenter v) (0 : DiagonalPoint) ≤
          (r : ℝ) + historyRadius β + 9 → v ∈ S) ∧
        (∀ v ∈ S, (physicalMatchingEquiv q.n q.a q.c q.M.1).val v =
          (physicalMatchingEquiv q'.n q'.a q'.c q'.M.1).val v) := by
  obtain ⟨m, hm⟩ := interfaceKernelLaw_rootedPatch_of_margin β r
  refine ⟨m, ?_⟩
  intro margin hmargin A b q q'
  obtain ⟨S, root, hc, hcover, hb, hw⟩ := hm margin hmargin A
  exact ⟨S, root, hc, hcover, interfaceKernelLaw_matching_eq_of_patch_neighbors q q' S hb hw⟩

/-- No fixed additive margin makes the current coordinate square contain every
flat radius ball. This is a geometric limitation of the chosen encoding. -/
theorem interfaceKernelLaw_no_uniform_patch_margin (margin : ℕ) :
    ∃ (r : ℕ) (v : HexVertex),
      periodDistance true (triangleCenter v) (0 : DiagonalPoint) ≤ (r : ℝ) ∧
      v.2 = true ∧ v.1 ∉ interfaceKernelLawPatch margin ∅ r := by
  let k : ℕ := margin + 10
  let r : ℕ := 3 * k
  let v : HexVertex := blackVertex ((4 * (k : ℤ)), 2 * (k : ℤ))
  refine ⟨r, v, ?_, rfl, ?_⟩
  · have hk : (10 : ℝ) ≤ k := by dsimp [k]; exact_mod_cast (Nat.le_add_left 10 margin)
    have hp : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
    apply Real.sqrt_le_iff.mpr
    refine ⟨hp, ?_⟩
    dsimp [periodDistance, triangularDistanceSq, triangleCenter, latticePoint, v,
      blackVertex, r]
    push_cast
    nlinarith
  · intro hv
    change (4 * (k : ℤ), 2 * (k : ℤ)) ∈
      (Finset.Icc (-(↑(r + margin) : ℤ)) (↑(r + margin) : ℤ)).product
      (Finset.Icc (-(↑(r + margin) : ℤ)) (↑(r + margin) : ℤ)) at hv
    rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc] at hv
    have h := hv.1.2
    dsimp [r, k] at h
    push_cast at h
    omega

end
end TiltedIsing.Impl.Interface
