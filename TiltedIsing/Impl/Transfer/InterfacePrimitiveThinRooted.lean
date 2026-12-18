-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfacePrimitiveThinPattern
import TiltedIsing.Impl.Combinatorics.ConnectedSets
import Mathlib.Tactic

/-! # Counting complete thin-group patterns on the quotient

At a fixed reference tiling the triangle footprint
determines the lozenge pattern, so connected triangle sets suffice
for the rooted count, including winding groups.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter Topology MeasureTheory TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open TiltedIsing.Impl.Combinatorics
open scoped Classical ENNReal TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

variable {C₀ : ℕ} {n Θ₁ Θ₂ : ℕ+}

/-- For one reference, the footprint is an injective code for the
pattern of oriented faces, since distinct matching tiles are disjoint. -/
theorem interfacePrimitiveFootprint_injOn (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    Set.InjOn interfaceFaceFootprint
      {P : Finset (InterfaceFaceOf n Θ₁ Θ₂) |
        (P : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1} := by
  intro P hP Q hQ he
  have hs : ∀ {A B : Finset (InterfaceFaceOf n Θ₁ Θ₂)},
      (A : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 →
      (B : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 →
      interfaceFaceFootprint A = interfaceFaceFootprint B → A ⊆ B := by
    intro A B hA hB hAB q hq
    have hn : (interfaceQuotientPlaquetteTriangles q.1).Nonempty := by
      apply Finset.card_pos.mp
      simp [interfaceQuotientPlaquetteTriangles_card]
    obtain ⟨x, hx⟩ := hn
    have hxA := mem_interfaceFaceFootprint.mpr ⟨q, hq, hx⟩
    rw [hAB] at hxA
    obtain ⟨r, hr, hxr⟩ := mem_interfaceFaceFootprint.mp hxA
    by_cases hqr : q = r
    · rwa [hqr]
    · exact False.elim (Finset.disjoint_left.mp
        (interfaceReferenceFaces_triangles_disjoint (sosPhysicalImageReference_monotone M)
          (hA hq) (hB hr) hqr) hx hxr)
  exact Finset.Subset.antisymm (hs hP hQ he) (hs hQ hP he.symm)

/-- A connected reference-face pattern of size `m` containing a given
triangle has at most `81^m` possibilities at a fixed reference. -/
theorem interfacePrimitiveRootedPatterns_card_le (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (T : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)))
    (hT : ∀ P ∈ T,
      (P : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 ∧
      P.card = m ∧ x ∈ interfaceFaceFootprint P ∧
      ((honeycombTorus n Θ₁ Θ₂).induce (interfaceFaceFootprint P : Set _)).Connected) :
    T.card ≤ 81 ^ m := by
  let H := quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)
  let R := connectedVertexSetsMeetingRoots H {x} (2 * m)
  have hsub : (T.image interfaceFaceFootprint : Set _) ⊆ R := by
    intro S hS
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hP', hsize, hx, hc⟩ := hT P hP
    refine ⟨?_, hc, x, Finset.mem_singleton_self _, hx⟩
    rw [interfaceFaceFootprint_card_of_reference (sosPhysicalImageReference_monotone M)
      (fun _ hq => hP' hq), hsize]
  have hcard := Finset.card_image_of_injOn (s := T) (f := interfaceFaceFootprint)
    (fun P hP Q hQ => interfacePrimitiveFootprint_injOn M (hT P hP).1 (hT Q hQ).1)
  have hcount := connectedSetCountOnRoots H 3
    (quotientHoneycomb_degree_le (diagonalLattice n Θ₁ Θ₂)) {x} (2 * m)
  calc
    T.card = (T.image interfaceFaceFootprint).card := hcard.symm
    _ ≤ R.ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (connectedVertexSetsMeetingRoots_finite H {x} (2 * m))
    _ ≤ 3 ^ (2 * (2 * m - 1)) := by simpa [R] using hcount
    _ ≤ 81 ^ m := by
      rw [show (81 : ℕ) = 3 ^ 4 by decide, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)

end TiltedIsing.Impl.Transfer
end
