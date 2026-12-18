-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.MatchingCylinderContours
import Mathlib.Tactic

/-! # Filling roots in quotient balls

The possible root plaquettes within `Cm` of a filled cube in the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. Integer offset boxes represent quotient ℓ∞ balls; projection can only reduce their cardinality.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Plaquettes with base cube at quotient ℓ∞ distance at most r from v
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). All three orientations are retained. -/
def nearbyPlaquettes {L : AddSubgroup Cube} (v : CubeClass L) (r : ℕ) :
    Finset (Plaquette L) :=
  let I := Finset.Icc (-(r : ℤ)) (r : ℤ)
  ((I.product (I.product I)).product (Finset.univ : Finset (Fin 3))).image
    (fun p => (v + QuotientAddGroup.mk p.1, p.2))

/-- The number of root plaquettes in a quotient box is bounded independently
of the lattice and the cube. -/
theorem nearbyPlaquettes_card_le {L : AddSubgroup Cube} (v : CubeClass L) (r : ℕ) :
    (nearbyPlaquettes v r).card ≤ 3 * (2 * r + 1) ^ 3 := by
  have hI : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  let I := Finset.Icc (-(r : ℤ)) (r : ℤ)
  have hp : ((I.product (I.product I)).product (Finset.univ : Finset (Fin 3))).card =
      3 * (2 * r + 1) ^ 3 := by
    dsimp only [I]
    simp only [Finset.product_eq_sprod, Finset.card_product, hI, Finset.card_univ, Fintype.card_fin]
    ring
  exact (Finset.card_image_le).trans_eq hp

/-- The geometric input of the proof of Proposition 6.25 [`prop:ising-contour-kernel`]: every filled cube has a
contour plaquette within linear quotient distance. This condition is
separate from the counting argument and will be discharged by the
matching-sector filling-geometry theorem. -/
def HasFillingRootGeometry {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (K : ℕ) : Prop :=
  ∀ (γ : Contour L height) (v : CubeClass L), filling γ v = true →
    ∃ p ∈ γ.val, p ∈ nearbyPlaquettes v (K * mass γ)

/-- Count contours of prescribed mass whose filling contains a cube,
using the root geometry and the rooted animal count. -/
theorem fillingRootCount_of_geometry {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (K : ℕ) (hgeometry : HasFillingRootGeometry (L := L) (height := height) K)
    (s : Finset (Contour L height)) (v : CubeClass L) (m : ℕ) :
    (s.filter fun γ => filling γ v = true ∧ mass γ = m).card ≤
      3 * (2 * K + 1) ^ 3 * m ^ 3 * 18 ^ (2 * (m - 1)) := by
  let t := s.filter fun γ => filling γ v = true ∧ mass γ = m
  let roots := nearbyPlaquettes v (K * m)
  let fiber := fun p => s.filter fun γ => p ∈ γ.val ∧ mass γ = m
  have ht : t ⊆ roots.biUnion fiber := by
    intro γ hγ
    have hh := (Finset.mem_filter.mp hγ).2
    obtain ⟨p, hp, hnear⟩ := hgeometry γ v hh.1
    apply Finset.mem_biUnion.mpr
    refine ⟨p, ?_, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hγ).1, hp, hh.2⟩⟩
    simpa [roots, hh.2] using hnear
  by_cases hm : m = 0
  · subst m
    have he : t = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro γ hγ
      have hh := (Finset.mem_filter.mp hγ).2.2
      have hp := mass_pos γ
      omega
    change t.card ≤ _
    rw [he]
    simp
  have hmpos : 1 ≤ m := by omega
  calc
    t.card ≤ (roots.biUnion fiber).card := Finset.card_le_card ht
    _ ≤ ∑ p ∈ roots, (fiber p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ roots, 18 ^ (2 * (m - 1)) :=
      Finset.sum_le_sum fun p _ => rootedCount s p m
    _ = roots.card * 18 ^ (2 * (m - 1)) := by simp
    _ ≤ (3 * (2 * (K * m) + 1) ^ 3) * 18 ^ (2 * (m - 1)) :=
      Nat.mul_le_mul_right _ (nearbyPlaquettes_card_le v (K * m))
    _ ≤ (3 * ((2 * K + 1) * m) ^ 3) * 18 ^ (2 * (m - 1)) := by
      gcongr
      nlinarith
    _ = _ := by ring

end
end TiltedIsing.Impl.Ising.MatchingCylinder
end
