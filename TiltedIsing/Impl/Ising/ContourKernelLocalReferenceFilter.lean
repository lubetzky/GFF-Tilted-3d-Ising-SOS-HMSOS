-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelFullLatticeLocalLimit
public import TiltedIsing.Impl.Ising.ContourKernelLocalContourLift

import Mathlib.Tactic

/-! # The fixed-reference filter on a retained local carrier

On a contour confined to the enlarged radius-`r` window, reference compatibility can be checked
on the retained radius-`r+1` bonds. This identifies the local filter used by the lift with
the source's unrestricted fixed-reference compatibility condition
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

open TiltedIsing.Impl.Tetris

namespace TiltedIsing.Impl.Ising

theorem localityDistance_triangle {x y z : Cube} {r s : ℕ}
    (hxy : planarDistanceWithin x y r) (hyz : planarDistanceWithin y z s) :
    planarDistanceWithin x z (r + s) := by
  rcases hxy with ⟨hxy₁, hxy₂, hxy₃⟩
  rcases hyz with ⟨hyz₁, hyz₂, hyz₃⟩
  refine ⟨?_, ?_, ?_⟩
  · have heq : x.1 - z.1 = (x.1 - y.1) + (y.1 - z.1) := by ring
    rw [heq]
    calc
      |x.1 - y.1 + (y.1 - z.1)| ≤ |x.1 - y.1| + |y.1 - z.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hxy₁ hyz₁
      _ = ((r + s : ℕ) : ℤ) := by simp
  · have heq : x.2.1 - z.2.1 = (x.2.1 - y.2.1) + (y.2.1 - z.2.1) := by ring
    rw [heq]
    calc
      |x.2.1 - y.2.1 + (y.2.1 - z.2.1)| ≤
          |x.2.1 - y.2.1| + |y.2.1 - z.2.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hxy₂ hyz₂
      _ = ((r + s : ℕ) : ℤ) := by simp
  · have heq : x.2.2 - z.2.2 = (x.2.2 - y.2.2) + (y.2.2 - z.2.2) := by ring
    rw [heq]
    calc
      |x.2.2 - y.2.2 + (y.2.2 - z.2.2)| ≤
          |x.2.2 - y.2.2| + |y.2.2 - z.2.2| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hxy₃ hyz₃
      _ = ((r + s : ℕ) : ℤ) := by simp

private theorem bondEndpoints_near_adjacent_local {p q : Bond}
    (h : p = q ∨ TiltedIsing.PlaquetteAdj p q) :
    planarDistanceWithin p.1 q.1 1 ∧
      planarDistanceWithin p.1 (q.1 + TiltedIsing.unitVec q.2) 1 := by
  rcases h with rfl | hadj
  · rcases p with ⟨x, i⟩
    fin_cases i <;> norm_num [planarDistanceWithin, TiltedIsing.unitVec]
  · obtain ⟨hne, c, i, j, hij, hp, hq⟩ := hadj
    rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq
    all_goals subst p q
    all_goals fin_cases i <;> fin_cases j <;>
      simp_all [planarDistanceWithin, TiltedIsing.unitVec] <;> omega

/-- For a contour whose enlarged set is in the radius-`r` window, the local reference filter
on `D` is exactly source compatibility whenever `D` retains the radius-`r+1` neighborhood. -/
theorem planarContourCompatibleWithLocalReference_iff_fullLattice
    (D : Finset Cube) (reference : Cube → Bool) (γ : PlanarContour)
    (A : Finset Cube) (r : ℕ)
    (hnear : planarContourAllowedNear A r γ)
    (hretained : ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D) :
    planarContourCompatibleWithLocalReference D reference γ ↔
      fullLatticeContourCompatibleWithReference reference γ := by
  unfold planarContourCompatibleWithLocalReference fullLatticeContourCompatibleWithReference
  constructor
  · intro hlocal hbad
    apply hlocal
    obtain ⟨p, hp, q, hq, htouch⟩ := hbad
    have hpRegion : p.1 ∈ planarContourRegion γ := Or.inr ⟨p, hp, rfl⟩
    have hpHat : p.1 ∈ planarContourHat γ := ⟨p.1, hpRegion, by
      simp [planarDistanceWithin]⟩
    obtain ⟨v, hvA, hpv⟩ := hnear hpHat
    have hends := bondEndpoints_near_adjacent_local htouch
    have hqbase : q.1 ∈ planarCubeNeighborhood A (r + 1) :=
      ⟨v, hvA, localityDistance_triangle hpv hends.1⟩
    have hqhead : q.1 + TiltedIsing.unitVec q.2 ∈
        planarCubeNeighborhood A (r + 1) :=
      ⟨v, hvA, localityDistance_triangle hpv hends.2⟩
    have hqD : q ∈ matchingCylinderLocalBondSet D :=
      (mem_matchingCylinderLocalBondSet_iff D q).2
        ⟨hretained q.1 hqbase, hretained _ hqhead⟩
    exact ⟨p, hp, q, hqD, hq, htouch⟩
  · intro hglobal hbad
    apply hglobal
    obtain ⟨p, hp, q, hqD, hq, htouch⟩ := hbad
    exact ⟨p, hp, q, hq, htouch⟩

/-- The planar source-local carrier with its global fixed-reference filter. -/
abbrev PlanarSourceFixedReferenceLocalContourCarrier
    (reference : Cube → Bool) (A : Finset Cube) (r : ℕ) :=
  {γ : PlanarContour // planarContourAllowedNear A r γ ∧
    fullLatticeContourCompatibleWithReference reference γ}

/-- The same source-local carrier represented inside the retained local contour carrier. -/
abbrev PlanarRetainedFixedReferenceLocalContourCarrier
    (D : Finset Cube) (reference : Cube → Bool) (A : Finset Cube) (r : ℕ) :=
  {γ : PlanarLocalContourCarrier D // planarContourAllowedNear A r γ.1 ∧
    planarContourCompatibleWithLocalReference D reference γ.1}

/-- The radius-`r+1` retained local carrier has exactly the source planar fixed-reference
restricted gas carrier after the enlarged-neighborhood condition is imposed. -/
noncomputable def planarSourceFixedReferenceLocalContourCarrierEquiv
    (D : Finset Cube) (reference : Cube → Bool) (A : Finset Cube) (r : ℕ)
    (hretained : ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D) :
    PlanarSourceFixedReferenceLocalContourCarrier reference A r ≃
      PlanarRetainedFixedReferenceLocalContourCarrier D reference A r := by
  classical
  refine
    { toFun := fun γ => by
        refine ⟨⟨γ.1, ?_⟩, γ.2.1, ?_⟩
        · intro x hx
          have hxNear : x ∈ planarCubeNeighborhood A r := γ.2.1
            ⟨x, Or.inl hx, by simp [planarDistanceWithin]⟩
          have hxWide : x ∈ planarCubeNeighborhood A (r + 1) := by
            obtain ⟨v, hvA, hvx⟩ := hxNear
            exact ⟨v, hvA, planarDistanceWithin_mono hvx (by omega)⟩
          refine ⟨hretained x hxWide, ?_⟩
          intro i
          have hplus : planarDistanceWithin x (x + TiltedIsing.unitVec i) 1 := by
            fin_cases i <;> norm_num [planarDistanceWithin, TiltedIsing.unitVec]
          have hminus : planarDistanceWithin x (x - TiltedIsing.unitVec i) 1 := by
            fin_cases i <;> norm_num [planarDistanceWithin, TiltedIsing.unitVec]
          obtain ⟨v, hvA, hvx⟩ := hxNear
          constructor
          · apply hretained _
            exact ⟨v, hvA, localityDistance_triangle hvx hplus⟩
          · apply hretained _
            exact ⟨v, hvA, localityDistance_triangle hvx hminus⟩
        · exact (planarContourCompatibleWithLocalReference_iff_fullLattice
            D reference γ.1 A r γ.2.1 hretained).mpr γ.2.2
      invFun := fun γ => ⟨γ.1.1, γ.2.1,
        (planarContourCompatibleWithLocalReference_iff_fullLattice
          D reference γ.1.1 A r γ.2.1 hretained).mp γ.2.2⟩
      left_inv := by intro γ; rfl
      right_inv := by intro γ; apply Subtype.ext; rfl }

theorem planarSourceFixedReferenceLocalContourCarrierEquiv_apply_val
    (D : Finset Cube) (reference : Cube → Bool) (A : Finset Cube) (r : ℕ)
    (hretained : ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D)
    (γ : PlanarSourceFixedReferenceLocalContourCarrier reference A r) :
    (planarSourceFixedReferenceLocalContourCarrierEquiv D reference A r hretained γ).1.1 =
      γ.1 := rfl

/- Statement — `planarContourCompatibleWithLocalReference_iff_fullLattice`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem planarContourCompatibleWithLocalReference_iff_fullLattice
    (D : Finset Cube) (reference : Cube → Bool) (γ : PlanarContour)
    (A : Finset Cube) (r : ℕ)
    (hnear : planarContourAllowedNear A r γ)
    (hretained : ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D) :
    planarContourCompatibleWithLocalReference D reference γ ↔
      fullLatticeContourCompatibleWithReference reference γ
```

- `reference` is the source's fixed reference spin field.
- `hnear` is the source's enlarged-contour restriction to the common radius-`r` neighborhood.
- `hretained` ensures every bond touching the contour boundary is represented in the local
  carrier's radius-`r+1` retained region.
- The equivalence identifies the local finite-carrier compatibility test with source
  fixed-reference compatibility. -/

end TiltedIsing.Impl.Ising
end

