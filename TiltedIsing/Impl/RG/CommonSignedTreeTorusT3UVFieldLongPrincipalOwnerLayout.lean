-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalInversePrices
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionSlottedIdentity
import Mathlib.Tactic

/-! # Owner coordinates of the physical principal site matrix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer PhysicalT3Successor
open scoped Classical Matrix

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- A cofinal patch contains both colour vertices of every quotient owner. -/
theorem uvSection_eventually_owner_mem {T : RGTorusShape} (o : X[T] → HexCoord) :
    ∀ᶠ t in SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)),
      ∀ q : X[T], ∀ c : Bool, (o q, c) ∈ t.2 := by
  let P : Finset HexVertex := Finset.univ.image (fun u : X[T] × Bool => (o u.1, u.2))
  have h : ∀ᶠ t in SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)),
      P ⊆ t.2 := (eventually_ge_atTop P).prod_inr atTop
  exact h.mono fun t ht q c => ht (Finset.mem_image.mpr ⟨(q,c), Finset.mem_univ _, rfl⟩)

/-- The matched site matrix depends on the layout only through the positions of the
white and black representatives. A single injective coordinate table can therefore
price a physical layout that uses separate indices for the two colours. -/
theorem uvPrincipalMatchedSiteCovariance_eq_of_ownerCoordinates
    {T : RGTorusShape} (y : Fin 3 → ℂ) (o : X[T] → HexCoord)
    {n n' m : ℕ} {V : Finset Pt} (ix : Fin m ≃ JetLeg × V) (p : Fin 2 → ℝ × ℝ)
    (x : Fin n → Pt) (x' : Fin n' → Pt) (loc : HexVertex → Fin n)
    (loc' : HexVertex → Fin n') (h : ∀ q : X[T], ∀ c : Bool,
      x (loc (o q, c)) = x' (loc' (o q, c)))
    (fast L R : Pt → ℂ) (K : Matrix (Fin m) (Fin m) ℂ) :
    let A := Matrix.of fun i j => fast (x i - x j) +
      ∑ a, ∑ b, vacuumPlanarSpatial_sectionLiftWeights V ix p 0
        (fun u v => L (x u - v.val)) i a * K a b *
        vacuumPlanarSpatial_sectionLiftWeights V ix p 1 (fun u v => R (v.val - x u)) j b
    let A' := Matrix.of fun i j => fast (x' i - x' j) +
      ∑ a, ∑ b, vacuumPlanarSpatial_sectionLiftWeights V ix p 0
        (fun u v => L (x' u - v.val)) i a * K a b *
        vacuumPlanarSpatial_sectionLiftWeights V ix p 1 (fun u v => R (v.val - x' u)) j b
    physicalT3MatchedSiteCovariance y o loc A = physicalT3MatchedSiteCovariance y o loc' A' := by
  intro A A'
  ext i j
  have hw := h (rgBerezinCoordinateIndex T i) false
  have hb := h (rgBerezinCoordinateIndex T j) true
  simp only [physicalT3MatchedSiteCovariance, A, A', Matrix.of_apply,
    vacuumPlanarSpatial_sectionLiftWeights, whiteVertex, blackVertex, hw, hb]

end TiltedIsing.Impl.RG.Packet3
