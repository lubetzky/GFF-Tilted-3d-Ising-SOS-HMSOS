-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.HistoryContactCarrier
public import TiltedIsing.Impl.Interface.ProjectionQuotientTriangles

/-! # Contact mark footprints on the actual physical quotient -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {C₀ : ℕ} {n Θ₁ Θ₂ : ℕ+} (U : InterfacePerturbation C₀)
  (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
  (hM : M ∈ gammaCompatible n Θ₁ Θ₂)

local notation "World" => interfacePhysicalContactWorld U hn M
local notation "Triangle" => QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)

/-- Project every plaquette of a contact carrier to its two incident quotient triangles.
This uses the physical-sector identification of the auxiliary cylinder. -/
def interfacePerturbedMarkTriangles (X : U.family.Label World) : Finset Triangle :=
  (U.family.carrier World X).biUnion fun p =>
    interfaceQuotientPlaquetteTriangles ((interfacePhysicalPlaquetteEquiv U hn M hM).symm p)

/-- There are at most twice as many elementary triangles in a mark footprint as
there are carrier plaquettes, even if the mark wraps around a period. -/
theorem interfacePerturbedMarkTriangles_card_le (X : U.family.Label World) :
    (interfacePerturbedMarkTriangles U hn M hM X).card ≤ 2 * C₀ * U.family.mass World X := by
  unfold interfacePerturbedMarkTriangles
  calc
    _ ≤ ∑ p ∈ U.family.carrier World X,
        (interfaceQuotientPlaquetteTriangles ((interfacePhysicalPlaquetteEquiv U hn M hM).symm p)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ U.family.carrier World X, 2 :=
      Finset.sum_le_sum fun p _ =>
        (interfaceQuotientPlaquetteTriangles_card
          ((interfacePhysicalPlaquetteEquiv U hn M hM).symm p)).le
    _ = 2 * (U.family.carrier World X).card := by simp [Nat.mul_comm]
    _ ≤ _ := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 (U.family.carrier_size_le World X)

/-- A retained mark in the radius-restricted kernel has its entire projected
carrier in the window. This predicate imposes no cutoff on transition heights. -/
def interfacePerturbedRetainContactInWindow (W : Finset Triangle)
    (X : U.family.Label World) : Prop :=
  interfacePerturbedMarkTriangles U hn M hM X ⊆ W

/-- A changed plaquette touched by the mark supplies a common triangle whenever
the expanded group footprint contains the projected plaquette. -/
theorem interfacePerturbedMarkTriangles_overlap_of_changedPlaquette
    (X : U.family.Label World) (P : Finset Triangle)
    (p : U.family.Plaquette World) (hp : p ∈ U.family.carrier World X)
    (hP : interfaceQuotientPlaquetteTriangles ((interfacePhysicalPlaquetteEquiv U hn M hM).symm p) ⊆ P) :
    ((P : Set Triangle) ∩ (interfacePerturbedMarkTriangles U hn M hM X : Set Triangle)).Nonempty := by
  let T := interfaceQuotientPlaquetteTriangles ((interfacePhysicalPlaquetteEquiv U hn M hM).symm p)
  have hT : T.Nonempty := by
    apply Finset.card_pos.mp
    rw [show T.card = 2 from interfaceQuotientPlaquetteTriangles_card _]
    decide
  obtain ⟨x, hx⟩ := hT
  exact ⟨x, hP hx, Finset.mem_biUnion.mpr ⟨p, hp, hx⟩⟩

end
end TiltedIsing.Impl.Interface
