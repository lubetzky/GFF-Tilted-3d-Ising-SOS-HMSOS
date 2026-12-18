-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusGraph
public import TiltedIsing.Impl.Lozenge.TorusMatching
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# The number of triangles and lozenges in a period cell

The diagonal period index is `N₀ = n(n+Θ₁+Θ₂)` from Proposition 3.8 [`prop:periodic-fiber`]; §3.3.5 [`sec:interface-perturbations`]. Counts here are on the quotient, not a cut-open lift (§3.1.3 [`sec:periodic-hmsos`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- The physical period parameterization has unique coefficients. -/
theorem physicalPeriods_injective (n Θ₁ Θ₂ : ℕ+) :
    Function.Injective (physicalPeriods n Θ₁ Θ₂) := by
  intro a b h
  have hn : ((n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
  have h₁ : a.1 * (n : ℕ) = b.1 * (n : ℕ) := congrArg Prod.fst h
  have h₂ : a.2 * (n : ℕ) = b.2 * (n : ℕ) := congrArg (fun v => v.2.1) h
  exact Prod.ext (mul_right_cancel₀ hn h₁) (mul_right_cancel₀ hn h₂)

/-- The diagonal period parameterization also has unique coefficients. -/
theorem diagonalPeriods_injective (n Θ₁ Θ₂ : ℕ+) :
    Function.Injective (diagonalPeriods n Θ₁ Θ₂) := by
  intro a b h
  apply physicalPeriods_injective n Θ₁ Θ₂
  apply diagonalProjection_injOn n Θ₁ Θ₂
    (show physicalPeriods n Θ₁ Θ₂ a ∈ physicalLattice n Θ₁ Θ₂ from ⟨a, rfl⟩)
    (show physicalPeriods n Θ₁ Θ₂ b ∈ physicalLattice n Θ₁ Θ₂ from ⟨b, rfl⟩)
  exact h

/-- The diagonal lattice basis is the pair of projected physical generators. -/
noncomputable def diagonalLatticeBasis (n Θ₁ Θ₂ : ℕ+) :
    Module.Basis (Fin 2) ℤ (diagonalLattice n Θ₁ Θ₂) :=
  (Module.Basis.finTwoProd ℤ).map
    (AddMonoidHom.ofInjective (diagonalPeriods_injective n Θ₁ Θ₂)).toIntLinearEquiv

/-- Coordinates of a diagonal lattice basis vector. -/
theorem diagonalLatticeBasis_coe (n Θ₁ Θ₂ : ℕ+) (i : Fin 2) :
    (diagonalLatticeBasis n Θ₁ Θ₂ i : HexCoord) =
      diagonalPeriods n Θ₁ Θ₂ (Module.Basis.finTwoProd ℤ i) := by
  rw [diagonalLatticeBasis, Module.Basis.map_apply]
  rfl

/-- The number of lozenges in any sector, Proposition 3.8 [`prop:periodic-fiber`]; §3.3.7 [`sec:interface-perturbed-positive-completion`]. -/
def torusArea (n Θ₁ Θ₂ : ℕ+) : ℕ := (n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ))

/-- The determinant of the diagonal generators equals the prescribed period area. -/
theorem diagonalLatticeBasis_det (n Θ₁ Θ₂ : ℕ+) :
    (Module.Basis.finTwoProd ℤ).det (fun i =>
      ((diagonalLatticeBasis n Θ₁ Θ₂ i : diagonalLattice n Θ₁ Θ₂) : HexCoord)) =
        (torusArea n Θ₁ Θ₂ : ℤ) := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  change (diagonalLatticeBasis n Θ₁ Θ₂ 0 : HexCoord).1 *
      (diagonalLatticeBasis n Θ₁ Θ₂ 1 : HexCoord).2 -
      (diagonalLatticeBasis n Θ₁ Θ₂ 1 : HexCoord).1 *
      (diagonalLatticeBasis n Θ₁ Θ₂ 0 : HexCoord).2 = _
  rw [diagonalLatticeBasis_coe, diagonalLatticeBasis_coe,
    Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
  simp [diagonalPeriods_apply, torusArea]
  <;> ring

/-- The diagonal torus has exactly `N₀` coordinate sites, §3.3.7 [`sec:interface-perturbed-positive-completion`]. -/
theorem diagonalTorus_card (n Θ₁ Θ₂ : ℕ+) :
    Nat.card (DiagonalTorus n Θ₁ Θ₂) = torusArea n Θ₁ Θ₂ := by
  have h := AddSubgroup.index_eq_natAbs_det (Module.Basis.finTwoProd ℤ)
    (diagonalLattice n Θ₁ Θ₂) (diagonalLatticeBasis n Θ₁ Θ₂)
  rw [diagonalLatticeBasis_det] at h
  simpa only [AddSubgroup.index_eq_card, Int.natAbs_natCast] using h

instance diagonalTorusFinite (n Θ₁ Θ₂ : ℕ+) : Finite (DiagonalTorus n Θ₁ Θ₂) := by
  apply Nat.finite_of_card_ne_zero
  rw [diagonalTorus_card, torusArea]
  have hn := n.pos
  have ht := Θ₁.pos
  have hu := Θ₂.pos
  positivity

/-- The number `Nᵢ(M)` of quotient lozenges of orientation `i`, §3.3.5 [`sec:interface-perturbations`].
Every lozenge is counted once, at its black triangle. Local injectivity makes
its orientation independent of any lift or choice of neighbor index. -/
noncomputable def lozengeCount (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (i : Fin 3) : ℕ :=
  Nat.card {p : DiagonalTorus n Θ₁ Θ₂ // M.orientation (p, true) = i}

/-- All matching sectors have `N₀` lozenges, §3.3.5 [`sec:interface-perturbations`]. -/
theorem lozengeCount_sum (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    ∑ i : Fin 3, lozengeCount n Θ₁ Θ₂ M i = torusArea n Θ₁ Θ₂ := by
  classical
  letI := Fintype.ofFinite (DiagonalTorus n Θ₁ Θ₂)
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv
    (fun p : DiagonalTorus n Θ₁ Θ₂ => M.orientation (p, true)))
  rw [Nat.card_sigma] at h
  exact h.trans (diagonalTorus_card n Θ₁ Θ₂)

end TiltedIsing.Impl.Lozenge

end
