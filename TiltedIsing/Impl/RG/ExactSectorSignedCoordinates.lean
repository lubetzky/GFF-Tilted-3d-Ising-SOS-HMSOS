-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusBipartiteCoordinates

/-! # Signed torus expansion in fixed bipartite coordinates

The finite algebra in eq. (4.8) [`eq:signed-canonical-sum`], before identifying the
coordinate pattern polynomial with the canonical completion.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
noncomputable section
open scoped Classical BigOperators

local instance signedCoordinateSites (n Θ₁ Θ₂ : ℕ+) :
    Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
local instance signedCoordinateMatchings (n Θ₁ Θ₂ : ℕ+) :
    Fintype (HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :=
  honeycombTorusMatchingFintype n Θ₁ Θ₂

/-- The actual torus matrix edge weight in the fixed coordinate orders,
§4.1 [`sec:history-image-law`]. Nonedges are assigned zero. There is no restriction on
the auxiliary weights, and the twists need not be nonsingular. -/
def exactSectorCoordinateKernel (n Θ₁ Θ₂ : ℕ+)
    (ω y : Fin 3 → ℂ)
    (p : Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) ×
      Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂))) : ℂ :=
  if p ∈ (exactSectorBipartiteGraph n Θ₁ Θ₂).edges then
    ω (exactSectorPairOrientation n Θ₁ Θ₂ p) * y (exactSectorPairOrientation n Θ₁ Θ₂ p)
  else 0

/-- A coordinate matching edge retains its original honeycomb orientation. -/
theorem exactSectorMatching_orientation (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (b : Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂))) :
    exactSectorPairOrientation n Θ₁ Θ₂
      (b,(exactSectorMatchingToBipartite n Θ₁ Θ₂ M).1 b) =
        M.orientation (exactSectorCoordinateIndex n Θ₁ Θ₂ b,true) := by
  have he : exactSectorEdgePair n Θ₁ Θ₂ b
      (M.orientation (exactSectorCoordinateIndex n Θ₁ Θ₂ b,true)) =
      (b,(exactSectorMatchingToBipartite n Θ₁ Θ₂ M).1 b) := by
    apply Prod.ext
    · rfl
    · simp only [exactSectorEdgePair,exactSectorMatchingToBipartite_apply]
      rw [← M.orientation_spec]
  rw [← he,exactSectorPairOrientation_edge]

/-- Group a product over black triangles by orientation. This produces
the exponents `N_r(M)` rather than counts on an auxiliary carrier. -/
theorem exactSector_orientationProduct (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (f : Fin 3 → ℂ) :
    (∏ b : Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)),
      f (M.orientation (exactSectorCoordinateIndex n Θ₁ Θ₂ b,true))) =
      ∏ r : Fin 3, f r ^ lozengeCount n Θ₁ Θ₂ M r := by
  have hf : (∏ q : DiagonalTorus n Θ₁ Θ₂, f (M.orientation (q,true))) =
      ∏ r : Fin 3, f r ^ lozengeCount n Θ₁ Θ₂ M r := by
    rw [← Finset.prod_fiberwise' Finset.univ (fun q => M.orientation (q,true)) f]
    apply Finset.prod_congr rfl
    intro r _
    rw [Finset.prod_const]
    congr 1
    simp only [lozengeCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [← hf]
  exact (exactSectorCoordinateIndex n Θ₁ Θ₂).prod_comp
    (fun q : DiagonalTorus n Θ₁ Θ₂ => f (M.orientation (q,true)))

/-- Conjugating both vertex orders leaves the determinant sign unchanged. -/
theorem exactSectorMatching_sign (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    (Equiv.Perm.sign (exactSectorMatchingToBipartite n Θ₁ Θ₂ M).1 : ℂ) =
      (torusMatchingSign n Θ₁ Θ₂ M : ℂ) := by
  have he : (exactSectorMatchingToBipartite n Θ₁ Θ₂ M).1 =
      ((exactSectorCoordinateIndex n Θ₁ Θ₂).trans (torusMatchingPerm M)).trans
        (exactSectorCoordinateIndex n Θ₁ Θ₂).symm := by
    apply Equiv.ext
    intro b
    rfl
  rw [he,Equiv.Perm.sign_trans_trans_symm]
  simp [torusMatchingSign]

/-- The signed matching expansion on the original torus matching
carrier, for arbitrary coordinate pattern coefficients. This is the
finite algebraic bridge for eq. (4.8) [`eq:signed-canonical-sum`]; the canonical coefficient
transport and completion identification are separate steps. -/
theorem exactSector_signedMatchingSum_coordinates (n Θ₁ Θ₂ : ℕ+)
    (c : BipartitePattern (exactSectorBipartiteGraph n Θ₁ Θ₂) → ℂ)
    (ω y : Fin 3 → ℂ)
    (A : Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) ×
      Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) → ℂ) :
    bipartitePatternBerezinIntegral c (exactSectorCoordinateKernel n Θ₁ Θ₂ ω y) A =
      ∑ M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂),
        (torusMatchingSign n Θ₁ Θ₂ M : ℂ) *
          bipartitePatternPolynomial c (exactSectorMatchingToBipartite n Θ₁ Θ₂ M) *
          (∏ r : Fin 3, ω r ^ lozengeCount n Θ₁ Θ₂ M r *
            y r ^ lozengeCount n Θ₁ Θ₂ M r) *
          Complex.exp (bipartiteMatchingSourceSum
            (exactSectorMatchingToBipartite n Θ₁ Θ₂ M) A) := by
  rw [bipartitePatternBerezinIdentity]
  unfold bipartitePatternMatchingSum
  rw [← (exactSectorMatchingEquiv n Θ₁ Θ₂).sum_comp]
  apply Finset.sum_congr rfl
  intro M _
  have hk (b : Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂))) :
      exactSectorCoordinateKernel n Θ₁ Θ₂ ω y
        (b,(exactSectorMatchingToBipartite n Θ₁ Θ₂ M).1 b) =
      ω (M.orientation (exactSectorCoordinateIndex n Θ₁ Θ₂ b,true)) *
        y (M.orientation (exactSectorCoordinateIndex n Θ₁ Θ₂ b,true)) := by
    rw [exactSectorCoordinateKernel,if_pos
      ((exactSectorMatchingToBipartite n Θ₁ Θ₂ M).2 b),exactSectorMatching_orientation]
  change bipartiteMatchingTerm _ _ (exactSectorMatchingToBipartite n Θ₁ Θ₂ M) * _ = _
  unfold bipartiteMatchingTerm
  simp_rw [hk]
  rw [exactSector_orientationProduct n Θ₁ Θ₂ M (fun r => ω r * y r),
    exactSectorMatching_sign]
  simp only [mul_pow]
  change ( _ * _ * _ * bipartitePatternPolynomial c
    (exactSectorMatchingToBipartite n Θ₁ Θ₂ M)) = _
  ring

end
end TiltedIsing.Impl.RG
