-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusMatchingTranslation
public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistorySector

/-! # Anchored lifts of the translated auxiliary torus reference -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

variable {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (t : HexCoord)
variable (M : HoneycombTorusMatching (diagonalLattice n a b))
local notation "Λ" => diagonalLattice n a b
local notation "S" => interfaceMatchingSectorOf n a b hn M
local notation "N" => auxiliaryLiftFirstTranslateTorusMatching t M
local notation "S₁" => interfaceMatchingSectorOf n a b hn N
local notation "k" => -sortingTranslation t

private theorem translatedPlaneMatching_val (p : HexVertex) :
    (S₁).planeMatching.val p = (S).planeMatching.val (translateHex k p) := by
  change (N).orientation (quotientHex Λ p) =
    M.orientation (quotientHex Λ (translateHex k p))
  have hv : auxiliaryLiftFirstTorusVertexTranslation t (quotientHex Λ (translateHex k p)) =
      quotientHex Λ p := by
    change canonicalVertexTranslation n a b t (quotientHex Λ (translateHex k p)) = _
    rw [← canonicalVertexTranslation_mk]
    simp [translateHex, add_assoc]
  rw [← hv, auxiliaryLiftFirstTranslateTorusMatching_orientation hn]

private theorem translatedMatchingHeight (p : HexCoord) :
    matchingHeight (S₁).planeMatching p =
      matchingHeight (S).planeMatching (p + k) - matchingHeight (S).planeMatching k := by
  let f : HexCoord → ℤ := fun q =>
    matchingHeight (S).planeMatching (q + k) - matchingHeight (S).planeMatching k
  have east (q : HexCoord) :
      matchingEastStep (S₁).planeMatching q = matchingEastStep (S).planeMatching (q + k) := by
    unfold matchingEastStep
    rw [translatedPlaneMatching_val hn t M]
    rfl
  have north (q : HexCoord) :
      matchingNorthStep (S₁).planeMatching q = matchingNorthStep (S).planeMatching (q + k) := by
    unfold matchingNorthStep
    rw [translatedPlaneMatching_val hn t M]
    rfl
  have he (q : HexCoord) : f (q + (1, 0)) = f q + matchingEastStep (S₁).planeMatching q := by
    dsimp only [f]
    rw [add_right_comm q (1, 0) k, matchingHeight_east, east]
    ring
  have hn' (q : HexCoord) : f (q + (0, 1)) = f q + matchingNorthStep (S₁).planeMatching q := by
    dsimp only [f]
    rw [add_right_comm q (0, 1) k, matchingHeight_north, north]
    ring
  have h := matchingHeight_unique (S₁).planeMatching f he hn' p
  have hzero : f 0 = 0 := by simp [f]
  rwa [hzero, add_zero, eq_comm] at h

-- Statement (§3.3.5 [`sec:interface-perturbations`]; Definition 4.3 [`def:rg-admissible`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- Translating the quotient matching translates its actual normalized
-- stepped reference by one anchored cube vector and preserves its deck map.
theorem auxiliaryLiftFirst_torusReference_translate :
    ∃ u : Cube, diagProj u = k ∧
      (∀ c, auxiliaryReference S₁ c = auxiliaryReference S (c + u)) ∧
      auxiliaryPeriodMap S₁ = auxiliaryPeriodMap S := by
  let h := matchingHeight (S).planeMatching k
  let u := matchingCube k h
  have hproj : diagProj u = k := by ext <;> simp [u, matchingCube, diagProj]
  refine ⟨u, hproj, ?_, ?_⟩
  · intro c
    change decide (c.2.2 ≤ matchingHeight (S₁).planeMatching (diagProj c)) =
      decide ((c + u).2.2 ≤ matchingHeight (S).planeMatching (diagProj (c + u)))
    have ha : diagProj (c + u) = diagProj c + k := by
      rw [← hproj]
      ext <;> simp [diagProj] <;> ring
    rw [translatedMatchingHeight hn t M, ha]
    apply Bool.decide_congr
    change c.2.2 ≤ matchingHeight (S).planeMatching (diagProj c + k) - h ↔
      c.2.2 + h ≤ matchingHeight (S).planeMatching (diagProj c + k)
    omega
  · apply AddMonoidHom.ext
    intro l
    have hl := translatedMatchingHeight hn t M l.val
    have hp := matchingHeight_translate (S).planeMatching l.val
      (show l.val ∈ Λ from l.property) k
    rw [add_comm l.val k, hp] at hl
    have hele : matchingHeight (S₁).planeMatching l.val = matchingHeight (S).planeMatching l.val := by
      omega
    change matchingCube l.val (matchingHeight (S₁).planeMatching l.val) =
      matchingCube l.val (matchingHeight (S).planeMatching l.val)
    rw [hele]

include hn in
/-- The active and frozen tests of every sorting stage are preserved. -/
theorem auxiliaryLiftFirst_lozengeCount_translate (i : Fin 3) :
    lozengeCount n a b N i = lozengeCount n a b M i := by
  let E : DiagonalTorus n a b ≃ DiagonalTorus n a b :=
    Equiv.addRight (QuotientAddGroup.mk (sortingTranslation t))
  have read (p : DiagonalTorus n a b) :
      (N).orientation (E p, true) = M.orientation (p, true) :=
    auxiliaryLiftFirstTranslateTorusMatching_orientation hn t M (p, true)
  exact (Nat.card_congr (E.subtypeEquiv (fun p => by rw [read]))).symm

end
end TiltedIsing.Impl.RG
