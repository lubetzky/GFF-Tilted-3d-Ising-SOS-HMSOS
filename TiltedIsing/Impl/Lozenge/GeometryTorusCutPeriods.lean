-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryTorusCutCoordinates
import Mathlib.Tactic

/-! # Cut phases descend to the period quotient

See the proof of Lemma 5.14 [`lem:torus-entropy-patches`]: changing a covering-plane representative by a period
does not change which side of a translated cut it approaches.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG
noncomputable section

/-- The two period coordinates modulo one form an additive map. -/
def torusCutPhaseHom (B : RGPeriodBasis) : DiagonalPoint →+ TorusCutPhase where
  toFun := torusCutPointPhase B
  map_zero' := by simp [torusCutPointPhase, torusCutCoordinates]
  map_add' x y := by
    apply Prod.ext
    · change ((B.i₁₁*(x.1+y.1)+B.i₁₂*(x.2+y.2):ℝ):UnitAddCircle) =
        ((B.i₁₁*x.1+B.i₁₂*x.2:ℝ):UnitAddCircle) +
          ((B.i₁₁*y.1+B.i₁₂*y.2:ℝ):UnitAddCircle)
      rw [← QuotientAddGroup.mk_add]
      congr 1
      ring
    · change ((B.i₂₁*(x.1+y.1)+B.i₂₂*(x.2+y.2):ℝ):UnitAddCircle) =
        ((B.i₂₁*x.1+B.i₂₂*x.2:ℝ):UnitAddCircle) +
          ((B.i₂₁*y.1+B.i₂₂*y.2:ℝ):UnitAddCircle)
      rw [← QuotientAddGroup.mk_add]
      congr 1
      ring

/-- Both integer period generators vanish in circular period coordinates. -/
theorem torusCutPhase_period (B : RGPeriodBasis) (p : HexCoord)
    (hp : p ∈ rgPeriodLattice B) : torusCutPhaseHom B (realHex p) = 0 := by
  have hker : rgPeriodLattice B ≤ ((torusCutPhaseHom B).comp realHexHom).ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · change torusCutPointPhase B (realHex (B.a,B.c)) = 0
      apply Prod.ext
      · change ((B.i₁₁*(B.a:ℝ)+B.i₁₂*(B.c:ℝ):ℝ):UnitAddCircle) = 0
        rw [B.right₁₁]
        exact AddCircle.coe_period 1
      · change ((B.i₂₁*(B.a:ℝ)+B.i₂₂*(B.c:ℝ):ℝ):UnitAddCircle) = 0
        rw [B.right₂₁]
        rfl
    · change torusCutPointPhase B (realHex (B.b,B.d)) = 0
      apply Prod.ext
      · change ((B.i₁₁*(B.b:ℝ)+B.i₁₂*(B.d:ℝ):ℝ):UnitAddCircle) = 0
        rw [B.right₁₂]
        rfl
      · change ((B.i₂₁*(B.b:ℝ)+B.i₂₂*(B.d:ℝ):ℝ):UnitAddCircle) = 0
        rw [B.right₂₂]
        exact AddCircle.coe_period 1
  exact hker hp

/-- Phase is unchanged on translating by a lattice period. -/
theorem torusCutPointPhase_add_period (B : RGPeriodBasis) (p : HexCoord)
    (hp : p ∈ rgPeriodLattice B) (x : DiagonalPoint) :
    torusCutPointPhase B (x + realHex p) = torusCutPointPhase B x := by
  change torusCutPhaseHom B (x + realHex p) = torusCutPhaseHom B x
  rw [map_add, torusCutPhase_period B p hp, add_zero]

/-- Boundary-layer membership is invariant under period translation. -/
theorem torusCutBoundaryLayer_add_period (B : RGPeriodBasis) (p : HexCoord)
    (hp : p ∈ rgPeriodLattice B) (x : DiagonalPoint) (τ : TorusCutPhase) (L : ℝ) :
    x + realHex p ∈ torusCutBoundaryLayer B τ L ↔
      x ∈ torusCutBoundaryLayer B τ L := by
  have htranslate (q : HexCoord) (hq : q ∈ rgPeriodLattice B)
      (x : DiagonalPoint) (hx : x ∈ torusCutBoundaryLayer B τ L) :
      x + realHex q ∈ torusCutBoundaryLayer B τ L := by
    obtain ⟨y,hy,hxy⟩ := hx
    refine ⟨y + realHex q, ?_, ?_⟩
    · simpa only [torusCutBoundary, Set.mem_setOf_eq,
        torusCutPointPhase_add_period B q hq] using hy
    · simpa [periodDistance, triangularDistanceSq] using hxy
  constructor
  · intro hx
    have ht := htranslate (-p) ((rgPeriodLattice B).neg_mem hp) (x+realHex p) hx
    have he : (x + realHex p) + realHex (-p) = x := by
      ext <;> simp [realHex, add_assoc]
    rw [he] at ht
    exact ht
  · exact htranslate p hp x

end
end TiltedIsing.Impl.Lozenge
