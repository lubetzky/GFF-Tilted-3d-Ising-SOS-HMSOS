-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferStatement
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeVolumeIdentity

/-! # The prescribed physical coordinate equivalence

§6.1 [`sec:quantitative-coordinate-change`]. Positive third orientation density makes the
source matrix I-eαᵀ invertible; no coordinate-map hypothesis is needed.
-/
@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge
noncomputable section

/-- The source coordinate matrix acting on ordinary two-coordinate vectors. -/
def hmsosPhysicalCoordinateLinear (ρ : Fin 3 → ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x i := x i-(ρ 0*x 0+ρ 1*x 1)
  map_add' x y := by ext i; simp only [Pi.add_apply]; ring
  map_smul' a x := by ext i; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

/-- Explicit inverse; its denominator is the positive horizontal-face density. -/
def hmsosPhysicalCoordinateInverse (ρ : Fin 3 → ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun y i := y i+(ρ 0*y 0+ρ 1*y 1)/ρ 2
  map_add' x y := by ext i; simp only [Pi.add_apply]; ring
  map_smul' a x := by ext i; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

/-- The coordinate map of the source is an equivalence on Euclidean space. -/
def hmsosPhysicalCoordinateEquiv (L : StationaryErgodicLozengeLaw) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let ρ := lozengeOrientationDensity L
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.ofLinear
    (hmsosPhysicalCoordinateLinear ρ) (hmsosPhysicalCoordinateInverse ρ)
    (by
      apply LinearMap.ext
      intro x
      funext i
      have hs := lozengeOrientationDensity_sum L
      have hz : lozengeOrientationDensity L 2 ≠ 0 := (L.density_positive 2).ne'
      change x i+ (ρ 0*x 0+ρ 1*x 1)/ρ 2-
        (ρ 0*(x 0+(ρ 0*x 0+ρ 1*x 1)/ρ 2)+ρ 1*(x 1+(ρ 0*x 0+ρ 1*x 1)/ρ 2)) = x i
      dsimp only [ρ] at *
      have hs' : lozengeOrientationDensity L 2 =
          1-lozengeOrientationDensity L 0-lozengeOrientationDensity L 1 := by linarith
      field_simp [hz]
      rw [hs']
      ring)
    (by
      apply LinearMap.ext
      intro x
      funext i
      have hs := lozengeOrientationDensity_sum L
      have hz : lozengeOrientationDensity L 2 ≠ 0 := (L.density_positive 2).ne'
      change x i-(ρ 0*x 0+ρ 1*x 1)+
        (ρ 0*(x 0-(ρ 0*x 0+ρ 1*x 1))+ρ 1*(x 1-(ρ 0*x 0+ρ 1*x 1)))/ρ 2 = x i
      dsimp only [ρ] at *
      have hs' : lozengeOrientationDensity L 2 =
          1-lozengeOrientationDensity L 0-lozengeOrientationDensity L 1 := by linarith
      field_simp [hz]
      rw [hs']
      ring)
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
    (e.trans (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm)

theorem hmsosPhysicalCoordinateEquiv_formula (L : StationaryErgodicLozengeLaw) :
    HmsosPhysicalCoordinateMap L (hmsosPhysicalCoordinateEquiv L) := by
  intro x i
  rfl

end
end TiltedIsing.Impl.Transfer
end

/-!
## Continuation statements

The declarations below are construction results or conditional helpers.
They do not register an unconditional source theorem. The source locations
and mathematical objects are specified in this provider's module docstring
and declaration docstrings. Verbatim Lean statements follow.

* Object hypotheses: the explicitly named reference, full fiber/family,
 measure, or matching arguments have their source carrier meanings.
* Dependency hypotheses: exactly the named source statement Props, or
 the displayed hypotheses of the construction helper; no construction
 helper is substituted for an unconditional source node.
* Quantifiers: every parameter preceding the colon is universal; all
 existential witnesses and their scope appear after the colon.
* Conclusions: the displayed type is the entire claimed construction
 result, including both observation branches where applicable.

### `hmsosPhysicalCoordinateEquiv_formula`

```lean
theorem hmsosPhysicalCoordinateEquiv_formula (L: StationaryErgodicLozengeLaw):
 HmsosPhysicalCoordinateMap L (hmsosPhysicalCoordinateEquiv L)
```

-/
