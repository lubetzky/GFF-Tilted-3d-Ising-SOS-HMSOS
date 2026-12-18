-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityRows
public import TiltedIsing.Impl.RG.PeriodicLocalityClosure

/-! # Projected tubes are independent of the wall's period lift

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Translating by a physical period transports complete
reference plaquettes, geometric open cores, and their tiling closures.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A physical period transports each actual reference tile without
changing its quotient tile. -/
theorem periodicReference_tile_period {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (p : HexCoord)
    (e : HexVertex × HexVertex) (he : e ∈ surfacePlaquetteImage φ.spin) :
    translatedEdge (diagonalPeriods n Θ₁ Θ₂ p) e ∈ surfacePlaquetteImage φ.spin ∧
      projectPeriodicTile n Θ₁ Θ₂ (translatedEdge (diagonalPeriods n Θ₁ Θ₂ p) e) =
        projectPeriodicTile n Θ₁ Θ₂ e := by
  obtain ⟨q, rfl⟩ := he
  let γ := physicalPeriods n Θ₁ Θ₂ p
  have hγ : γ ∈ physicalLattice n Θ₁ Θ₂ := ⟨p, rfl⟩
  let q' := φ.translateFace γ hγ q
  have heq : surfacePlaquetteEdge φ.spin q' =
      translatedEdge (diagonalPeriods n Θ₁ Θ₂ p) (surfacePlaquetteEdge φ.spin q) := by
    change plaquetteEdge (q.val.1 + γ) q.val.2 = _
    rw [plaquetteEdge_translate]
    rfl
  refine ⟨heq ▸ ⟨q', rfl⟩, ?_⟩
  rw [← heq]
  apply (φ.projectFace_eq_iff q' q).mpr
  exact ⟨γ, hγ, rfl, rfl⟩

private theorem projectedTube_subset_period {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (p : HexCoord)
    (J : StraightRow) (R : ℝ) :
    projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) J R ⊆
      projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin)
        (translatedRow (diagonalPeriods n Θ₁ Θ₂ p) J) R := by
  rintro t ⟨e, he, rfl⟩
  obtain ⟨heφ, x, hxe, hxA⟩ :=
    (mem_tilingClosure_open_iff _ (rowBallUnion_isOpen J R) e).mp he
  let δ := diagonalPeriods n Θ₁ Θ₂ p
  have htrans := periodicReference_tile_period φ p e heφ
  refine ⟨translatedEdge δ e, ?_, htrans.2⟩
  apply (mem_tilingClosure_open_iff _ (rowBallUnion_isOpen _ _) _).mpr
  exact ⟨htrans.1, x + realHex δ,
    (lozengeRegion_translate_mem δ e x).mpr hxe,
    (rowBallUnion_translate_mem δ J R x).mpr hxA⟩

/-- A wall's projected tube does not depend on its chosen physical-period
lift, even if its radius-R core wraps around the torus. -/
theorem projectedTube_translatePeriod {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (p : HexCoord)
    (J : StraightRow) (R : ℝ) :
    projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin)
        (translatedRow (diagonalPeriods n Θ₁ Θ₂ p) J) R =
      projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) J R := by
  apply Set.Subset.antisymm
  · have hh := projectedTube_subset_period φ (-p)
      (translatedRow (diagonalPeriods n Θ₁ Θ₂ p) J) R
    have hr : translatedRow (diagonalPeriods n Θ₁ Θ₂ (-p))
        (translatedRow (diagonalPeriods n Θ₁ Θ₂ p) J) = J := by
      simp [translatedRow]
    rwa [hr] at hh
  · exact projectedTube_subset_period φ p J R

end
end TiltedIsing.Impl.RG
