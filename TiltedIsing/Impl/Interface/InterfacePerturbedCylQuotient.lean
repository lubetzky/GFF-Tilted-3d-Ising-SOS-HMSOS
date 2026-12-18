-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
public import TiltedIsing.Impl.Interface.FirstFiberBudget

/-! # The vertical transverse quotient of an arbitrary period map

For a period map `P : Λ →+ ℤ³` without a nonzero vertical period and with a finite-index
projection to the horizontal plane, the transverse period lattice
`CylAxisPeriods P 2 = (axisProjection 2 ∘ P).range` together with the third coordinate of the
unique period above each projected period is a `FiniteTransverseQuotient` (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`], `lem:quotient-one-step` carrier Lemma 2.15 [`lem:quotient-one-step`]). The transverse torus
`CylAxisSquareTorus P 2` is *the same type* as the quotient sites of this carrier, so no cast
enters, and its physical period lattice is `range P`, whence `CylOrientedFace P` and the generic
`QuotientOrientedFace` correspond. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube)

/-- The period map has no nonzero period parallel to the vertical direction. -/
def CylNoVerticalPeriod : Prop :=
  ∀ t : Λ, axisProjection 2 (P t) = 0 → P t = 0

/-- The horizontal projection of the period lattice has finite index in the plane. -/
def CylFiniteIndex : Prop := (CylAxisPeriods P 2).FiniteIndex

/-- The third coordinate of a cube, as an additive map. -/
def cylThirdCoordinate : Cube →+ ℤ where
  toFun c := c.2.2
  map_zero' := rfl
  map_add' _ _ := rfl

variable {P}

theorem cylThirdCoordinate_eq_of_projection_eq (hinj : CylNoVerticalPeriod P) {s t : Λ}
    (h : axisProjection 2 (P s) = axisProjection 2 (P t)) :
    (P s).2.2 = (P t).2.2 := by
  have h0 : axisProjection 2 (P (s - t)) = 0 := by
    rw [map_sub, map_sub, h, sub_self]
  have := hinj (s - t) h0
  rw [map_sub] at this
  have h3 := congrArg (fun c : Cube => c.2.2) this
  simp only [Prod.snd_sub, Prod.fst_sub] at h3
  simpa [sub_eq_zero] using h3

variable (P)

/-- The vertical offset over a projected period: the third coordinate of the unique period above
it. -/
def cylHeightOffset (hinj : CylNoVerticalPeriod P) : CylAxisPeriods P 2 →+ ℤ where
  toFun p := (P (Classical.choose p.2)).2.2
  map_zero' := by
    refine (cylThirdCoordinate_eq_of_projection_eq hinj (t := 0) ?_).trans (by simp)
    have h := Classical.choose_spec (0 : CylAxisPeriods P 2).2
    simpa using h
  map_add' p q := by
    have hp := Classical.choose_spec p.2
    have hq := Classical.choose_spec q.2
    have hpq := Classical.choose_spec (p + q).2
    have hsum : axisProjection 2 (P (Classical.choose (p + q).2)) =
        axisProjection 2 (P (Classical.choose p.2 + Classical.choose q.2)) := by
      rw [map_add, map_add]
      have h1 : axisProjection 2 (P (Classical.choose p.2)) = p.1 := hp
      have h2 : axisProjection 2 (P (Classical.choose q.2)) = q.1 := hq
      have h3 : axisProjection 2 (P (Classical.choose (p + q).2)) = p.1 + q.1 := hpq
      rw [h1, h2, h3]
    have := cylThirdCoordinate_eq_of_projection_eq hinj hsum
    rw [this, map_add]
    rfl

/-- The finite transverse quotient of the period map `P` in the vertical sorting direction. Its
quotient sites are `CylAxisSquareTorus P 2` by definition. -/
def cylQuotient (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P) :
    FiniteTransverseQuotient where
  periods := CylAxisPeriods P 2
  finiteIndex := hfin
  heightOffset := cylHeightOffset P hinj

variable {P}

/-- The quotient sites of `cylQuotient` are the transverse torus of `P`. -/
theorem cylQuotient_sites (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P) :
    TransverseQuotientSites (cylQuotient P hinj hfin) = CylAxisSquareTorus P 2 := rfl

/-- The physical period lattice of `cylQuotient` is the range of `P`. -/
theorem cylQuotient_physicalPeriods (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P) :
    quotientPhysicalPeriods (cylQuotient P hinj hfin) = P.range := by
  ext c
  constructor
  · rintro ⟨p, rfl⟩
    have hp := Classical.choose_spec p.2
    refine ⟨Classical.choose p.2, ?_⟩
    have h1 : axisProjection 2 (P (Classical.choose p.2)) = p.1 := hp
    have h1a : (P (Classical.choose p.2)).1 = p.1.1 := congrArg Prod.fst h1
    have h1b : (P (Classical.choose p.2)).2.1 = p.1.2 := congrArg Prod.snd h1
    change P (Classical.choose p.2) = (p.1.1, p.1.2, (P (Classical.choose p.2)).2.2)
    ext <;> simp [h1a, h1b]
  · rintro ⟨t, rfl⟩
    let p : CylAxisPeriods P 2 := ⟨axisProjection 2 (P t), ⟨t, rfl⟩⟩
    refine ⟨p, ?_⟩
    have hp := Classical.choose_spec p.2
    have h3 := cylThirdCoordinate_eq_of_projection_eq hinj (s := Classical.choose p.2) (t := t)
      (by simpa [p] using hp)
    change ((axisProjection 2 (P t)).1, (axisProjection 2 (P t)).2,
      (P (Classical.choose p.2)).2.2) = P t
    exact Prod.ext (by simp [axisProjection, axisPlanePoint])
      (Prod.ext (by simp [axisProjection, axisPlanePoint]) h3)

/-- The oriented face orbits of `P` are the generic quotient face orbits of `cylQuotient`. -/
def cylFaceEquiv (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P) :
    CylOrientedFace P ≃ QuotientOrientedFace (cylQuotient P hinj hfin) :=
  Equiv.prodCongr (Equiv.prodCongr
    (AddSubgroup.quotientEquivOfEq (cylQuotient_physicalPeriods hinj hfin).symm)
    (Equiv.refl _)) (Equiv.refl _)

theorem cylFaceEquiv_cylOrientedFace (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P)
    (q : OrientedReferenceFace) :
    cylFaceEquiv hinj hfin (cylOrientedFace P q) =
      quotientOrientedFace (cylQuotient P hinj hfin) q := rfl

end
end TiltedIsing.Impl.Interface
end
