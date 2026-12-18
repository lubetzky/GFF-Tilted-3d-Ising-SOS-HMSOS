-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryComponents
public import TiltedIsing.Impl.Interface.QuotientFacePaths
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylSectorGlue
import TiltedIsing.Impl.Interface.InterfaceLiftFirstConnectivity
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv

/-! # Connected physical orbits of the lift-first owner footprints -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

variable {Γ : Type} [AddCommGroup Γ] {P : Γ →+ Cube}

private theorem quotientOrbit_eq_of_cylOrbit_eq
    (Q : FiniteTransverseQuotient) (hQ : quotientPhysicalPeriods Q = P.range)
    (q r : OrientedReferenceFace) (he : cylOrientedFace P q = cylOrientedFace P r) :
    quotientOrientedFace Q q = quotientOrientedFace Q r := by
  apply Prod.ext
  · apply Prod.ext
    · apply QuotientAddGroup.eq_iff_sub_mem.mpr
      rw [hQ]
      exact QuotientAddGroup.eq_iff_sub_mem.mp (congrArg (fun z : CylOrientedFace P => z.1.1) he)
    · exact congrArg (fun z : CylOrientedFace P => z.1.2) he
  · exact congrArg (fun z : CylOrientedFace P => z.2) he

/-- The quotient image of a lift-first collar is connected. The image of
one selected lifted component supplies every vertex, including for winding
supports and short transverse periods. -/
private theorem cylLiftFirstFaces_quotientConnected
    (Q : FiniteTransverseQuotient) (hQ : quotientPhysicalPeriods Q = P.range)
    (i : Fin 3) (σ : Cube → Bool) (hper : CylPeriodic P σ) (hσ : AntitoneIn i σ)
    (hends : HasFiberEnds i σ) (D : Set (CylAxisSquareTorus P i)) (hne : D.Nonempty)
    (hD : CylAxisQuotientSqStarConnected P i D) :
    ((quotientPhysicalFaceGraph Q).induce (quotientOrientedFace Q '' cylLiftFirstFaces P i σ D)).Connected := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
  let W := cylLiftFirstComponentFaces P i σ D a
  have hs : (quotientOrientedFace Q '' cylLiftFirstFaces P i σ D) = quotientOrientedFace Q '' W := by
    apply Set.Subset.antisymm
    · rintro _ ⟨f, hf, rfl⟩
      have h : cylOrientedFace P f ∈ cylOrientedFace P '' W :=
        (cylLiftFirstFaces_image_eq P i σ hper hD hz) ▸ ⟨f, hf, rfl⟩
      obtain ⟨r, hr, hrF⟩ := h
      exact ⟨r, hr, quotientOrbit_eq_of_cylOrbit_eq Q hQ r f hrF⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact ⟨f, Set.mem_iUnion₂.mpr ⟨a, hz, hf⟩, rfl⟩
  rw [hs]
  have hW : (physicalFaceGraph.induce W).Connected :=
    cylLiftFirstComponentFaces_connected P i σ _ (axisHeightGraph_of_antitone i σ hσ hends) D hz
  obtain ⟨q⟩ := hW.nonempty
  let : Nonempty ↥(quotientOrientedFace Q '' W) := ⟨⟨_, q.val, q.property, rfl⟩⟩
  refine ⟨?_⟩
  rintro ⟨_, f, hf, rfl⟩ ⟨_, g, hg, rfl⟩
  have h : PatchFaceReach W f g := ⟨hf, hg, hW.preconnected ⟨f, hf⟩ ⟨g, hg⟩⟩
  obtain ⟨_, _, reach⟩ := h.orbits Q
  exact reach

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "X₀" => X.history.lower
local notation "P₀" => auxiliaryPeriodMap S

/-- Each outer assigned footprint is connected in the physical face graph
of the actual matching cylinder, including for a winding support. -/
theorem auxiliaryLiftFirstOuterFootprint_quotientConnected
    (h₃ : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) (d : CylHistoryOuterDefect X₀) :
    let Q := cylQuotient P₀ (cylNoVerticalPeriod_auxiliary S h₃) (cylFiniteIndex_auxiliary S h₃)
    ((quotientPhysicalFaceGraph Q).induce
      (quotientOrientedFace Q '' cylLiftFirstHistoryOuterFootprint X₀ d)).Connected := by
  intro Q
  have h₀ : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0 := by
    intro h
    exact (Finset.ne_empty_of_mem d.property) ((auxiliaryHistory_inactiveDefects X).1 h)
  exact cylLiftFirstFaces_quotientConnected Q
    (cylQuotient_physicalPeriods _ _) 0 _ (auxiliaryReference_periodic S)
    (auxiliaryReference_isMonotone S).1 (auxiliaryReference_hasFiberEnds S 0 h₀)
    d.val.support ((X₀).outerSupportsNonempty d.val d.property) d.val.connected

/-- Each third-stage assigned footprint is connected on the actual matching cylinder. -/
theorem auxiliaryLiftFirstThirdAssignedFootprint_quotientConnected
    (h₃ : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) (d : ↥X.history.verticalDefects) :
    let Q := cylQuotient P₀ (cylNoVerticalPeriod_auxiliary S h₃) (cylFiniteIndex_auxiliary S h₃)
    ((quotientPhysicalFaceGraph Q).induce
      (quotientOrientedFace Q '' cylLiftFirstInterfaceBaseAssignedFootprint X₀ X.history.verticalDefects
        (.inr d))).Connected := by
  intro Q
  exact cylLiftFirstFaces_quotientConnected Q
    (cylQuotient_physicalPeriods _ _) 2 _ (auxiliaryReference_periodic S)
    (auxiliaryReference_isMonotone S).2.2 (auxiliaryReference_hasFiberEnds S 2 h₃.ne')
    d.val.support (X.history.verticalNonempty d.val d.property) d.val.connected

/-- The intermediate inner footprint is connected on the matching cylinder
before any of its faces are carried back to the original reference. -/
theorem auxiliaryLiftFirstInnerFootprint_quotientConnected
    (h₃ : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) (d : CylHistoryInnerDefect X₀) :
    let Q := cylQuotient P₀ (cylNoVerticalPeriod_auxiliary S h₃) (cylFiniteIndex_auxiliary S h₃)
    ((quotientPhysicalFaceGraph Q).induce
      (quotientOrientedFace Q '' cylLiftFirstHistoryInnerFootprint X₀ d)).Connected := by
  intro Q
  have h₁ : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0 := by
    intro h
    exact (Finset.ne_empty_of_mem d.property) ((auxiliaryHistory_inactiveDefects X).2 h)
  exact cylLiftFirstFaces_quotientConnected Q
    (cylQuotient_physicalPeriods _ _) 1 _ (X₀).intermediatePeriodic.1
    (antitoneIn1_of_hmsosSurface (X₀).intermediateHmsos) (X.innerStep.2 h₁).2.1
    d.val.support ((X₀).innerSupportsNonempty d.val d.property) d.val.connected

end TiltedIsing.Impl.Interface
