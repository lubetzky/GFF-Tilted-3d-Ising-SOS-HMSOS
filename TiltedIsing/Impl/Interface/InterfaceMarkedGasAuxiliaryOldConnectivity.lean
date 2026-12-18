-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistorySector
public import TiltedIsing.Impl.Interface.QuotientFacePaths
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylSectorGlue
import TiltedIsing.Impl.Interface.QuotientGraphFootprint
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv

/-! # Physical paths in old footprints on the auxiliary cylinder -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

variable {Γ : Type} [AddCommGroup Γ] {P : Γ →+ Cube}

private theorem cylSupport_path_lift {i : Fin 3}
    {D : Set (CylAxisSquareTorus P i)}
    {q r : CylAxisSquareTorus P i}
    (hp : Relation.ReflTransGen
      (fun a b => a ∈ D ∧ b ∈ D ∧ CylAxisQuotientSqStarAdj P i a b) q r)
    (a : Square) (ha : (QuotientAddGroup.mk a : CylAxisSquareTorus P i) = q)
    (_haD : q ∈ D) :
    ∃ b : Square, (QuotientAddGroup.mk b : CylAxisSquareTorus P i) = r ∧
      Relation.ReflTransGen (fun x y => x ∈ cylAxisSupportLift P i D ∧
        y ∈ cylAxisSupportLift P i D ∧ SqStarAdj x y) a b := by
  induction hp with
  | refl => exact ⟨a, ha, .refl⟩
  | @tail u v hp huv ih =>
    obtain ⟨b, hb, hab⟩ := ih
    obtain ⟨x, y, hx, hy, hxy⟩ := huv.2.2
    let t := b - x
    have ht : (QuotientAddGroup.mk t : CylAxisSquareTorus P i) = 0 := by
      change (QuotientAddGroup.mk' _ (b - x)) = 0
      rw [map_sub]
      change (QuotientAddGroup.mk b : CylAxisSquareTorus P i) - QuotientAddGroup.mk x = 0
      rw [hb, hx, sub_self]
    have hy' : (QuotientAddGroup.mk (y + t) : CylAxisSquareTorus P i) = v := by
      change (QuotientAddGroup.mk' _ (y + t)) = v
      rw [map_add]
      change (QuotientAddGroup.mk y : CylAxisSquareTorus P i) + QuotientAddGroup.mk t = v
      rw [ht, add_zero, hy]
    have hstep : SqStarAdj b (y + t) := by
      have hs := sqStarAdj_translate hxy t
      have he : x + t = b := by dsimp [t]; abel
      rwa [he] at hs
    refine ⟨y + t, hy', hab.tail ⟨?_, ?_, hstep⟩⟩
    · change (QuotientAddGroup.mk b : CylAxisSquareTorus P i) ∈ D
      simpa [hb] using huv.1
    · change (QuotientAddGroup.mk (y + t) : CylAxisSquareTorus P i) ∈ D
      simpa [hy'] using huv.2.1

private theorem cylColumnDot_orbit_eq_of_periodic
    (Q : FiniteTransverseQuotient) (hQ : quotientPhysicalPeriods Q = P.range)
    (i : Fin 3) (σ : Cube → Bool) (hσ : CylPeriodic P σ) (h : Square → ℤ)
    (hg : AxisHeightGraph i σ h) (a b : Square)
    (hab : (QuotientAddGroup.mk a : CylAxisSquareTorus P i) = QuotientAddGroup.mk b) :
    quotientOrientedFace Q (axisColumnDot i a (h a)) =
      quotientOrientedFace Q (axisColumnDot i b (h b)) := by
  obtain ⟨p,hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hab
  let t := P p
  let c := axisColumnCube i a (h a - 1)
  let d := c - t
  have ht : axisPlanePoint i t = a - b := hp
  have hd : axisPlanePoint i d = b := by
    have he := map_sub (axisProjection i) c t
    change axisPlanePoint i d = axisPlanePoint i c - axisPlanePoint i t at he
    rw [show axisPlanePoint i c = a by exact axisColumnCube_plane i a _, ht] at he
    simpa using he
  have hc : σ c = true := by dsimp [c]; rw [hg a _]; simp
  have hc' : σ (c + TiltedIsing.unitVec i) = false := by
    dsimp [c]; rw [← axisColumnCube_succ, hg]; simp
  have hs : σ d = σ c := by
    have he : d + P p = c := sub_add_cancel c t
    rw [← he]
    exact (hσ p _).symm
  have hs' : σ (d + TiltedIsing.unitVec i) = σ (c + TiltedIsing.unitVec i) := by
    rw [← show d + TiltedIsing.unitVec i + P p = c + TiltedIsing.unitVec i by
      dsimp [d, t]; abel]
    exact (hσ p _).symm
  have hd₀ : σ (axisColumnCube i b (cubeCoord d i)) = true := by
    rw [← hd, axisColumnCube_eta]; exact hs.trans hc
  have hd₁ : σ (axisColumnCube i b (cubeCoord d i + 1)) = false := by
    rw [axisColumnCube_succ, ← hd, axisColumnCube_eta]; exact hs'.trans hc'
  rw [hg] at hd₀ hd₁
  have hk : cubeCoord d i = h b - 1 := by
    have hk₀ := of_decide_eq_true hd₀
    have hk₁ := of_decide_eq_false hd₁
    omega
  have hdc : d = axisColumnCube i b (h b - 1) := by
    rw [← hk, ← hd, axisColumnCube_eta]
  apply Prod.ext
  · apply Prod.ext
    · apply QuotientAddGroup.eq_iff_sub_mem.mpr
      rw [hQ]
      change c - axisColumnCube i b (h b - 1) ∈ P.range
      rw [← hdc]
      exact ⟨p, by dsimp [d, t]; abel⟩
    · rfl
  · rfl

private theorem cylAxisReferenceFootprint_orbitPaths_of_periodic
    (Q : FiniteTransverseQuotient) (hQ : quotientPhysicalPeriods Q = P.range)
    (i : Fin 3) (σ : Cube → Bool) (hper : CylPeriodic P σ) (h : Square → ℤ)
    (hg : AxisHeightGraph i σ h) (D : Set (CylAxisSquareTorus P i))
    (hD : CylAxisQuotientSqStarConnected P i D)
    (q r : OrientedReferenceFace)
    (hq : q ∈ axisReferenceFootprint i σ (nbhd2 (cylAxisSupportLift P i D)))
    (hr : r ∈ axisReferenceFootprint i σ (nbhd2 (cylAxisSupportLift P i D))) :
    FaceOrbitReach Q
      (axisReferenceFootprint i σ (nbhd2 (cylAxisSupportLift P i D))) q r := by
  let N := nbhd2 (cylAxisSupportLift P i D)
  let x := axisPlanePoint i q.1.1
  let y := axisPlanePoint i r.1.1
  obtain ⟨a,ha,hxa⟩ := mem_nbhd2_exists hq.2.1
  obtain ⟨b,hb,hyb⟩ := mem_nbhd2_exists hr.2.1
  have haN : a ∈ N := mem_nbhd2_of_sqStarDist_le ha (by simp [sqStarDist_eq_supDist])
  have hbN : b ∈ N := mem_nbhd2_of_sqStarDist_le hb (by simp [sqStarDist_eq_supDist])
  have hab := hD (QuotientAddGroup.mk a) (QuotientAddGroup.mk b) ha hb
  obtain ⟨c,hc,hac⟩ := cylSupport_path_lift hab a rfl ha
  have hcD : c ∈ cylAxisSupportLift P i D := by
    change (QuotientAddGroup.mk c : CylAxisSquareTorus P i) ∈ D
    rw [hc]
    exact hb
  have hcN : c ∈ N := mem_nbhd2_of_sqStarDist_le hcD (by simp [sqStarDist_eq_supDist])
  have hqx := (axisReferenceFootprint_faceToDot i σ h hg N q hq).orbits Q
  have hry := (axisReferenceFootprint_faceToDot i σ h hg N r hr).orbits Q
  have hxa' := (axisReferenceFootprint_dotPath i σ h hg N hq.2.1
    (nbhd2_path_to_center ha hxa)).orbits Q
  have hyb' := (axisReferenceFootprint_dotPath i σ h hg N hr.2.1
    (nbhd2_path_to_center hb hyb)).orbits Q
  have hac' := (axisReferenceFootprint_dotPath i σ h hg N haN
    (nbhd2_path_of_starPath hac)).orbits Q
  have hcb : FaceOrbitReach Q (axisReferenceFootprint i σ N)
      (axisColumnDot i c (h c)) (axisColumnDot i b (h b)) :=
    FaceOrbitReach.of_orbit_eq Q (axisColumnDot_mem i σ h hg N c hcN)
      (cylColumnDot_orbit_eq_of_periodic Q hQ i σ hper h hg c b hc)
  exact hqx.trans (hxa'.trans (hac'.trans (hcb.trans (hyb'.symm.trans hry.symm))))

/-- Complete physical dot-and-wall footprints of connected quotient supports
are connected in their induced physical face graph, §3.2.1 [`sec:sos-histories`]. -/
private theorem cylAxisReferenceFootprint_quotientConnected_of_periodic
    (Q : FiniteTransverseQuotient) (hQ : quotientPhysicalPeriods Q = P.range)
    (i : Fin 3) (σ : Cube → Bool) (hper : CylPeriodic P σ) (hσ : AntitoneIn i σ)
    (hends : HasFiberEnds i σ) (D : Set (CylAxisSquareTorus P i)) (hne : D.Nonempty)
    (hD : CylAxisQuotientSqStarConnected P i D) :
    ((quotientPhysicalFaceGraph Q).induce
      (quotientOrientedFace Q ''
        axisReferenceFootprint i σ (nbhd2 (cylAxisSupportLift P i D)))).Connected := by
  let W := axisReferenceFootprint i σ (nbhd2 (cylAxisSupportLift P i D))
  have hg := axisHeightGraph_of_antitone i σ hσ hends
  obtain ⟨q,hq⟩ := axisReferenceFootprint_nonempty i σ hσ hends
    (cylAxisSupportLift P i D) (by
      obtain ⟨r, hr⟩ := hne
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective r
      exact ⟨a, hr⟩)
  have : Nonempty ↥(quotientOrientedFace Q '' W) := ⟨⟨_,q,hq,rfl⟩⟩
  refine ⟨?_⟩
  rintro ⟨u,q,hq,rfl⟩ ⟨v,r,hr,rfl⟩
  obtain ⟨_,_,hp⟩ := cylAxisReferenceFootprint_orbitPaths_of_periodic Q hQ i σ hper _ hg D hD q r hq hr
  exact hp

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "X₀" => X.history.lower
local notation "P₀" => auxiliaryPeriodMap S

/-- Each outer assigned footprint is connected in the physical face graph
of the actual matching cylinder, including for a winding support. -/
theorem auxiliaryOuterFootprint_quotientConnected
    (h₃ : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) (d : CylHistoryOuterDefect X₀) :
    let Q := cylQuotient P₀ (cylNoVerticalPeriod_auxiliary S h₃) (cylFiniteIndex_auxiliary S h₃)
    ((quotientPhysicalFaceGraph Q).induce
      (quotientOrientedFace Q '' cylHistoryOuterFootprint X₀ d)).Connected := by
  intro Q
  have h₀ : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0 := by
    intro h
    exact (Finset.ne_empty_of_mem d.property) ((auxiliaryHistory_inactiveDefects X).1 h)
  exact cylAxisReferenceFootprint_quotientConnected_of_periodic Q
    (cylQuotient_physicalPeriods _ _) 0 _ (auxiliaryReference_periodic S)
    (auxiliaryReference_isMonotone S).1 (auxiliaryReference_hasFiberEnds S 0 h₀)
    d.val.support ((X₀).outerSupportsNonempty d.val d.property) d.val.connected

/-- Each third-stage old footprint is connected on the actual matching cylinder. -/
theorem auxiliaryThirdAssignedFootprint_quotientConnected
    (h₃ : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) (d : ↥X.history.verticalDefects) :
    let Q := cylQuotient P₀ (cylNoVerticalPeriod_auxiliary S h₃) (cylFiniteIndex_auxiliary S h₃)
    ((quotientPhysicalFaceGraph Q).induce
      (quotientOrientedFace Q '' cylInterfaceBaseAssignedFootprint X₀ X.history.verticalDefects
        (.inr d))).Connected := by
  intro Q
  exact cylAxisReferenceFootprint_quotientConnected_of_periodic Q
    (cylQuotient_physicalPeriods _ _) 2 _ (auxiliaryReference_periodic S)
    (auxiliaryReference_isMonotone S).2.2 (auxiliaryReference_hasFiberEnds S 2 h₃.ne')
    d.val.support (X.history.verticalNonempty d.val d.property) d.val.connected

/-- The intermediate inner footprint is connected on the matching cylinder
before any of its faces are carried back to the original reference. -/
theorem auxiliaryInnerFootprint_quotientConnected
    (h₃ : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) (d : CylHistoryInnerDefect X₀) :
    let Q := cylQuotient P₀ (cylNoVerticalPeriod_auxiliary S h₃) (cylFiniteIndex_auxiliary S h₃)
    ((quotientPhysicalFaceGraph Q).induce
      (quotientOrientedFace Q '' cylHistoryInnerFootprint X₀ d)).Connected := by
  intro Q
  have h₁ : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0 := by
    intro h
    exact (Finset.ne_empty_of_mem d.property) ((auxiliaryHistory_inactiveDefects X).2 h)
  exact cylAxisReferenceFootprint_quotientConnected_of_periodic Q
    (cylQuotient_physicalPeriods _ _) 1 _ (X₀).intermediatePeriodic.1
    (antitoneIn1_of_hmsosSurface (X₀).intermediateHmsos) (X.innerStep.2 h₁).2.1
    d.val.support ((X₀).innerSupportsNonempty d.val d.property) d.val.connected

end TiltedIsing.Impl.Interface
