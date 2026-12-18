-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfacePartitionIdentity
public import TiltedIsing.Impl.Transfer.SosPhysicalHistoryLaw
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetAxisTwoInverse
public import TiltedIsing.Impl.Tetris.PolymerTorusDeletion

/-! # Extracting complete histories from physical interfaces

The local decoding direction of the three-stage interface factorization,
§3.3.3 [`sec:interface-components`]. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open SimpleGraph
open scoped Classical
noncomputable section

/-- A component of the projected disagreement support of a third-stage interface,
patched with whole columns from the interface and the fixed lower reference elsewhere. -/
private theorem physicalInterface_axisSupport_iff {σ τ : Cube → Bool} (x : Square) :
    x ∈ axisDefectSupport 2 σ τ ↔ ∃ c, axisPlanePoint 2 c = x ∧ σ c ≠ τ c := by
  constructor
  · intro hx
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
    exact ⟨(x.1,x.2,k), by rfl, hk⟩
  · rintro ⟨c,rfl,hc⟩
    exact axisDefectSupport_of_spin_ne 2 σ τ c hc

/-- Every bubble-free third-stage modification of a fixed monotone SOS graph is the
patching of its connected quotient-support components. Each member remains a torus
defect; the local no-bubble assertion is the independent-deletion theorem. -/
theorem physicalInterfaceVerticalDefectFamily_exists
    {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {h : Square → ℤ} {σ τ : Cube → Bool}
    (hτ : τ = sosSpin h)
    (hbase : τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hBubble : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ)
    (hfix : tetris 2 τ = τ) (hsort : tetris 2 σ = τ) :
    ∃ F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 τ),
      ∃ hF : AxisDefectFamilySeparated F,
        (∀ d ∈ F, d.support.Nonempty) ∧
          σ = combineAxisDefectFamily n Θ₁ Θ₂ 2 τ F hF := by
  classical
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ 2
  let π : Square → TransverseQuotientSites Q := QuotientAddGroup.mk
  let U : Set (TransverseQuotientSites Q) := π '' axisDefectSupport 2 σ τ
  let G := (quotientSupportGraph Q).induce U
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk
    (fun C => C.exists_rep)
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let k := Fintype.card G.ConnectedComponent
  let e : Fin k ≃ G.ConnectedComponent := (Fintype.equivFin _).symm
  let D (C : G.ConnectedComponent) : Set (TransverseQuotientSites Q) :=
    Subtype.val '' C.supp
  let Daxis (C : G.ConnectedComponent) : Set (AxisSquareTorus n Θ₁ Θ₂ 2) :=
    {q | cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2) q ∈ D C}
  let Dplane (j : Fin k) : Set Square := axisSupportLift 2 (Daxis (e j))
  have memD (C : G.ConnectedComponent) (x : TransverseQuotientSites Q) :
      x ∈ D C ↔ ∃ hx : x ∈ U, G.connectedComponentMk ⟨x,hx⟩ = C := by
    simp only [D, Set.mem_image, ConnectedComponent.mem_supp_iff]
    constructor
    · rintro ⟨⟨v,hv⟩,hc,rfl⟩
      exact ⟨hv,hc⟩
    · rintro ⟨hx,hc⟩
      exact ⟨⟨x,hx⟩,hc,rfl⟩
  have neighbor (C : G.ConnectedComponent) {x y : TransverseQuotientSites Q}
      (hx : x ∈ D C) (hy : y ∈ U) (hxy : quotientSqStarAdj Q x y) : y ∈ D C := by
    obtain ⟨hxU,hC⟩ := (memD C x).mp hx
    refine (memD C y).mpr ⟨hy,?_⟩
    by_cases he : x = y
    · subst y
      exact hC
    · exact (ConnectedComponent.connectedComponentMk_eq_of_adj
        (show G.Adj ⟨x,hxU⟩ ⟨y,hy⟩ from ⟨he,hxy⟩)).symm.trans hC
  have liftU (x : Square) : π x ∈ U ↔ x ∈ axisDefectSupport 2 σ τ := by
    refine ⟨?_, fun hx => ⟨x,hx,rfl⟩⟩
    rintro ⟨y,hy,hxy⟩
    obtain ⟨c,hc,hd⟩ := (physicalInterface_axisSupport_iff y).mp hy
    have he : (QuotientAddGroup.mk y : AxisSquareTorus n Θ₁ Θ₂ 2) =
        QuotientAddGroup.mk x := by
      change (QuotientAddGroup.mk y :
        TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2)) =
          QuotientAddGroup.mk x at hxy
      cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2
      exact hxy
    obtain ⟨v,hv⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
    have hp : axisPlanePoint 2 (c - physicalPeriods n Θ₁ Θ₂ v) = x := by
      change axisProjection 2 (c - physicalPeriods n Θ₁ Θ₂ v) = x
      rw [map_sub]
      change axisPlanePoint 2 c - axisPeriodMap n Θ₁ Θ₂ 2 v = x
      rw [hc,hv,sub_sub_cancel]
    have hτp := tiltedConfigs_periodic_physicalPeriod hbase v
      (c - physicalPeriods n Θ₁ Θ₂ v)
    have hσp := tiltedConfigs_periodic_physicalPeriod hσ v
      (c - physicalPeriods n Θ₁ Θ₂ v)
    rw [sub_add_cancel] at hτp hσp
    exact (physicalInterface_axisSupport_iff x).mpr
      ⟨_,hp,by rwa [← hτp, ← hσp]⟩
  have hperiod (j : Fin k) : TorusPeriodicSupport n (Dplane j) := by
    constructor
    · intro x
      have hp := axisSupportLift_add_physicalPeriod 2 (Daxis (e j))
        (x.1,x.2,0) (1,0)
      change axisPlanePoint 2 (x.1 + (n : ℤ), x.2, 0) ∈
          axisSupportLift 2 (Daxis (e j)) ↔
        axisPlanePoint 2 (x.1,x.2,0) ∈ axisSupportLift 2 (Daxis (e j))
      simpa [physicalPeriods, axisPlanePoint] using hp
    · intro x
      have hp := axisSupportLift_add_physicalPeriod 2 (Daxis (e j))
        (x.1,x.2,0) (0,1)
      change axisPlanePoint 2 (x.1, x.2 + (n : ℤ), 0) ∈
          axisSupportLift 2 (Daxis (e j)) ↔
        axisPlanePoint 2 (x.1,x.2,0) ∈ axisSupportLift 2 (Daxis (e j))
      simpa [physicalPeriods, axisPlanePoint] using hp
  have hseparated : TorusPairwiseSeparatedSupports Dplane := by
    intro i j hij x hx y hy hxy
    have hxQ : π x ∈ D (e i) := by
      change (QuotientAddGroup.mk (axisPlanePoint 2 (x.1,x.2,0)) :
        TransverseQuotientSites Q) ∈ D (e i) at hx
      simpa [Dplane, Daxis, axisSupportLift, axisPlanePoint] using hx
    have hyQ : π y ∈ D (e j) := by
      change (QuotientAddGroup.mk (axisPlanePoint 2 (y.1,y.2,0)) :
        TransverseQuotientSites Q) ∈ D (e j) at hy
      simpa [Dplane, Daxis, axisSupportLift, axisPlanePoint] using hy
    have hxyQ : quotientSqStarAdj Q (π x) (π y) := by
      rcases hxy with heq | hadj
      · exact Or.inl (congrArg π heq)
      · exact Or.inr ⟨x,y,rfl,rfl,hadj⟩
    obtain ⟨hxU,hix⟩ := (memD (e i) (π x)).mp hxQ
    obtain ⟨hyU,hjy⟩ := (memD (e j) (π y)).mp hyQ
    have hyi := neighbor (e i) hxQ hyU hxyQ
    obtain ⟨_,hiy⟩ := (memD (e i) (π y)).mp hyi
    have heq : e i = e j := hiy.symm.trans hjy
    exact hij (e.injective heq)
  have hplaneSupport : PlaneDiffSupport σ h = ⋃ j, Dplane j := by
    ext x
    simp only [PlaneDiffSupport, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨z,hz⟩ := Function.ne_iff.mp hx
      have hs : x ∈ axisDefectSupport 2 σ τ :=
        (physicalInterface_axisSupport_iff x).mpr
          ⟨(x.1,x.2,z),by rfl,by simpa [column, fiber, setCubeCoord, hτ] using hz⟩
      have hu : π x ∈ U := (liftU x).mpr hs
      let C := G.connectedComponentMk ⟨π x,hu⟩
      obtain ⟨j,hj⟩ := e.surjective C
      refine ⟨j,?_⟩
      change (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ 2) ∈
        Daxis (e j)
      change cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2)
        (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ 2) ∈ D (e j)
      rw [hj]
      exact (memD C (π x)).mpr ⟨hu,rfl⟩
    · rintro ⟨j,hj⟩ hcols
      have hq : π x ∈ D (e j) := by
        change (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ 2) ∈
          Daxis (e j) at hj
        change cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2)
          (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ 2) ∈ D (e j) at hj
        cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2
        exact hj
      have ⟨hu,_⟩ := (memD (e j) (π x)).mp hq
      have hs := (liftU x).mp hu
      obtain ⟨c,hc,hd⟩ := (physicalInterface_axisSupport_iff x).mp hs
      have hsq : squareOfCube c = x := by
        simpa [squareOfCube, axisPlanePoint] using hc
      have hval := congrFun hcols c.2.2
      have hsame : σ c = τ c := by
        rw [hτ]
        have hval' := hval
        rw [← hsq] at hval'
        simpa [column, fiber, setCubeCoord, squareOfCube] using hval'
      exact hd hsame
  have hbaseRef : sosSpin h ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    simpa [hτ] using hbase
  let cut (C : G.ConnectedComponent) : Cube → Bool :=
    isolateTorusPatch h (Dplane (e.symm C)) σ
  have hpatch (C : G.ConnectedComponent) (c : Cube) :
      squareOfCube c ∈ Dplane (e.symm C) ↔ π (axisPlanePoint 2 c) ∈ D C := by
    simp only [Dplane, Equiv.apply_symm_apply, axisSupportLift, Set.mem_preimage,
      Daxis, Set.mem_setOf_eq]
    cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2
    rfl
  have periodic (C : G.ConnectedComponent) :
      cut C ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    change isolateTorusPatch h (Dplane (e.symm C)) σ ∈ _
    exact isolateTorusPatch_mem_tiltedConfigs hbaseRef hσ (hperiod (e.symm C))
  have hsortC (C : G.ConnectedComponent) : tetris 2 (cut C) = τ := by
    funext c
    have hf : fiber 2 (cut C) c =
        if squareOfCube c ∈ Dplane (e.symm C) then fiber 2 σ c else fiber 2 τ c := by
      funext k
      have hsq : squareOfCube (setCubeCoord c 2 k) = squareOfCube c := rfl
      change isolateTorusPatch h (Dplane (e.symm C)) σ (setCubeCoord c 2 k) = _
      rw [isolateTorusPatch, hsq]
      by_cases hi : squareOfCube c ∈ Dplane (e.symm C)
      · simp [hi, fiber, setCubeCoord]
      · simp [hi, fiber, setCubeCoord, hτ]
    have he := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M (cut C) (periodic C) 2
    change sorted (fiber 2 (cut C) c) _ = τ c
    rw [hf]
    split_ifs with hc
    · exact congrFun hsort c
    · exact congrFun hfix c
  have hsupport (C : G.ConnectedComponent) :
      axisDefectSupport 2 (cut C) τ = axisSupportLift 2 (Daxis C) := by
    ext x
    change x ∈ axisDefectSupport 2 (cut C) τ ↔
      (QuotientAddGroup.mk x : TransverseQuotientSites Q) ∈ D C
    rw [physicalInterface_axisSupport_iff]
    constructor
    · rintro ⟨c,rfl,hc⟩
      by_contra hn
      have hout : squareOfCube c ∉ Dplane (e.symm C) := by
        intro hi
        exact hn ((hpatch C c).mp hi)
      exact hc (by simp [cut, isolateTorusPatch, hout, hτ])
    · intro hx
      have hxU := (memD C (π x)).mp hx |>.choose
      obtain ⟨c,hc,hd⟩ := (physicalInterface_axisSupport_iff x).mp ((liftU x).mp hxU)
      have hin : squareOfCube c ∈ Dplane (e.symm C) := by
        apply (hpatch C c).mpr
        simpa [hc] using hx
      exact ⟨c,hc,by simpa [cut, isolateTorusPatch, hin, hτ] using hd⟩
  have nonemptyD (C : G.ConnectedComponent) : (D C).Nonempty := by
    obtain ⟨x,hx⟩ := C.exists_rep
    exact ⟨x.1, (memD C x.1).mpr ⟨x.2,hx⟩⟩
  have connectedD (C : G.ConnectedComponent) :
      AxisQuotientSqStarConnected 2 (Daxis C) := by
    intro x y hx hy
    let x' : TransverseQuotientSites Q :=
      cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2) x
    let y' : TransverseQuotientSites Q :=
      cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2) y
    have hx' : x' ∈ D C := hx
    have hy' : y' ∈ D C := hy
    obtain ⟨hxU,hxC⟩ := (memD C x').mp hx'
    obtain ⟨hyU,hyC⟩ := (memD C y').mp hy'
    let v : C := ⟨⟨x',hxU⟩,(C.mem_supp_iff _).mpr hxC⟩
    let w : C := ⟨⟨y',hyU⟩,(C.mem_supp_iff _).mpr hyC⟩
    have hw := (C.toSimpleGraph.reachable_iff_reflTransGen v w).mp
      (C.connected_toSimpleGraph.preconnected v w)
    refine hw.lift (fun t : C =>
      cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm t.1.1) ?_
    intro a b hab
    have hrel : quotientSqStarAdj Q a.1.1 b.1.1 := hab.2
    have hs := quotientAdj_to_axisAdj (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) (i := 2) hrel
    rcases hs with heq | hadj
    · have heq' : a.1.1 = b.1.1 := by
        cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2
        exact heq
      exact False.elim (hab.1 heq')
    · exact ⟨⟨_, a.2, rfl⟩, ⟨_, b.2, rfl⟩, hadj⟩
  let d (C : G.ConnectedComponent) : AxisTorusDefect n Θ₁ Θ₂ 2 τ := by
    have hNB : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M (cut C) := by
      exact isolateTorusPatch_bubbleFree n Θ₁ Θ₂ M h Dplane σ hbaseRef hσ hBubble
        hperiod hseparated hplaneSupport (e.symm C)
    exact ⟨cut C, Daxis C,
      ⟨M, periodic C, hNB⟩, hsortC C, hsupport C, connectedD C⟩
  let F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 τ) :=
    (Set.toFinite (Set.univ : Set G.ConnectedComponent)).toFinset.image d
  have hF : AxisDefectFamilySeparated F := by
    intro a ha b hb hne x hx y hy hxy
    obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨J,_,rfl⟩ := Finset.mem_image.mp hb
    change cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2) x ∈ D C at hx
    change cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2) y ∈ D J at hy
    have hx' : (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2) x :
        TransverseQuotientSites Q)
        ∈ D C := hx
    have hy' : (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2) y :
        TransverseQuotientSites Q)
        ∈ D J := hy
    have hxy' : quotientSqStarAdj Q
        (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2) x)
        (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2) y) :=
      axisAdj_to_quotientAdj (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) (i := 2) hxy
    have hyC := neighbor C hx' ((memD J _).mp hy').choose hxy'
    obtain ⟨_,hC⟩ := (memD C _).mp hyC
    obtain ⟨_,hJ⟩ := (memD J _).mp hy'
    exact hne (congrArg d (hC.symm.trans hJ))
  refine ⟨F,hF,?_,?_⟩
  · intro a ha
    obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq⟩ := nonemptyD C
    refine ⟨cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm q, ?_⟩
    change cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2)
      (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm q) ∈ D C
    simpa using hq
  · funext c
    by_cases hx : π (axisPlanePoint 2 c) ∈ U
    · let C := G.connectedComponentMk ⟨π (axisPlanePoint 2 c),hx⟩
      have hd : d C ∈ F := Finset.mem_image.mpr ⟨C,by simp,rfl⟩
      have hc : π (axisPlanePoint 2 c) ∈ D C := (memD C _).mpr ⟨hx,rfl⟩
      rw [combineAxisDefectFamily_eq_on_support F hF (d C) hd c]
      · have hin : squareOfCube c ∈ Dplane (e.symm C) := (hpatch C c).mpr hc
        simp [d, cut, isolateTorusPatch, hin]
      · change cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2)
          (QuotientAddGroup.mk (axisPlanePoint 2 c) : AxisSquareTorus n Θ₁ Θ₂ 2) ∈ D C
        change (QuotientAddGroup.mk (axisPlanePoint 2 c) :
          TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2)) ∈ D C at hc
        cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2
        exact hc
    · have hsame : σ c = τ c := by
        by_contra hne
        exact hx ⟨_,axisDefectSupport_of_spin_ne 2 σ τ c hne,rfl⟩
      rw [hsame]
      symm
      apply combineAxisDefectFamily_eq_off_support
      intro a ha hc
      obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp ha
      exact hx ((memD C _).mp hc |>.choose)

end
end TiltedIsing.Impl.Transfer

