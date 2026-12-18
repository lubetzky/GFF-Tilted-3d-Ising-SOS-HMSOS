-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceComponentsSOSBridge
public import TiltedIsing.Impl.Interface.InterfaceComponentsRetainedData
public import TiltedIsing.Impl.Interface.IsolatedPatchPeriodic
public import TiltedIsing.Impl.Interface.FirstFiberBudgetPressure
public import TiltedIsing.Impl.Sos.SosPositiveLocality
public import TiltedIsing.Impl.Tetris.FirstExit

/-! # Bubble-free transport for retained vertical defects

The third-stage deletion step repatches a retained defect over the recomputed lower SOS graph.
Its old and new references agree throughout the two-square neighborhood of that defect. The
first-exit argument therefore copies a same-spin path inside the support and continues it in the
new graph after its first exit (the proof of Lemma 3.24 [`lem:interface-components`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical

private def InterfacePathWithin (R : Cube → Cube → Prop) (D : Set Square)
    (a b : Cube) : Prop :=
  Relation.ReflTransGen
    (fun x y => D (squareOfCube x) ∧ D (squareOfCube y) ∧ R x y) a b

private theorem interfaceSplitPathAtExit {R : Cube → Cube → Prop} {D : Set Square}
    {a b : Cube} (ha : D (squareOfCube a)) (p : Relation.ReflTransGen R a b) :
    (InterfacePathWithin R D a b ∧ D (squareOfCube b)) ∨
      ∃ q y, InterfacePathWithin R D a q ∧ D (squareOfCube q) ∧ R q y ∧
        ¬ D (squareOfCube y) := by
  induction p with
  | refl => exact Or.inl ⟨.refl, ha⟩
  | @tail b c p hbc ih =>
      rcases ih with ⟨hp, hb⟩ | ⟨q, y, hp, hq, hqy, hy⟩
      · by_cases hc : D (squareOfCube c)
        · exact Or.inl ⟨Relation.ReflTransGen.tail hp ⟨hb, hc, hbc⟩, hc⟩
        · exact Or.inr ⟨b, c, hp, hb, hbc, hc⟩
      · exact Or.inr ⟨q, y, hp, hq, hqy, hy⟩

private theorem interfacePathWithin_forget {R : Cube → Cube → Prop} {D : Set Square}
    {a b : Cube} (p : InterfacePathWithin R D a b) :
    Relation.ReflTransGen R a b := by
  induction p with
  | refl => exact .refl
  | @tail x y p hxy ih => exact Relation.ReflTransGen.tail ih hxy.2.2

private theorem interfacePathWithin_transfer {R S : Cube → Cube → Prop} {D : Set Square}
    {a b : Cube} (p : InterfacePathWithin R D a b)
    (hstep : ∀ x y, D (squareOfCube x) → D (squareOfCube y) → R x y → S x y) :
    InterfacePathWithin S D a b := by
  induction p with
  | refl => exact .refl
  | @tail x y p hxy ih =>
      exact Relation.ReflTransGen.tail ih
        ⟨hxy.1, hxy.2.1, hstep x y hxy.1 hxy.2.1 hxy.2.2⟩

private theorem interfaceOccupiedPathWithin_transfer {σ τ : Cube → Bool} {D : Set Square}
    {a b : Cube}
    (p : InterfacePathWithin
      (fun x y => σ x = true ∧ σ y = true ∧ TiltedIsing.StarAdj x y) D a b)
    (heq : ∀ c, squareOfCube c ∈ D → σ c = τ c) :
    InterfacePathWithin
      (fun x y => τ x = true ∧ τ y = true ∧ TiltedIsing.StarAdj x y) D a b := by
  apply interfacePathWithin_transfer p
  intro x y hx hy hxy
  exact ⟨(heq x hx).symm.trans hxy.1, (heq y hy).symm.trans hxy.2.1, hxy.2.2⟩

private theorem interfaceVacantPathWithin_transfer {σ τ : Cube → Bool} {D : Set Square}
    {a b : Cube}
    (p : InterfacePathWithin
      (fun x y => σ x = false ∧ σ y = false ∧ TiltedIsing.StarAdj x y) D a b)
    (heq : ∀ c, squareOfCube c ∈ D → σ c = τ c) :
    InterfacePathWithin
      (fun x y => τ x = false ∧ τ y = false ∧ TiltedIsing.StarAdj x y) D a b := by
  apply interfacePathWithin_transfer p
  intro x y hx hy hxy
  exact ⟨(heq x hx).symm.trans hxy.1, (heq y hy).symm.trans hxy.2.1, hxy.2.2⟩

private theorem interfaceOccupiedPathEndTrue {σ : Cube → Bool} {a b : Cube}
    (p : OccupiedPath σ a b) (ha : σ a = true) : σ b = true := by
  induction p with
  | refl => exact ha
  | @tail a b p hab ih => exact hab.2.1

private theorem interfaceVacantPathEndFalse {σ : Cube → Bool} {a b : Cube}
    (p : VacantPath σ a b) (ha : σ a = false) : σ b = false := by
  induction p with
  | refl => exact ha
  | @tail a b p hab ih => exact hab.2.1

private theorem interfaceOccupiedPath_to_bubblePath {σ : Cube → Bool} {a b : Cube}
    (ha : σ a = true) (p : OccupiedPath σ a b) :
    Relation.ReflTransGen (fun x y => TiltedIsing.StarAdj x y ∧ σ y = σ a) a b := by
  induction p with
  | refl => exact .refl
  | @tail a b p hab ih =>
      exact Relation.ReflTransGen.tail ih ⟨hab.2.2, hab.2.1.trans ha.symm⟩

private theorem interfaceVacantPath_to_bubblePath {σ : Cube → Bool} {a b : Cube}
    (ha : σ a = false) (p : VacantPath σ a b) :
    Relation.ReflTransGen (fun x y => TiltedIsing.StarAdj x y ∧ σ y = σ a) a b := by
  induction p with
  | refl => exact .refl
  | @tail a b p hab ih =>
      exact Relation.ReflTransGen.tail ih ⟨hab.2.2, hab.2.1.trans ha.symm⟩

private theorem interfaceOccupiedTailTransfer {σ τ : Cube → Bool} {c : Cube}
    (hcolumn : ∀ z, σ (c.1, c.2.1, z) = τ (c.1, c.2.1, z))
    (htail : InOccupiedLowerTail σ c) : InOccupiedLowerTail τ c := by
  rcases htail with ⟨x, L, hx, hy, hz, htrue⟩
  refine ⟨x, L, hx, hy, hz, ?_⟩
  intro z hzL
  have hcol : σ (x.1, x.2, z) = τ (x.1, x.2, z) := by
    rw [← hx, ← hy]
    exact hcolumn z
  rw [← hcol]
  exact htrue z hzL

private theorem interfaceVacantTailTransfer {σ τ : Cube → Bool} {c : Cube}
    (hcolumn : ∀ z, σ (c.1, c.2.1, z) = τ (c.1, c.2.1, z))
    (htail : InVacantUpperTail σ c) : InVacantUpperTail τ c := by
  rcases htail with ⟨x, L, hx, hy, hz, hfalse⟩
  refine ⟨x, L, hx, hy, hz, ?_⟩
  intro z hzL
  have hcol : σ (x.1, x.2, z) = τ (x.1, x.2, z) := by
    rw [← hx, ← hy]
    exact hcolumn z
  rw [← hcol]
  exact hfalse z hzL

private theorem interfacePlaneNoBubble_to_isBubbleFree {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {σ : Cube → Bool} (hcfg : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hnb : PlaneNoBubble σ) : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ := by
  intro c
  by_cases hc : σ c = true
  · obtain ⟨d, hp, ht⟩ := hnb.2.1 c hc
    obtain ⟨e, he, hs⟩ := occupiedTailPath_to_bottomSlab hp ht n Θ₁ Θ₂ M
    exact ⟨e, interfaceOccupiedPath_to_bubblePath hc he, by simpa [hc] using hs⟩
  · have hc' : σ c = false := Bool.eq_false_of_not_eq_true hc
    obtain ⟨d, hp, ht⟩ := hnb.2.2 c hc'
    obtain ⟨e, he, hs⟩ := vacantTailPath_to_topSlab hp ht n Θ₁ Θ₂ M
    exact ⟨e, interfaceVacantPath_to_bubblePath hc' he, by simpa [hc'] using hs⟩

/-- A single direction-2 defect can be repatched over any SOS graph that agrees with its old
reference throughout the two-square support neighborhood. The proof uses the first-exit path
test, with no bound on transition heights (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceRebaseVerticalDefect_admissible {n Θ₁ Θ₂ : ℕ+}
    {hNew : Square → ℤ}
    (oldReference : Cube → Bool)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 oldReference)
    (hNewConfig : ∃ M : ℕ, sosSpin hNew ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hLocal : ∀ c : Cube,
      axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 d.support) →
        oldReference c = sosSpin hNew c) :
    ∃ M : ℕ,
      rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 oldReference))
        (sosPositiveLocality_singletonSeparated d) (sosSpin hNew) ∈
          TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
      TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M
        (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 oldReference))
          (sosPositiveLocality_singletonSeparated d) (sosSpin hNew)) := by
  let τ : Cube → Bool := rebaseAxisDefectPatch
    ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 oldReference))
    (sosPositiveLocality_singletonSeparated d) (sosSpin hNew)
  obtain ⟨Mτ, hτ⟩ := rebaseAxisDefectPatch_periodic
    ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 oldReference))
    (sosPositiveLocality_singletonSeparated d)
    ⟨sosSpin hNew, hNewConfig⟩
  have hτ' : τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ Mτ := by
    simpa [τ] using hτ
  have hOldNB : PlaneNoBubble d.configuration := by
    exact interfaceBubbleFree_planeNoBubble d.periodicBubbleFree.choose
      d.configuration d.periodicBubbleFree.choose_spec.1 d.periodicBubbleFree.choose_spec.2
  have hOldEqOff (c : Cube) (hc : axisPlanePoint 2 c ∉ axisSupportLift 2 d.support) :
      d.configuration c = oldReference c := by
    have hnot : squareOfCube c ∉ axisDefectSupport 2 d.configuration oldReference := by
      rw [d.supportLiftEq]
      simpa [axisPlanePoint, squareOfCube] using hc
    have hfiber : axisDefectSupport.axisFiber 2 d.configuration (squareOfCube c) =
        axisDefectSupport.axisFiber 2 oldReference (squareOfCube c) := by
      change ¬ (axisDefectSupport.axisFiber 2 d.configuration (squareOfCube c) ≠
        axisDefectSupport.axisFiber 2 oldReference (squareOfCube c)) at hnot
      exact not_ne_iff.mp hnot
    have hval := congrFun hfiber c.2.2
    simpa [axisDefectSupport.axisFiber, axisDefectSupport.axisFiberBase,
      fiber, setCubeCoord, squareOfCube, axisPlanePoint] using hval
  have hτOn (c : Cube) (hc : axisPlanePoint 2 c ∈ axisSupportLift 2 d.support) :
      τ c = d.configuration c := by
    exact rebaseAxisDefectPatch_eq_on_support _ _ _ d (by simp) c hc
  have hτOffColumn (c : Cube) (hc : axisPlanePoint 2 c ∉ axisSupportLift 2 d.support) :
      ∀ z : ℤ, τ (c.1, c.2.1, z) = sosSpin hNew (c.1, c.2.1, z) := by
    intro z
    have hc' : axisPlanePoint 2 (c.1, c.2.1, z) ∉ axisSupportLift 2 d.support := by
      simpa [axisPlanePoint] using hc
    unfold τ rebaseAxisDefectPatch
    have hn : ¬ ∃ e ∈ ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 oldReference)),
        axisPlanePoint 2 (c.1, c.2.1, z) ∈ axisSupportLift 2 e.support := by
      rintro ⟨e, he, hs⟩
      have : e = d := Finset.mem_singleton.mp he
      subst e
      exact hc' hs
    exact if_neg hn
  have hτNB : PlaneNoBubble τ := by
    have hfiberEnds := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ Mτ τ hτ' 2
    have hverticalEnds : HasVerticalEnds τ := by
      intro x
      simpa [HasVerticalEnds, column, fiber, setCubeCoord] using
        hfiberEnds (x.1, x.2, 0)
    refine ⟨hverticalEnds, ?_, ?_⟩
    · intro c hc
      let D : Set Square := axisSupportLift 2 d.support
      have hpoint (x : Cube) (hx : squareOfCube x ∈ D) :
          axisPlanePoint 2 x ∈ axisSupportLift 2 d.support := by
        simpa [D, axisPlanePoint, squareOfCube] using hx
      by_cases hinside : squareOfCube c ∈ D
      · have hσc : d.configuration c = true := by rw [← hτOn c (hpoint c hinside)]; exact hc
        obtain ⟨z, hp, htail⟩ := hOldNB.2.1 c hσc
        have hsplit := interfaceSplitPathAtExit (R := fun x y =>
          d.configuration x = true ∧ d.configuration y = true ∧ TiltedIsing.StarAdj x y)
          (D := D) hinside hp
        rcases hsplit with ⟨pD, hzD⟩ | ⟨q, y, pD, hqD, hqy, hyD⟩
        · have pt := interfaceOccupiedPathWithin_transfer pD
            (fun x hx => (hτOn x (hpoint x hx)).symm)
          have hpτ := interfacePathWithin_forget pt
          have hcolumn : ∀ v : ℤ,
              d.configuration (z.1, z.2.1, v) = τ (z.1, z.2.1, v) := by
            intro v
            have hz : axisPlanePoint 2 (z.1, z.2.1, v) ∈ D := by
              change D (z.1, z.2.1) at hzD
              have hzD' : D (squareOfCube (z.1, z.2.1, v)) := by
                simpa [squareOfCube] using hzD
              exact hpoint (z.1, z.2.1, v) hzD'
            exact (hτOn (z.1, z.2.1, v) hz).symm
          exact ⟨z, hpτ, interfaceOccupiedTailTransfer hcolumn htail⟩
        · have hqSupport : squareOfCube q ∈ axisSupportLift 2 d.support := hpoint q hqD
          have hsq : squareOfCube y ∈ nbhd2 D := by
            obtain hproj | hproj := starAdj_squareProjection hqy.2.2
            · rw [← hproj]
              exact mem_nbhd2_of_sqStarDist_le hqSupport (by simp [sqStarDist_eq_supDist])
            · exact mem_nbhd2_of_sqStarDist_le hqSupport (by
                rw [sqStarDist_eq_supDist, (sqStarGraph.adj_symm hproj).2]
                decide)
          have hsq' : axisPlanePoint 2 y ∈ nbhd2 (axisSupportLift 2 d.support) := by
            simpa [D, axisPlanePoint, squareOfCube] using hsq
          have hbaseEq := hLocal y hsq'
          have hySupport : axisPlanePoint 2 y ∉ axisSupportLift 2 d.support := by
            change ¬ D (squareOfCube y)
            exact hyD
          have hσbase : d.configuration y = oldReference y := hOldEqOff y hySupport
          have hτbase : τ y = sosSpin hNew y := by
            exact hτOffColumn y hySupport y.2.2
          have hstep : τ q = true ∧ τ y = true ∧ TiltedIsing.StarAdj q y := by
            refine ⟨(hτOn q (hpoint q hqD)).trans hqy.1, ?_, hqy.2.2⟩
            calc
              τ y = sosSpin hNew y := hτbase
              _ = oldReference y := hbaseEq.symm
              _ = d.configuration y := hσbase.symm
              _ = true := hqy.2.1
          have pτD := interfacePathWithin_forget
            (interfaceOccupiedPathWithin_transfer pD
              (fun x hx => (hτOn x (hpoint x hx)).symm))
          have hpExit : OccupiedPath τ c y :=
            Relation.ReflTransGen.tail pτD hstep
          have hgraphTrue : sosSpin hNew y = true := by
            rw [← hτbase]
            exact hstep.2.1
          have hcol : ∀ v : ℤ, τ (y.1, y.2.1, v) = sosSpin hNew (y.1, y.2.1, v) :=
            hτOffColumn y hySupport
          have hgraphTail := sosSpin_occupiedTail hNew hgraphTrue
          have hτtail := interfaceOccupiedTailTransfer (fun v => (hcol v).symm) hgraphTail
          exact ⟨y, hpExit, hτtail⟩
      · have hcSupport : axisPlanePoint 2 c ∉ axisSupportLift 2 d.support := by
          simpa [D, axisPlanePoint, squareOfCube] using hinside
        have hcbase : sosSpin hNew c = true := by
          have hτbase : τ c = sosSpin hNew c := hτOffColumn c hcSupport c.2.2
          rw [← hτbase]
          exact hc
        have hcol := hτOffColumn c hcSupport
        exact ⟨c, .refl, interfaceOccupiedTailTransfer (fun v => (hcol v).symm)
          (sosSpin_occupiedTail hNew hcbase)⟩
    · intro c hc
      let D : Set Square := axisSupportLift 2 d.support
      have hpoint (x : Cube) (hx : squareOfCube x ∈ D) :
          axisPlanePoint 2 x ∈ axisSupportLift 2 d.support := by
        simpa [D, axisPlanePoint, squareOfCube] using hx
      by_cases hinside : squareOfCube c ∈ D
      · have hσc : d.configuration c = false := by rw [← hτOn c (hpoint c hinside)]; exact hc
        obtain ⟨z, hp, htail⟩ := hOldNB.2.2 c hσc
        have hsplit := interfaceSplitPathAtExit (R := fun x y =>
          d.configuration x = false ∧ d.configuration y = false ∧ TiltedIsing.StarAdj x y)
          (D := D) hinside hp
        rcases hsplit with ⟨pD, hzD⟩ | ⟨q, y, pD, hqD, hqy, hyD⟩
        · have pt := interfaceVacantPathWithin_transfer pD
            (fun x hx => (hτOn x (hpoint x hx)).symm)
          have hpτ := interfacePathWithin_forget pt
          have hcolumn : ∀ v : ℤ,
              d.configuration (z.1, z.2.1, v) = τ (z.1, z.2.1, v) := by
            intro v
            have hz : axisPlanePoint 2 (z.1, z.2.1, v) ∈ D := by
              change D (z.1, z.2.1) at hzD
              have hzD' : D (squareOfCube (z.1, z.2.1, v)) := by
                simpa [squareOfCube] using hzD
              exact hpoint (z.1, z.2.1, v) hzD'
            exact (hτOn (z.1, z.2.1, v) hz).symm
          exact ⟨z, hpτ, interfaceVacantTailTransfer hcolumn htail⟩
        · have hqSupport : squareOfCube q ∈ axisSupportLift 2 d.support := hpoint q hqD
          have hsq : squareOfCube y ∈ nbhd2 D := by
            obtain hproj | hproj := starAdj_squareProjection hqy.2.2
            · rw [← hproj]
              exact mem_nbhd2_of_sqStarDist_le hqSupport (by simp [sqStarDist_eq_supDist])
            · exact mem_nbhd2_of_sqStarDist_le hqSupport (by
                rw [sqStarDist_eq_supDist, (sqStarGraph.adj_symm hproj).2]
                decide)
          have hsq' : axisPlanePoint 2 y ∈ nbhd2 (axisSupportLift 2 d.support) := by
            simpa [D, axisPlanePoint, squareOfCube] using hsq
          have hbaseEq := hLocal y hsq'
          have hySupport : axisPlanePoint 2 y ∉ axisSupportLift 2 d.support := by
            change ¬ D (squareOfCube y)
            exact hyD
          have hσbase : d.configuration y = oldReference y := hOldEqOff y hySupport
          have hτbase : τ y = sosSpin hNew y := by
            exact hτOffColumn y hySupport y.2.2
          have hstep : τ q = false ∧ τ y = false ∧ TiltedIsing.StarAdj q y := by
            refine ⟨(hτOn q (hpoint q hqD)).trans hqy.1, ?_, hqy.2.2⟩
            calc
              τ y = sosSpin hNew y := hτbase
              _ = oldReference y := hbaseEq.symm
              _ = d.configuration y := hσbase.symm
              _ = false := hqy.2.1
          have pτD := interfacePathWithin_forget
            (interfaceVacantPathWithin_transfer pD
              (fun x hx => (hτOn x (hpoint x hx)).symm))
          have hpExit : VacantPath τ c y := Relation.ReflTransGen.tail pτD hstep
          have hgraphFalse : sosSpin hNew y = false := by
            rw [← hτbase]
            exact hstep.2.1
          have hcol : ∀ v : ℤ, τ (y.1, y.2.1, v) = sosSpin hNew (y.1, y.2.1, v) :=
            hτOffColumn y hySupport
          have hgraphTail := sosSpin_vacantTail hNew hgraphFalse
          have hτtail := interfaceVacantTailTransfer (fun v => (hcol v).symm) hgraphTail
          exact ⟨y, hpExit, hτtail⟩
      · have hcSupport : axisPlanePoint 2 c ∉ axisSupportLift 2 d.support := by
          simpa [D, axisPlanePoint, squareOfCube] using hinside
        have hcbase : sosSpin hNew c = false := by
          have hτbase : τ c = sosSpin hNew c := hτOffColumn c hcSupport c.2.2
          rw [← hτbase]
          exact hc
        have hcol := hτOffColumn c hcSupport
        exact ⟨c, .refl, interfaceVacantTailTransfer (fun v => (hcol v).symm)
          (sosSpin_vacantTail hNew hcbase)⟩
  exact ⟨Mτ, hτ', interfacePlaneNoBubble_to_isBubbleFree hτ' hτNB⟩

/-- Every retained vertical defect rebases to a valid direction-2 SOS defect over the lower
history recomputed after whole-component deletion (the proof of Lemma 3.24 [`lem:interface-components`]). -/
noncomputable def interfaceComponents_rebaseRetainedVerticalDefect
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (d : ↥X.verticalDefects)
    (hkeep : keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inr d))) :
    AxisTorusDefect n Θ₁ Θ₂ 2 (interfaceRestrictedOutput X.lower X.verticalDefects keep) := by
  let h' : twoStepHistory n Θ₁ Θ₂ φ hφ :=
    Classical.choose (interfaceComponents_lowerDeletion X keep)
  have h'fields := Classical.choose_spec (interfaceComponents_lowerDeletion X keep)
  have hfinal : h'.finalSurface = interfaceRestrictedOutput X.lower X.verticalDefects keep :=
    h'fields.2.2.2.1
  let ref : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨h'.finalSurface, h'.finalPeriodic⟩
  have hnewSpin : sosSpin (interfaceLowerHistoryReference h').val = ref.val :=
    interfaceLowerHistoryReference_spin h'
  have holdSpin : sosSpin (interfaceLowerHistoryReference X.lower).val = X.lower.finalSurface :=
    interfaceLowerHistoryReference_spin X.lower
  have hlocal (c : Cube) (hc : axisPlanePoint 2 c ∈
      axisSupportLift 2 d.val.support) :
      X.lower.finalSurface c = ref.val c := by
    have hnb : axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 d.val.support) :=
      mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist])
    have heq := (interfaceRestrictedLower_neighborhood_eq X.lower X.verticalDefects keep
      d hkeep (c.1, c.2.1) hnb c.2.2).2
    change X.lower.finalSurface c = h'.finalSurface c
    rw [hfinal]
    exact heq.symm
  have hlocalGraph (c : Cube) (hc : axisPlanePoint 2 c ∈
      nbhd2 (axisSupportLift 2 d.val.support)) :
      sosSpin (interfaceLowerHistoryReference X.lower).val c =
        sosSpin (interfaceLowerHistoryReference h').val c := by
    calc
      sosSpin (interfaceLowerHistoryReference X.lower).val c = X.lower.finalSurface c :=
        congrFun holdSpin c
      _ = interfaceRestrictedOutput X.lower X.verticalDefects keep c :=
        (interfaceRestrictedLower_neighborhood_eq X.lower X.verticalDefects keep
          d hkeep (c.1, c.2.1) hc c.2.2).2.symm
      _ = h'.finalSurface c := congrFun hfinal.symm c
      _ = sosSpin (interfaceLowerHistoryReference h').val c :=
        (congrFun hnewSpin c).symm
  have hNewConfig : ∃ M : ℕ,
      sosSpin (interfaceLowerHistoryReference h').val ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    exact ⟨ref.property.choose, by simpa [hnewSpin] using ref.property.choose_spec⟩
  have hTransportLocal : ∀ c : Cube,
      axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 d.val.support) →
        X.lower.finalSurface c =
          sosSpin (interfaceLowerHistoryReference h').val c := by
    intro c hc
    calc
      X.lower.finalSurface c = sosSpin (interfaceLowerHistoryReference X.lower).val c :=
        (congrFun holdSpin c).symm
      _ = sosSpin (interfaceLowerHistoryReference h').val c := hlocalGraph c hc
  have hadmHeight := @interfaceRebaseVerticalDefect_admissible n Θ₁ Θ₂
    (interfaceLowerHistoryReference h').val X.lower.finalSurface d.val hNewConfig
    hTransportLocal
  have hfix : tetris 2 ref.val = ref.val :=
    tetris_eq_self_of_antitone 2 ref.val
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ ref.property.choose ref.val
        ref.property.choose_spec 2) h'.finalSos
  have hloc : ∀ c : Cube,
      (QuotientAddGroup.mk (axisPlanePoint 2 c) : AxisSquareTorus n Θ₁ Θ₂ 2) ∈ d.val.support →
        X.lower.finalSurface c = ref.val c := by
    intro c hc
    change axisPlanePoint 2 c ∈ axisSupportLift 2 d.val.support at hc
    apply hlocal c
    exact hc
  have hadm : ∃ M : ℕ,
      rebaseAxisDefectPatch ({d.val} : Finset
        (AxisTorusDefect n Θ₁ Θ₂ 2 X.lower.finalSurface))
        (sosPositiveLocality_singletonSeparated d.val) ref.val ∈
          TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
      TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M
        (rebaseAxisDefectPatch ({d.val} : Finset
          (AxisTorusDefect n Θ₁ Θ₂ 2 X.lower.finalSurface))
          (sosPositiveLocality_singletonSeparated d.val) ref.val) := by
    simpa [hnewSpin] using hadmHeight
  have hDef := sosPositiveLocality_rebaseDefect d.val ref hfix hloc hadm
  simpa [ref, hfinal] using hDef

end TiltedIsing.Impl.Interface

end

/-!
## Retained vertical defect over the recomputed reference

### First-exit admissibility helper

```lean
theorem interfaceRebaseVerticalDefect_admissible {n Θ₁ Θ₂ : ℕ+}
    {hNew : Square → ℤ}
    (oldReference : Cube → Bool)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 oldReference)
    (hNewConfig : ∃ M : ℕ,
      sosSpin hNew ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hLocal : ∀ c : Cube,
      axisPlanePoint 2 c ∈ nbhd2 (axisSupportLift 2 d.support) →
        oldReference c = sosSpin hNew c) :
    ∃ M : ℕ,
      rebaseAxisDefectPatch ({d} : Finset
        (AxisTorusDefect n Θ₁ Θ₂ 2 oldReference))
        (sosPositiveLocality_singletonSeparated d) (sosSpin hNew) ∈
          TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
      TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M
        (rebaseAxisDefectPatch ({d} : Finset
          (AxisTorusDefect n Θ₁ Θ₂ 2 oldReference))
          (sosPositiveLocality_singletonSeparated d) (sosSpin hNew))
```

* Fixed transverse periods: `n Θ₁ Θ₂`; `hNew` is the recomputed SOS height.
* Old reference and defect: `oldReference` and `d`, with no additional hypothesis on the defect.
* New graph carrier: `hNewConfig` supplies its finite tilted-cylinder membership.
* Local agreement: `hLocal` is derived at each caller from retained-neighborhood equality.
* Conclusion: the singleton repatch has a finite-cylinder configuration and no-bubble proof.
* Proof method: split a same-sign path at its first exit from the defect support, then continue
  along the new graph's vertical tail (the proof of Lemma 3.24 [`lem:interface-components`]).

### Retained defect over the recomputed reference

```lean
noncomputable def interfaceComponents_rebaseRetainedVerticalDefect
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (d : ↥X.verticalDefects)
    (hkeep : keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inr d))) :
    AxisTorusDefect n Θ₁ Θ₂ 2 (interfaceRestrictedOutput X.lower X.verticalDefects keep)
```

* Original fixed reference and periods: `X` and the implicit `φ hφ n Θ₁ Θ₂`.
* Selected whole component: `keep`; `hkeep` says the original vertical defect `d` is retained.
* Recomputed second-stage reference: the target is exactly `interfaceRestrictedOutput`.
* Source conclusion: the old defect becomes a valid third-stage SOS defect over the recomputed
  reference, preserving its quotient support and connectedness by `sosPositiveLocality_rebaseDefect`.
* No added premise: local reference agreement is derived from the retained two-square-neighborhood
  identity, and no-bubble is transported by the first-exit proof.

-/
