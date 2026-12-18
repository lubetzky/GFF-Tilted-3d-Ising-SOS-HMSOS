-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PeriodicFiberPressureBound
public import TiltedIsing.Impl.Sos.AxisQuotientBridge
public import TiltedIsing.Impl.Sos.HistoryFootprint
public import TiltedIsing.Impl.Sos.PositiveBudgetSetWindow
public import TiltedIsing.Impl.Interface.ReplacementPatchCarrier

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical

private noncomputable instance outerFaceSitesFintype (Q : FiniteTransverseQuotient) :
    Fintype (TransverseQuotientSites Q) := by
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  exact Fintype.ofFinite _

private noncomputable instance outerFaceEdgesFintype (Q : FiniteTransverseQuotient) :
    Fintype (QuotientEdgeOrbit Q) := inferInstance

private theorem outerUnitVec_direction (j : Fin 2) :
    TiltedIsing.unitVec (⟨j.val, by omega⟩ : Fin 3) =
      ((quotientDirectionVector j).1, (quotientDirectionVector j).2, 0) := by
  fin_cases j <;> rfl

variable (n Θ₁ Θ₂ : ℕ+) (M : ℕ)

private noncomputable abbrev OuterRef (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :=
  periodicFiberPressureQuotient n Θ₁ Θ₂

private noncomputable abbrev OuterHeight (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :=
  periodicFiberPressureHeight n Θ₁ Θ₂ M φ

/-- The graph of an outer monotone SOS reference after rotating its x₁ sorting axis to the
vertical coordinate is exactly its charge graph (eq. (2.10) [`eq:fiber-truncation`]; the proof of Proposition 3.8 [`prop:periodic-fiber`]). -/
theorem sosOuterRotatedReference_eq_graph
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :
    axisRotatedConfig 0 φ.1 = sosSpin (t1SortingFiberHeight φ.1) := by
  funext c
  rcases c with ⟨x, y, z⟩
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ.1 φ.2.1 0
  let ω := fiber 0 φ.1 (0, x, y)
  have hω : HasEnds ω := hends (0, x, y)
  have hanti : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro k
    have hk := φ.2.2.1 (k, x, y)
    simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hk)
  have hsorted := sorted_unique ω hω ω hω hanti rfl
  have hval := congrFun hsorted z
  change φ.1 (z, x, y) = decide (z < t1SortingFiberHeight φ.1 (x, y))
  change φ.1 (z, x, y) = decide (z < t1SortingFiberHeight φ.1 (x, y))
  exact hval

private theorem outerRotate_step (j : Fin 3) (c : Cube) :
    axisUnrotateCube 0 (stepCube c j) =
      stepCube (axisUnrotateCube 0 c)
        (match j.val with | 0 => 1 | 1 => 2 | _ => 0) := by
  rcases c with ⟨x, y, z⟩
  fin_cases j <;> rfl

private theorem sosOuterRotatedReference_antitone
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :
    IsMonotoneSurface (axisRotatedConfig 0 φ.1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    change φ.1 (axisUnrotateCube 0 (stepCube c 0)) ≤
      φ.1 (axisUnrotateCube 0 c)
    rw [outerRotate_step]
    exact φ.2.2.2.1 _
  · intro c
    change φ.1 (axisUnrotateCube 0 (stepCube c 1)) ≤
      φ.1 (axisUnrotateCube 0 c)
    rw [outerRotate_step]
    exact φ.2.2.2.2 _
  · intro c
    change φ.1 (axisUnrotateCube 0 (stepCube c 2)) ≤
      φ.1 (axisUnrotateCube 0 c)
    rw [outerRotate_step]
    exact φ.2.2.1 _

private theorem sosOuterReferenceFace_sidePattern
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M)
    (f : OrientedReferenceFace)
    (hf : f ∈ orientedReferenceFaces (sosSpin (t1SortingFiberHeight φ.1))) :
    f.2 = true ∧
      sosSpin (t1SortingFiberHeight φ.1) f.1.1 = true ∧
      sosSpin (t1SortingFiberHeight φ.1)
          (f.1.1 + TiltedIsing.unitVec f.1.2) = false := by
  have hmono := sosOuterRotatedReference_antitone n Θ₁ Θ₂ M φ
  have hgraph := sosOuterRotatedReference_eq_graph n Θ₁ Θ₂ M φ
  rcases f with ⟨⟨c, i⟩, side⟩
  rcases hf with ⟨hface, hside⟩
  change sosSpin (t1SortingFiberHeight φ.1) c ≠
    sosSpin (t1SortingFiberHeight φ.1) (c + TiltedIsing.unitVec i) at hface
  change sosSpin (t1SortingFiberHeight φ.1) c = side at hside
  have hstep : sosSpin (t1SortingFiberHeight φ.1)
      (c + TiltedIsing.unitVec i) ≤
      sosSpin (t1SortingFiberHeight φ.1) c := by
    rcases hmono with ⟨hm0, hm1, hm2⟩
    fin_cases i
    · have h := hm0 c
      rw [hgraph] at h
      simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord,
        TiltedIsing.unitVec, Prod.add_def] using h
    · have h := hm1 c
      rw [hgraph] at h
      simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord,
        TiltedIsing.unitVec, Prod.add_def] using h
    · have h := hm2 c
      rw [hgraph] at h
      simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord,
        TiltedIsing.unitVec, Prod.add_def] using h
  have hsideTrue : side = true := by
    by_contra hnot
    have hsideFalse : side = false := Bool.eq_false_of_not_eq_true hnot
    have hbad : sosSpin (t1SortingFiberHeight φ.1)
        (c + TiltedIsing.unitVec i) ≤ false := by
      simpa [hside, hsideFalse] using hstep
    have hupper : sosSpin (t1SortingFiberHeight φ.1)
        (c + TiltedIsing.unitVec i) = false := by
      by_cases hv : sosSpin (t1SortingFiberHeight φ.1)
          (c + TiltedIsing.unitVec i) = true
      · have hbad' : (true : Bool) ≤ false := by
          simpa [hside, hsideFalse, hv] using hstep
        change (true = true → false = true) at hbad'
        have hfalse : (false : Bool) = true := hbad' rfl
        cases hfalse
      · exact Bool.eq_false_of_not_eq_true hv
    exact hface (hside.trans (hsideFalse.trans hupper.symm))
  have hupperFalse : sosSpin (t1SortingFiberHeight φ.1)
      (c + TiltedIsing.unitVec i) = false := by
    by_contra hnot
    have hu : sosSpin (t1SortingFiberHeight φ.1)
        (c + TiltedIsing.unitVec i) = true :=
      Bool.eq_true_of_not_eq_false hnot
    exact hface ((hside.trans hsideTrue).trans hu.symm)
  exact ⟨hsideTrue, hside.trans hsideTrue, hupperFalse⟩

/-- The outer reference height decreases along each of its two positive transverse edge
directions, because the source reference is monotone in x₂ and x₃. -/
theorem sosOuterReferenceHeight_antitone
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M)
    (x : Square) (j : Fin 2) :
    t1SortingFiberHeight φ.1 (x + quotientDirectionVector j) ≤
      t1SortingFiberHeight φ.1 x := by
  have hend := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ.1 φ.2.1 0
  by_cases hj : j.val = 0
  · have hdir : quotientDirectionVector j = (1, 0) := by
      simp [quotientDirectionVector, hj]
    have hcharge := charge_mono (fiber 0 φ.1 (0, x.1 + 1, x.2))
      (fiber 0 φ.1 (0, x.1, x.2)) (hend (0, x.1 + 1, x.2))
      (hend (0, x.1, x.2)) (by
        intro z
        have hz := φ.2.2.2.1 (z, x.1, x.2)
        simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hz)
    simpa [t1SortingFiberHeight, hdir, Prod.add_def, fiber] using hcharge
  · have hj' : j.val = 1 := by omega
    have hdir : quotientDirectionVector j = (0, 1) := by
      simp [quotientDirectionVector, hj']
    have hcharge := charge_mono (fiber 0 φ.1 (0, x.1, x.2 + 1))
      (fiber 0 φ.1 (0, x.1, x.2)) (hend (0, x.1, x.2 + 1))
      (hend (0, x.1, x.2)) (by
        intro z
        have hz := φ.2.2.2.2 (z, x.1, x.2)
        simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hz)
    simpa [t1SortingFiberHeight, hdir, Prod.add_def, fiber] using hcharge

/-- The canonical graph face represented by a quotient dot or arrow occurrence. -/
noncomputable def sosOuterPlaquetteFace
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M)
    (q : QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ M φ)) : OrientedReferenceFace := by
  classical
  let Q := periodicFiberPressureQuotient n Θ₁ Θ₂
  let h := periodicFiberPressureHeight n Θ₁ Θ₂ M φ
  cases q with
  | dot v =>
      let x := quotientSiteRepresentative Q v
      exact (((x.1, x.2, h.1 x - 1), 2), true)
  | arrow a =>
      let e := a.1
      let k := a.2
      let x := (quotientEdgeLift Q e).1
      let y := (quotientEdgeLift Q e).2
      exact (((x.1, x.2, h.1 y + (k.1 : ℤ)), ⟨e.2.1, by omega⟩), true)

/-- Every quotient dot and arrow occurrence is the projection of a physical reference face of
the rotated outer surface. -/
theorem sosOuterPlaquetteFace_mem
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M)
    (q : QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ M φ)) :
    sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q ∈
      orientedReferenceFaces (sosSpin (t1SortingFiberHeight φ.1)) := by
  classical
  let Q := periodicFiberPressureQuotient n Θ₁ Θ₂
  let h := periodicFiberPressureHeight n Θ₁ Θ₂ M φ
  cases q with
  | dot v =>
      let x := quotientSiteRepresentative Q v
      have hlt : h.1 x - 1 < h.1 x := by omega
      change IsReferencePlaquette (sosSpin h.1)
          ((x.1, x.2, h.1 x - 1), 2) ∧
        sosSpin h.1 (x.1, x.2, h.1 x - 1) = true
      simp [IsReferencePlaquette, sosOuterPlaquetteFace, sosSpin,
        TiltedIsing.unitVec, hlt]
  | arrow a =>
      let e := a.1
      let k := a.2
      let x := (quotientEdgeLift Q e).1
      let y := (quotientEdgeLift Q e).2
      let g : Square → ℤ := t1SortingFiberHeight φ.1
      have hxy := sosOuterReferenceHeight_antitone n Θ₁ Θ₂ M φ x e.2
      have hy : y = x + quotientDirectionVector e.2 := by
        simp [x, y, quotientEdgeLift]
      have hnonneg : 0 ≤ g x - g y := sub_nonneg.mpr (by
        simpa [g, hy] using hxy)
      have hlen : Int.natAbs (g y - g x) = (g x - g y).toNat := by
        have hh : g y - g x = -(g x - g y) := by ring
        have hnatAbsCast : (Int.natAbs (g x - g y) : ℤ) = g x - g y :=
          Int.natAbs_of_nonneg hnonneg
        have htoNatCast : ((g x - g y).toNat : ℤ) = g x - g y :=
          Int.toNat_of_nonneg hnonneg
        have hnatEq : Int.natAbs (g x - g y) = (g x - g y).toNat := by
          exact_mod_cast hnatAbsCast.trans htoNatCast.symm
        rw [hh, Int.natAbs_neg]
        exact hnatEq
      have hkNat : k.val < (g x - g y).toNat := by
        have hkBound : k.val < Int.natAbs (g y - g x) := by
          simpa [g, x, y, quotientEdgeLift, periodicFiberPressureHeight,
            periodicHmsosFiberReferenceHeight] using k.2
        simpa [hlen] using hkBound
      have hk : (k.1 : ℤ) < h.1 x - h.1 y := by
        have hkCast : (k.val : ℤ) < (g x - g y).toNat := by exact_mod_cast hkNat
        have hkCast' : (k.val : ℤ) < g x - g y := by
          simpa [Int.toNat_of_nonneg hnonneg] using hkCast
        have hfg : h.1 = g := by rfl
        simpa [hfg] using hkCast'
      have hlo : h.1 y ≤ h.1 y + (k.1 : ℤ) := by omega
      have hhi : h.1 y + (k.1 : ℤ) < h.1 x := by omega
      change IsReferencePlaquette (sosSpin h.1)
          (((x.1, x.2, h.1 y + (k.1 : ℤ)), ⟨e.2.1, by omega⟩)) ∧
        sosSpin h.1 (x.1, x.2, h.1 y + (k.1 : ℤ)) = true
      have hdir := outerUnitVec_direction e.2
      have hfg : h.1 = g := by rfl
      have hlo' : g y ≤ g y + (k.1 : ℤ) := by simpa [hfg] using hlo
      have hhi' : g y + (k.1 : ℤ) < g x := by simpa [hfg] using hhi
      have hupper :
          (x.1 + (quotientDirectionVector e.2).1,
            x.2 + (quotientDirectionVector e.2).2) = y := by
        simpa [Prod.add_def] using hy.symm
      have hface : IsReferencePlaquette (sosSpin g)
          ((x.1, x.2, g y + (k.1 : ℤ)), ⟨e.2.1, by omega⟩) := by
        unfold IsReferencePlaquette
        rw [hdir]
        simp [sosSpin, Prod.add_def, hupper, hhi', not_lt.mpr hlo']
      have hside : sosSpin (h.1) (x.1, x.2, h.1 y + (k.1 : ℤ)) = true := by
        simpa [hfg] using (show sosSpin g
            (x.1, x.2, g y + (k.1 : ℤ)) = true by
          simp [sosSpin, hhi'])
      exact ⟨by simpa [sosOuterPlaquetteFace, hfg] using hface,
        by simpa [hfg] using hside⟩

/-- The physical orbit of the common-lift face represented by an outer quotient dot or arrow.
The carrier is in the rotated `(x₂,x₃;x₁)` coordinates, so this is also the orbit carrier
used by the outer-history footprints (Definition 3.14 [`def:history-footprint`]; the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
noncomputable def sosOuterPlaquetteOrbit
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M)
    (q : QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ M φ)) :
    QuotientOrientedFace (periodicFiberPressureQuotient n Θ₁ Θ₂) :=
  quotientOrientedFace (periodicFiberPressureQuotient n Θ₁ Θ₂)
    (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q)

/-- Every mapped quotient reference plaquette is an actual physical orbit of the reference graph.
-/
theorem sosOuterPlaquetteOrbit_mem
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M)
    (q : QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ M φ)) :
    sosOuterPlaquetteOrbit n Θ₁ Θ₂ M φ q ∈
      quotientOrientedReferenceFaces (periodicFiberPressureQuotient n Θ₁ Θ₂)
        (periodicFiberPressureHeight n Θ₁ Θ₂ M φ) := by
  exact ⟨sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q,
    sosOuterPlaquetteFace_mem n Θ₁ Θ₂ M φ q, rfl⟩

private theorem outerPhysicalPeriod_of_faceOrbit_eq
    (Q : FiniteTransverseQuotient) (c d : Cube)
    (h : (QuotientAddGroup.mk c : PhysicalQuotientCarrier Q) =
      QuotientAddGroup.mk d) :
    ∃ p : Q.periods, c - d = quotientPhysicalPeriod Q p := by
  have hmem : c - d ∈ quotientPhysicalPeriods Q :=
    QuotientAddGroup.eq_iff_sub_mem.mp h
  change c - d ∈ Set.range (quotientPhysicalPeriodHom Q) at hmem
  rcases hmem with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  change quotientPhysicalPeriod Q p = c - d at hp
  exact hp.symm

private theorem outerFaceOrbit_transverseClasses_eq
    (Q : FiniteTransverseQuotient) (c d : Cube)
    (h : (QuotientAddGroup.mk c : PhysicalQuotientCarrier Q) =
      QuotientAddGroup.mk d) :
    (QuotientAddGroup.mk (c.1, c.2.1) : Square ⧸ Q.periods) =
      QuotientAddGroup.mk (d.1, d.2.1) := by
  obtain ⟨p, hp⟩ := outerPhysicalPeriod_of_faceOrbit_eq Q c d h
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  have hxy : (c.1 - d.1, c.2.1 - d.2.1) = p.1 := by
    have hfst := congrArg (fun z : Cube => z.1) hp
    have hsnd := congrArg (fun z : Cube => z.2.1) hp
    exact Prod.ext (by simpa [quotientPhysicalPeriod] using hfst)
      (by simpa [quotientPhysicalPeriod] using hsnd)
  change (c.1 - d.1, c.2.1 - d.2.1) ∈ Q.periods
  rw [hxy]
  exact p.property

/-- The finite transverse reference plaquette carrier projects injectively to physical oriented
face orbits. The offset condition rules out a period parallel to the sorting axis, which is what
makes every arrow level a unique face orbit (Lemma 2.15 [`lem:quotient-one-step`]).
-/
theorem sosOuterPlaquetteOrbit_injective
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :
    Function.Injective (sosOuterPlaquetteOrbit n Θ₁ Θ₂ M φ) := by
  classical
  let Q := periodicFiberPressureQuotient n Θ₁ Θ₂
  let h := periodicFiberPressureHeight n Θ₁ Θ₂ M φ
  intro q r horbit
  have hbase :
      (QuotientAddGroup.mk (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q).1.1 :
        PhysicalQuotientCarrier Q) =
        QuotientAddGroup.mk (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ r).1.1 :=
    congrArg (fun z : QuotientOrientedFace Q => z.1.1) horbit
  have haxis : (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q).1.2 =
      (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ r).1.2 :=
    congrArg (fun z : QuotientOrientedFace Q => z.1.2) horbit
  cases q with
  | dot v =>
    cases r with
    | dot w =>
      have hclass := outerFaceOrbit_transverseClasses_eq Q
        ((quotientSiteRepresentative Q v).1, (quotientSiteRepresentative Q v).2,
          (periodicFiberPressureHeight n Θ₁ Θ₂ M φ).1
            (quotientSiteRepresentative Q v) - 1)
        ((quotientSiteRepresentative Q w).1, (quotientSiteRepresentative Q w).2,
          (periodicFiberPressureHeight n Θ₁ Θ₂ M φ).1
            (quotientSiteRepresentative Q w) - 1) (by
            simpa [Q, sosOuterPlaquetteOrbit, sosOuterPlaquetteFace,
              quotientOrientedFace] using hbase)
      have hvw : v = w := by
        rw [← quotientSiteRepresentative_spec Q v,
          ← quotientSiteRepresentative_spec Q w]
        exact hclass
      subst w
      rfl
    | arrow a =>
      have hval := congrArg Fin.val haxis
      simp [sosOuterPlaquetteFace] at hval
      have hdir := a.1.2.isLt
      omega
  | arrow a =>
    cases r with
    | dot v =>
      have hval := congrArg Fin.val haxis
      simp [sosOuterPlaquetteFace] at hval
      have hdir := a.1.2.isLt
      omega
    | arrow b =>
      rcases a with ⟨e, k⟩
      rcases b with ⟨f, l⟩
      have hdir : e.2 = f.2 := by
        apply Fin.ext
        have hval := congrArg Fin.val haxis
        simpa [sosOuterPlaquetteFace] using hval
      have htail : e.1 = f.1 := by
        have hclass := outerFaceOrbit_transverseClasses_eq Q
          ((sosOuterPlaquetteFace n Θ₁ Θ₂ M φ (.arrow ⟨e, k⟩)).1.1)
          ((sosOuterPlaquetteFace n Θ₁ Θ₂ M φ (.arrow ⟨f, l⟩)).1.1) (by
              simpa [Q, sosOuterPlaquetteOrbit, sosOuterPlaquetteFace,
                quotientOrientedFace] using hbase)
        have hrep :
            (QuotientAddGroup.mk (quotientSiteRepresentative Q e.1) :
              TransverseQuotientSites Q) =
              QuotientAddGroup.mk (quotientSiteRepresentative Q f.1) := by
          simpa [sosOuterPlaquetteFace, quotientEdgeLift] using hclass
        exact (quotientSiteRepresentative_spec Q e.1).symm.trans
          (hrep.trans (quotientSiteRepresentative_spec Q f.1))
      have hef : e = f := Prod.ext htail hdir
      subst f
      have hperiod := outerPhysicalPeriod_of_faceOrbit_eq Q
        ((sosOuterPlaquetteFace n Θ₁ Θ₂ M φ (.arrow ⟨e, k⟩)).1.1)
        ((sosOuterPlaquetteFace n Θ₁ Θ₂ M φ (.arrow ⟨e, l⟩)).1.1) (by
          simpa [Q, sosOuterPlaquetteOrbit, sosOuterPlaquetteFace,
            quotientOrientedFace] using hbase)
      rcases hperiod with ⟨p, hp⟩
      have hp₁ : p.1.1 = 0 := by
        have hh := congrArg (fun z : Cube => z.1) hp
        have hh' : (quotientPhysicalPeriod Q p).1 = 0 := by
          simpa [sosOuterPlaquetteFace, quotientEdgeLift] using hh.symm
        simpa [quotientPhysicalPeriod] using hh'
      have hp₂ : p.1.2 = 0 := by
        have hh := congrArg (fun z : Cube => z.2.1) hp
        have hh' : (quotientPhysicalPeriod Q p).2.1 = 0 := by
          simpa [sosOuterPlaquetteFace, quotientEdgeLift] using hh.symm
        simpa [quotientPhysicalPeriod] using hh'
      have hpzero := quotientPhysicalPeriod_eq_zero_of_transverse_eq_zero Q p hp₁ hp₂
      have hlevel : k.val = l.val := by
        have hh := congrArg (fun z : Cube => z.2.2) hp
        have hoffset : Q.heightOffset p = 0 := by
          have hpz := congrArg (fun z : Cube => z.2.2) hpzero
          simpa [quotientPhysicalPeriod] using hpz
        have hdiff :
            ((periodicFiberPressureHeight n Θ₁ Θ₂ M φ).1
                (quotientEdgeLift Q e).2 + (k.val : ℤ)) -
              ((periodicFiberPressureHeight n Θ₁ Θ₂ M φ).1
                (quotientEdgeLift Q e).2 + (l.val : ℤ)) = Q.heightOffset p := by
          simpa [sosOuterPlaquetteFace, quotientEdgeLift, quotientPhysicalPeriod] using hh
        rw [hoffset] at hdiff
        omega
      exact congrArg QuotientReferencePlaquette.arrow
        (Sigma.ext rfl (by cases Fin.ext hlevel; rfl))

private theorem outerFaceOrbit_eq_of_translate
    (Q : FiniteTransverseQuotient) (g f : OrientedReferenceFace)
    (p : Q.periods)
    (hbase : f.1.1 = g.1.1 + quotientPhysicalPeriod Q p)
    (haxis : f.1.2 = g.1.2) (hside : f.2 = g.2) :
    quotientOrientedFace Q g = quotientOrientedFace Q f := by
  have hclass :
      (QuotientAddGroup.mk f.1.1 : PhysicalQuotientCarrier Q) =
        QuotientAddGroup.mk g.1.1 := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change f.1.1 - g.1.1 ∈ Set.range (quotientPhysicalPeriodHom Q)
    refine ⟨p, ?_⟩
    change quotientPhysicalPeriod Q p = f.1.1 - g.1.1
    rw [hbase]
    abel
  unfold quotientOrientedFace
  exact Prod.ext (Prod.ext hclass.symm haxis.symm) hside.symm

private theorem outerNatAbsHeightGap (a b : ℤ) (hba : b ≤ a) :
    Int.natAbs (b - a) = (a - b).toNat := by
  have hnonneg : 0 ≤ a - b := sub_nonneg.mpr hba
  have hneg : b - a = -(a - b) := by ring
  have hnatAbsCast : (Int.natAbs (a - b) : ℤ) = a - b :=
    Int.natAbs_of_nonneg hnonneg
  have htoNatCast : ((a - b).toNat : ℤ) = a - b :=
    Int.toNat_of_nonneg hnonneg
  have hnatEq : Int.natAbs (a - b) = (a - b).toNat := by
    exact_mod_cast hnatAbsCast.trans htoNatCast.symm
  rw [hneg, Int.natAbs_neg]
  exact hnatEq

/-- Every physical oriented reference-face orbit of the rotated outer surface is represented by
exactly one quotient dot or arrow occurrence. Dots are the vertical faces; arrows are the integer
levels between the two antitone neighboring columns (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem sosOuterPlaquetteOrbit_surjective
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :
    ∀ r ∈ quotientOrientedReferenceFaces
        (periodicFiberPressureQuotient n Θ₁ Θ₂)
        (periodicFiberPressureHeight n Θ₁ Θ₂ M φ),
      ∃ q, sosOuterPlaquetteOrbit n Θ₁ Θ₂ M φ q = r := by
  classical
  let Q := periodicFiberPressureQuotient n Θ₁ Θ₂
  let h := periodicFiberPressureHeight n Θ₁ Θ₂ M φ
  intro r hr
  rcases hr with ⟨f, hf, rfl⟩
  have hpattern := sosOuterReferenceFace_sidePattern n Θ₁ Θ₂ M φ f hf
  rcases f with ⟨⟨c, i⟩, side⟩
  have hside : sosSpin h.1 c = true := by
    simpa [h, periodicFiberPressureHeight, periodicHmsosFiberReferenceHeight] using hpattern.2.1
  have hupper : sosSpin h.1 (c + TiltedIsing.unitVec i) = false := by
    simpa [h, periodicFiberPressureHeight, periodicHmsosFiberReferenceHeight] using hpattern.2.2
  let v : TransverseQuotientSites Q := QuotientAddGroup.mk (c.1, c.2.1)
  let x : Square := quotientSiteRepresentative Q v
  have hcx : (QuotientAddGroup.mk (c.1, c.2.1) : TransverseQuotientSites Q) =
      QuotientAddGroup.mk x := by
    change (QuotientAddGroup.mk (c.1, c.2.1) : TransverseQuotientSites Q) =
      QuotientAddGroup.mk
        (quotientSiteRepresentative Q (QuotientAddGroup.mk (c.1, c.2.1)))
    rw [quotientSiteRepresentative_spec]
  have hmem : (c.1, c.2.1) - x ∈ Q.periods :=
    QuotientAddGroup.eq_iff_sub_mem.mp hcx
  let p : Q.periods := ⟨(c.1, c.2.1) - x, hmem⟩
  have hxy : (c.1, c.2.1) = x + (p : Square) := by
    dsimp [p]
    abel
  have hoff : h.1 (c.1, c.2.1) = h.1 x + Q.heightOffset p := by
    rw [hxy]
    exact h.2 x p
  fin_cases i
  · let j : Fin 2 := ⟨0, by omega⟩
    let e : QuotientEdgeOrbit Q := (v, j)
    let y : Square := (quotientEdgeLift Q e).2
    have hy : y = x + quotientDirectionVector j := by
      simp [y, e, x, quotientEdgeLift]
    have htail : h.1 y ≤ h.1 x := by
      rw [hy]
      exact sosOuterReferenceHeight_antitone n Θ₁ Θ₂ M φ x j
    have hrawHead : h.1 (c.1 + 1, c.2.1) = h.1 y + Q.heightOffset p := by
      have hxyHead : (c.1 + 1, c.2.1) = y + (p : Square) := by
        calc
          (c.1 + 1, c.2.1) = (c.1, c.2.1) + (1, 0) := by ext <;> simp
          _ = (x + (p : Square)) + (1, 0) :=
            congrArg (fun z : Square => z + (1, 0)) hxy
          _ = (x + (1, 0)) + (p : Square) := by ext <;> simp [Prod.add_def] <;> omega
          _ = y + (p : Square) := by
            rw [hy]
            simp [quotientDirectionVector, j, Prod.add_def]
      rw [hxyHead]
      exact h.2 y p
    have hlow : c.2.2 < h.1 (c.1, c.2.1) := by
      have hdec : decide (c.2.2 < h.1 (c.1, c.2.1)) = true := by
        simpa [sosSpin] using hside
      exact of_decide_eq_true hdec
    have hhigh : h.1 (c.1 + 1, c.2.1) ≤ c.2.2 := by
      have hdec : decide (c.2.2 < h.1 (c.1 + 1, c.2.1)) = false := by
        simpa [sosSpin, TiltedIsing.unitVec, Prod.add_def] using hupper
      exact Int.le_of_not_gt (of_decide_eq_false hdec)
    let k : ℕ := (c.2.2 - h.1 (c.1 + 1, c.2.1)).toNat
    have hkCast : (k : ℤ) = c.2.2 - h.1 (c.1 + 1, c.2.1) := by
      dsimp [k]
      exact Int.toNat_of_nonneg (by omega)
    have hgapEq : h.1 (c.1, c.2.1) - h.1 (c.1 + 1, c.2.1) = h.1 x - h.1 y := by
      rw [hoff, hrawHead]
      ring
    have hkInt : (k : ℤ) < h.1 x - h.1 y := by
      rw [hkCast, ← hgapEq]
      omega
    have hgapNonneg : 0 ≤ h.1 x - h.1 y := sub_nonneg.mpr htail
    have hkNat : k < (h.1 x - h.1 y).toNat := by
      have hkCast' : (k : ℤ) < ((h.1 x - h.1 y).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hgapNonneg]
        exact hkInt
      exact_mod_cast hkCast'
    have hlen : Int.natAbs (h.1 y - h.1 x) = (h.1 x - h.1 y).toNat :=
      outerNatAbsHeightGap (h.1 x) (h.1 y) htail
    let kfin : Fin (Int.natAbs (h.1 y - h.1 x)) := ⟨k, by rw [hlen]; exact hkNat⟩
    let q : QuotientReferencePlaquette Q h := .arrow ⟨e, kfin⟩
    have hbase : c =
        (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q).1.1 + quotientPhysicalPeriod Q p := by
      apply Prod.ext
      · simpa [sosOuterPlaquetteFace, q, e, y, kfin, quotientEdgeLift,
          quotientPhysicalPeriod] using congrArg Prod.fst hxy
      · apply Prod.ext
        · simpa [sosOuterPlaquetteFace, q, e, y, kfin, quotientEdgeLift,
            quotientPhysicalPeriod] using congrArg Prod.snd hxy
        · have hcz : c.2.2 = h.1 y + (k : ℤ) + Q.heightOffset p := by
            have hz : c.2.2 = h.1 (c.1 + 1, c.2.1) + (k : ℤ) := by omega
            rw [hz, hrawHead]
            ring
          simpa [sosOuterPlaquetteFace, q, e, y, kfin, quotientEdgeLift,
            quotientPhysicalPeriod, Prod.add_def] using hcz
    have haxis : (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q).1.2 = 0 := by
      simp [sosOuterPlaquetteFace, q, e, j]
    have hside' : (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q).2 = side := by
      exact hpattern.1.symm
    refine ⟨q, ?_⟩
    simpa [sosOuterPlaquetteOrbit, quotientOrientedFace] using
      (outerFaceOrbit_eq_of_translate Q
        (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q)
        ((⟨⟨c, (0 : Fin 3)⟩, side⟩ : OrientedReferenceFace))
        p hbase haxis hside'.symm)
  · let j : Fin 2 := ⟨1, by omega⟩
    let e : QuotientEdgeOrbit Q := (v, j)
    let y : Square := (quotientEdgeLift Q e).2
    have hy : y = x + quotientDirectionVector j := by
      simp [y, e, x, quotientEdgeLift]
    have htail : h.1 y ≤ h.1 x := by
      rw [hy]
      exact sosOuterReferenceHeight_antitone n Θ₁ Θ₂ M φ x j
    have hrawHead : h.1 (c.1, c.2.1 + 1) = h.1 y + Q.heightOffset p := by
      have hxyHead : (c.1, c.2.1 + 1) = y + (p : Square) := by
        calc
          (c.1, c.2.1 + 1) = (c.1, c.2.1) + (0, 1) := by ext <;> simp
          _ = (x + (p : Square)) + (0, 1) :=
            congrArg (fun z : Square => z + (0, 1)) hxy
          _ = (x + (0, 1)) + (p : Square) := by ext <;> simp [Prod.add_def] <;> omega
          _ = y + (p : Square) := by
            rw [hy]
            simp [quotientDirectionVector, j, Prod.add_def]
      rw [hxyHead]
      exact h.2 y p
    have hlow : c.2.2 < h.1 (c.1, c.2.1) := by
      have hdec : decide (c.2.2 < h.1 (c.1, c.2.1)) = true := by
        simpa [sosSpin] using hside
      exact of_decide_eq_true hdec
    have hhigh : h.1 (c.1, c.2.1 + 1) ≤ c.2.2 := by
      have hdec : decide (c.2.2 < h.1 (c.1, c.2.1 + 1)) = false := by
        simpa [sosSpin, TiltedIsing.unitVec, Prod.add_def] using hupper
      exact Int.le_of_not_gt (of_decide_eq_false hdec)
    let k : ℕ := (c.2.2 - h.1 (c.1, c.2.1 + 1)).toNat
    have hkCast : (k : ℤ) = c.2.2 - h.1 (c.1, c.2.1 + 1) := by
      dsimp [k]
      exact Int.toNat_of_nonneg (by omega)
    have hgapEq : h.1 (c.1, c.2.1) - h.1 (c.1, c.2.1 + 1) = h.1 x - h.1 y := by
      rw [hoff, hrawHead]
      ring
    have hkInt : (k : ℤ) < h.1 x - h.1 y := by
      rw [hkCast, ← hgapEq]
      omega
    have hgapNonneg : 0 ≤ h.1 x - h.1 y := sub_nonneg.mpr htail
    have hkNat : k < (h.1 x - h.1 y).toNat := by
      have hkCast' : (k : ℤ) < ((h.1 x - h.1 y).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hgapNonneg]
        exact hkInt
      exact_mod_cast hkCast'
    have hlen : Int.natAbs (h.1 y - h.1 x) = (h.1 x - h.1 y).toNat :=
      outerNatAbsHeightGap (h.1 x) (h.1 y) htail
    let kfin : Fin (Int.natAbs (h.1 y - h.1 x)) := ⟨k, by rw [hlen]; exact hkNat⟩
    let q : QuotientReferencePlaquette Q h := .arrow ⟨e, kfin⟩
    have hbase : c =
        (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q).1.1 + quotientPhysicalPeriod Q p := by
      apply Prod.ext
      · simpa [sosOuterPlaquetteFace, q, e, y, kfin, quotientEdgeLift,
          quotientPhysicalPeriod] using congrArg Prod.fst hxy
      · apply Prod.ext
        · simpa [sosOuterPlaquetteFace, q, e, y, kfin, quotientEdgeLift,
            quotientPhysicalPeriod] using congrArg Prod.snd hxy
        · have hz : c.2.2 = h.1 (c.1, c.2.1 + 1) + (k : ℤ) := by omega
          have hcz : c.2.2 = h.1 y + (k : ℤ) + Q.heightOffset p := by
            rw [hz, hrawHead]
            ring
          simpa [sosOuterPlaquetteFace, q, e, y, kfin, quotientEdgeLift,
            quotientPhysicalPeriod, Prod.add_def] using hcz
    have haxis : (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q).1.2 = 1 := by
      simp [sosOuterPlaquetteFace, q, e, j]
    have hside' : (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q).2 = side := by
      exact hpattern.1.symm
    refine ⟨q, ?_⟩
    simpa [sosOuterPlaquetteOrbit, quotientOrientedFace] using
      (outerFaceOrbit_eq_of_translate Q
        (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q)
        ((⟨⟨c, (1 : Fin 3)⟩, side⟩ : OrientedReferenceFace))
        p hbase haxis hside'.symm)
  · have hlow : c.2.2 < h.1 (c.1, c.2.1) := by
      have hdec : decide (c.2.2 < h.1 (c.1, c.2.1)) = true := by
        simpa [sosSpin] using hside
      exact of_decide_eq_true hdec
    have hhigh : ¬ c.2.2 + 1 < h.1 (c.1, c.2.1) := by
      have hdec : decide (c.2.2 + 1 < h.1 (c.1, c.2.1)) = false := by
        simpa [sosSpin, TiltedIsing.unitVec, Prod.add_def] using hupper
      exact of_decide_eq_false hdec
    have hcz : c.2.2 = h.1 (c.1, c.2.1) - 1 := by omega
    let q : QuotientReferencePlaquette Q h := .dot v
    have hbase : c =
        (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q).1.1 + quotientPhysicalPeriod Q p := by
      apply Prod.ext
      · simpa [sosOuterPlaquetteFace, q, x, quotientPhysicalPeriod] using
          congrArg Prod.fst hxy
      · apply Prod.ext
        · simpa [sosOuterPlaquetteFace, q, x, quotientPhysicalPeriod] using
            congrArg Prod.snd hxy
        · have hcoord : c.2.2 = h.1 x - 1 + Q.heightOffset p := by
            rw [hcz, hoff]
            ring
          simpa [sosOuterPlaquetteFace, q, x, h, quotientPhysicalPeriod,
            Prod.add_def] using hcoord
    have haxis : (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q).1.2 = 2 := by
      simp [sosOuterPlaquetteFace, q]
    have hside' : (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q).2 = side := by
      exact hpattern.1.symm
    refine ⟨q, ?_⟩
    simpa [sosOuterPlaquetteOrbit, quotientOrientedFace] using
      (outerFaceOrbit_eq_of_translate Q
        (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q)
        ((⟨⟨c, (2 : Fin 3)⟩, side⟩ : OrientedReferenceFace))
        p hbase haxis hside'.symm)

noncomputable def sosOuterPlaquetteOrbitEquiv
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :
    QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
        (periodicFiberPressureHeight n Θ₁ Θ₂ M φ) ≃
      QuotientReferenceFace (periodicFiberPressureQuotient n Θ₁ Θ₂)
        (periodicFiberPressureHeight n Θ₁ Θ₂ M φ) :=
  Equiv.ofBijective
    (fun q => ⟨sosOuterPlaquetteOrbit n Θ₁ Θ₂ M φ q,
      sosOuterPlaquetteOrbit_mem n Θ₁ Θ₂ M φ q⟩)
    ⟨(by
        intro q r h
        apply sosOuterPlaquetteOrbit_injective n Θ₁ Θ₂ M φ
        exact congrArg Subtype.val h),
      (by
        intro r
        rcases r with ⟨r, hr⟩
        rcases sosOuterPlaquetteOrbit_surjective n Θ₁ Θ₂ M φ r hr with ⟨q, hq⟩
        exact ⟨q, Subtype.ext hq⟩)⟩

private theorem sosOuterPressureQuotient_eq_axisQuotient :
    periodicFiberPressureQuotient n Θ₁ Θ₂ =
      axisFiniteTransverseQuotient n Θ₁ Θ₂ 0 := by
  rfl

private theorem sosOuter_rotatedPhysicalPeriods_eq_image :
    quotientPhysicalPeriods (periodicFiberPressureQuotient n Θ₁ Θ₂) =
      (fun c : Cube => axisRotateCube 0 c) '' physicalLattice n Θ₁ Θ₂ := by
  classical
  rw [sosOuterPressureQuotient_eq_axisQuotient]
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    let p' : (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0).periods := p
    let a : HexCoord := (axisPeriodRangeEquiv n Θ₁ Θ₂ 0).symm p'
    have hrot := axisFiniteTransverseQuotient_physicalPeriod n Θ₁ Θ₂ 0 p'
    refine ⟨physicalPeriods n Θ₁ Θ₂ a, ⟨a, rfl⟩, ?_⟩
    change axisRotateCube 0 (physicalPeriods n Θ₁ Θ₂ a) =
      quotientPhysicalPeriod (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0) p'
    exact hrot.symm
  · rintro ⟨c, ⟨a, rfl⟩, rfl⟩
    let p : (periodicFiberPressureQuotient n Θ₁ Θ₂).periods :=
      ⟨axisPeriodMap n Θ₁ Θ₂ 0 a, by
        simpa [sosOuterPressureQuotient_eq_axisQuotient, axisFiniteTransverseQuotient,
          axisPeriodMap, axisProjection, axisPlanePoint] using
          (show axisPeriodMap n Θ₁ Θ₂ 0 a ∈ Set.range (axisPeriodMap n Θ₁ Θ₂ 0) from
            ⟨a, rfl⟩)⟩
    have hp : p = axisPeriodRangeEquiv n Θ₁ Θ₂ 0 a := by
      apply Subtype.ext
      rfl
    have hpre : (axisPeriodRangeEquiv n Θ₁ Θ₂ 0).symm p = a := by
      have := congrArg (axisPeriodRangeEquiv n Θ₁ Θ₂ 0).symm hp
      simpa using this
    refine ⟨p, ?_⟩
    have hrot := axisFiniteTransverseQuotient_physicalPeriod n Θ₁ Θ₂ 0 p
    change quotientPhysicalPeriod (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0) p =
      axisRotateCube 0 (physicalPeriods n Θ₁ Θ₂ a)
    simpa [hpre] using hrot

/-- Coordinate rotation from common coordinates `(x₁,x₂,x₃)` to outer sorting coordinates
`(x₂,x₃,x₁)` (§3.2 [`sec:sos`]). -/
noncomputable def sosOuterCubeRotation : Cube ≃+ Cube where
  toFun := axisRotateCube 0
  invFun := axisUnrotateCube 0
  left_inv := axisUnrotateCube_axisRotateCube 0
  right_inv := axisRotateCube_axisUnrotateCube 0
  map_add' := by
    intro a b
    rcases a with ⟨a₁, a₂, a₃⟩
    rcases b with ⟨b₁, b₂, b₃⟩
    rfl

def sosOuterAxisRotate (i : Fin 3) : Fin 3 :=
  match i.val with
  | 0 => ⟨2, by omega⟩
  | 1 => ⟨0, by omega⟩
  | _ => ⟨1, by omega⟩

def sosOuterAxisUnrotate (i : Fin 3) : Fin 3 :=
  match i.val with
  | 0 => ⟨1, by omega⟩
  | 1 => ⟨2, by omega⟩
  | _ => ⟨0, by omega⟩

theorem sosOuterAxisUnrotate_rotate (i : Fin 3) :
    sosOuterAxisUnrotate (sosOuterAxisRotate i) = i := by
  fin_cases i <;> rfl

theorem sosOuterAxisRotate_unrotate (i : Fin 3) :
    sosOuterAxisRotate (sosOuterAxisUnrotate i) = i := by
  fin_cases i <;> rfl

theorem sosOuterCubeRotation_unitVec (i : Fin 3) :
    axisRotateCube 0 (TiltedIsing.unitVec i) =
      TiltedIsing.unitVec (sosOuterAxisRotate i) := by
  fin_cases i <;> rfl

/-- Rotation of an oriented common-lift face, preserving its occupied side. -/
def sosOuterFaceRotate (f : OrientedReferenceFace) : OrientedReferenceFace :=
  ((axisRotateCube 0 f.1.1, sosOuterAxisRotate f.1.2), f.2)

/-- Inverse rotation of an oriented common-lift face. -/
def sosOuterFaceUnrotate (f : OrientedReferenceFace) : OrientedReferenceFace :=
  ((axisUnrotateCube 0 f.1.1, sosOuterAxisUnrotate f.1.2), f.2)

theorem sosOuterFaceUnrotate_rotate (f : OrientedReferenceFace) :
    sosOuterFaceUnrotate (sosOuterFaceRotate f) = f := by
  rcases f with ⟨⟨c, i⟩, b⟩
  simp [sosOuterFaceUnrotate, sosOuterFaceRotate,
    axisUnrotateCube_axisRotateCube, sosOuterAxisUnrotate_rotate]

theorem sosOuterFaceRotate_unrotate (f : OrientedReferenceFace) :
    sosOuterFaceRotate (sosOuterFaceUnrotate f) = f := by
  rcases f with ⟨⟨c, i⟩, b⟩
  simp [sosOuterFaceUnrotate, sosOuterFaceRotate,
    axisRotateCube_axisUnrotateCube, sosOuterAxisRotate_unrotate]

theorem sosOuterFaceRotate_mem_iff (σ : Cube → Bool) (f : OrientedReferenceFace) :
    sosOuterFaceRotate f ∈ orientedReferenceFaces (axisRotatedConfig 0 σ) ↔
      f ∈ orientedReferenceFaces σ := by
  rcases f with ⟨⟨c, i⟩, b⟩
  have hbase : axisUnrotateCube 0
      (axisRotateCube 0 c + TiltedIsing.unitVec (sosOuterAxisRotate i)) =
        c + TiltedIsing.unitVec i := by
    rw [axisUnrotateCube_add, axisUnrotateCube_axisRotateCube]
    fin_cases i <;> rfl
  simp only [orientedReferenceFaces, Set.mem_setOf_eq, IsReferencePlaquette,
    sosOuterFaceRotate, Prod.mk.injEq]
  simp only [axisRotatedConfig]
  rw [axisUnrotateCube_axisRotateCube, hbase]

theorem sosOuterPhysicalPeriodMap_eq_rotatedLattice :
    (physicalLattice n Θ₁ Θ₂).map sosOuterCubeRotation.toAddMonoidHom =
      quotientPhysicalPeriods (periodicFiberPressureQuotient n Θ₁ Θ₂) := by
  ext z
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hset := sosOuter_rotatedPhysicalPeriods_eq_image n Θ₁ Θ₂
    have hz : axisRotateCube 0 c ∈
        (quotientPhysicalPeriods (periodicFiberPressureQuotient n Θ₁ Θ₂) : Set Cube) := by
      rw [hset]
      exact ⟨c, hc, rfl⟩
    exact hz
  · intro hz
    have hset := sosOuter_rotatedPhysicalPeriods_eq_image n Θ₁ Θ₂
    have hz' : z ∈
        (quotientPhysicalPeriods (periodicFiberPressureQuotient n Θ₁ Θ₂) : Set Cube) := hz
    rw [hset] at hz'
    rcases hz' with ⟨c, hc, hcz⟩
    exact AddSubgroup.mem_map.mpr ⟨c, hc, hcz⟩

/-- The common physical cube quotient and the rotated outer quotient are additively equivalent;
the period-subgroup equality is the lifted form of the quotient-carrier rotation. -/
noncomputable def sosOuterPhysicalCarrierEquiv :
    PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ≃+
      PhysicalQuotientCarrier (periodicFiberPressureQuotient n Θ₁ Θ₂) := by
  have hperiods :
      (quotientPhysicalPeriods (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).map
          sosOuterCubeRotation.toAddMonoidHom =
        quotientPhysicalPeriods (periodicFiberPressureQuotient n Θ₁ Θ₂) :=
    by
      rw [Interface.interface_quotientPhysicalPeriods]
      exact sosOuterPhysicalPeriodMap_eq_rotatedLattice n Θ₁ Θ₂
  exact QuotientAddGroup.congr
    (quotientPhysicalPeriods (tiltedTorusQuotientCarrier n Θ₁ Θ₂))
    (quotientPhysicalPeriods (periodicFiberPressureQuotient n Θ₁ Θ₂))
    sosOuterCubeRotation hperiods

@[simp] theorem sosOuterPhysicalCarrierEquiv_mk (c : Cube) :
    sosOuterPhysicalCarrierEquiv n Θ₁ Θ₂ (QuotientAddGroup.mk c) =
      QuotientAddGroup.mk (axisRotateCube 0 c) := rfl

/-- The quotient reference plaquettes of the outer pressure window correspond bijectively to
the physical oriented reference-face orbits of the source reference `φ` in common coordinates.
This is the carrier bridge required by the restriction `Pα ⊂ W` in
Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]. -/
noncomputable def sosOuterPlaquetteRawFaceEquiv
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :
    QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
        (periodicFiberPressureHeight n Θ₁ Θ₂ M φ) ≃
      {q : Interface.QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) //
        q ∈ Interface.interfaceQuotientFaces n Θ₁ Θ₂ φ.1} := by
  classical
  let f (q : QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ M φ)) :
      Interface.QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) :=
    Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (sosOuterFaceUnrotate (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q))
  have hmem (q : QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ M φ)) :
      f q ∈ Interface.interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := by
    have hface := sosOuterPlaquetteFace_mem n Θ₁ Θ₂ M φ q
    have hgraph := sosOuterRotatedReference_eq_graph n Θ₁ Θ₂ M φ
    have hraw : sosOuterFaceUnrotate (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q) ∈
        orientedReferenceFaces φ.1 := by
      have hrot : sosOuterFaceRotate
          (sosOuterFaceUnrotate (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q)) ∈
          orientedReferenceFaces (axisRotatedConfig 0 φ.1) := by
        rw [hgraph]
        simpa [sosOuterFaceRotate_unrotate] using hface
      exact (sosOuterFaceRotate_mem_iff φ.1
        (sosOuterFaceUnrotate (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q))).mp hrot
    exact ⟨_, hraw, rfl⟩
  refine Equiv.ofBijective (fun q => ⟨f q, hmem q⟩) ?_
  constructor
  · intro a b hab
    have hraw := congrArg (fun q : Interface.QuotientOrientedFace
        (tiltedTorusQuotientCarrier n Θ₁ Θ₂) => q.1.1) (congrArg Subtype.val hab)
    have hrot := congrArg (sosOuterPhysicalCarrierEquiv n Θ₁ Θ₂) hraw
    have hrotOrbit : sosOuterPlaquetteOrbit n Θ₁ Θ₂ M φ a =
        sosOuterPlaquetteOrbit n Θ₁ Θ₂ M φ b := by
      ext
      · exact hrot
      · have hrawAxis : sosOuterAxisUnrotate
            (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ a).1.2 =
          sosOuterAxisUnrotate (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ b).1.2 := by
            simpa [f, quotientOrientedFace, sosOuterFaceUnrotate] using
              congrArg (fun q : Interface.QuotientOrientedFace
                (tiltedTorusQuotientCarrier n Θ₁ Θ₂) => q.1.2)
                (congrArg Subtype.val hab)
        have hcanAxis : (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ a).1.2 =
            (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ b).1.2 := by
          simpa only [sosOuterAxisRotate_unrotate] using
            congrArg sosOuterAxisRotate hrawAxis
        simpa [sosOuterPlaquetteOrbit, quotientOrientedFace] using
          congrArg Fin.val hcanAxis
      · exact congrArg (fun q : Interface.QuotientOrientedFace
          (tiltedTorusQuotientCarrier n Θ₁ Θ₂) => q.2)
          (congrArg Subtype.val hab)
    exact sosOuterPlaquetteOrbit_injective n Θ₁ Θ₂ M φ hrotOrbit
  · intro x
    rcases x with ⟨x, hx⟩
    rcases hx with ⟨g, hg, rfl⟩
    let grot := sosOuterFaceRotate g
    have hgrot : grot ∈ orientedReferenceFaces
        (sosSpin (t1SortingFiberHeight φ.1)) := by
      have h := sosOuterFaceRotate_mem_iff φ.1 g
      have hgraph := sosOuterRotatedReference_eq_graph n Θ₁ Θ₂ M φ
      simpa [grot, hgraph] using h.mpr hg
    let xrot : Interface.QuotientOrientedFace
        (periodicFiberPressureQuotient n Θ₁ Θ₂) :=
      Interface.quotientOrientedFace (periodicFiberPressureQuotient n Θ₁ Θ₂) grot
    have hxrot : xrot ∈ Interface.quotientOrientedReferenceFaces
        (periodicFiberPressureQuotient n Θ₁ Θ₂)
        (periodicFiberPressureHeight n Θ₁ Θ₂ M φ) := by
      exact ⟨grot, by simpa [periodicFiberPressureHeight,
        periodicHmsosFiberReferenceHeight] using hgrot, rfl⟩
    rcases sosOuterPlaquetteOrbit_surjective n Θ₁ Θ₂ M φ xrot hxrot with
      ⟨q, hq⟩
    refine ⟨q, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext
      · apply (sosOuterPhysicalCarrierEquiv n Θ₁ Θ₂).injective
        change sosOuterPhysicalCarrierEquiv n Θ₁ Θ₂
            (QuotientAddGroup.mk
              (axisUnrotateCube 0
                (sosOuterPlaquetteFace n Θ₁ Θ₂ M φ q).1.1)) =
          sosOuterPhysicalCarrierEquiv n Θ₁ Θ₂ (QuotientAddGroup.mk g.1.1)
        rw [sosOuterPhysicalCarrierEquiv_mk, sosOuterPhysicalCarrierEquiv_mk]
        simpa [xrot, grot, sosOuterPlaquetteOrbit,
          sosOuterFaceRotate, quotientOrientedFace,
          axisRotateCube_axisUnrotateCube] using
          congrArg (fun z : Interface.QuotientOrientedFace
            (periodicFiberPressureQuotient n Θ₁ Θ₂) => z.1.1) hq
      · have ha := congrArg (fun z : Interface.QuotientOrientedFace
          (periodicFiberPressureQuotient n Θ₁ Θ₂) => z.1.2) hq
        have haxis := congrArg sosOuterAxisUnrotate ha
        simpa [f, xrot, grot, sosOuterPlaquetteOrbit, sosOuterFaceUnrotate,
          sosOuterFaceRotate, quotientOrientedFace,
          sosOuterAxisUnrotate_rotate] using haxis
    · simpa [f, xrot, grot, sosOuterPlaquetteOrbit, sosOuterFaceUnrotate,
        sosOuterFaceRotate, quotientOrientedFace] using
        congrArg (fun z : Interface.QuotientOrientedFace
          (periodicFiberPressureQuotient n Θ₁ Θ₂) => z.2) hq

/-- Choose the finite-volume representative of a periodic monotone reference without changing
its spin configuration. -/
noncomputable def sosOuterSurfaceReference {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) :
    SosPeriodicMonotoneReference n Θ₁ Θ₂ (Classical.choose φ.2) :=
  ⟨φ.1, Classical.choose_spec φ.2, hφ⟩

/-- The physical-orbit image of a common-lift footprint, represented as a subset of the source
reference-face orbit subtype. -/
def sosOuterPhysicalFootprintOrbits {n Θ₁ Θ₂ : ℕ+} {φ : Cube → Bool}
    (P : Set OrientedReferenceFace) (hP : P ⊆ orientedReferenceFaces φ) :
    Set {q : Interface.QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) //
      q ∈ Interface.interfaceQuotientFaces n Θ₁ Θ₂ φ} :=
  {x | ∃ q ∈ P, x.1 = Interface.quotientOrientedFace
    (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q}

/-- Inverse image under a bijection preserves subset containment. -/
theorem equiv_symm_image_subset_iff {α β : Type*} (e : α ≃ β)
    (A : Set β) (B : Set α) : e.symm '' A ⊆ B ↔ A ⊆ e '' B := by
  constructor
  · intro h x hx
    refine ⟨e.symm x, h ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
  · intro h x hx
    rcases hx with ⟨y, hy, rfl⟩
    rcases h hy with ⟨z, hz, heq⟩
    have he : e.symm y = z := by
      apply e.injective
      simpa using heq.symm
    rw [he]
    exact hz

/-- The physical version of a quotient plaquette window, obtained by applying the bijection and
forgetting only the subtype proof of reference membership. -/
def sosOuterPhysicalWindow {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M)
    (W : Set (QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ M φ))) :
    Set (Interface.QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :=
  (fun q => (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ M φ q).1) '' W

theorem sosOuterPhysicalWindow_ncard {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M)
    (W : Set (QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ M φ))) :
    (sosOuterPhysicalWindow φ W).ncard = W.ncard := by
  apply Set.ncard_image_of_injective
  intro a b hab
  apply (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ M φ).injective
  exact Subtype.ext hab

theorem sosOuterPhysicalWindow_subset_reference {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M)
    (W : Set (QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ M φ))) :
    sosOuterPhysicalWindow φ W ⊆
      Interface.interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := by
  rintro q ⟨r, _, rfl⟩
  exact (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ M φ r).2

/-- Physical-footprint containment is equivalent to quotient-window containment. The footprint
set consists of raw oriented face orbits, retaining the direction and occupied-side labels. -/
theorem sosOuterPhysicalFootprint_window_iff {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M)
    (P : Set OrientedReferenceFace) (hP : P ⊆ orientedReferenceFaces φ.1)
    (W : Set (QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ M φ))) :
    (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ M φ).symm ''
        sosOuterPhysicalFootprintOrbits P hP ⊆ W ↔
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' P ⊆
        sosOuterPhysicalWindow φ W := by
  constructor
  · intro h q hq
    rcases hq with ⟨f, hf, rfl⟩
    let r : {q : Interface.QuotientOrientedFace
        (tiltedTorusQuotientCarrier n Θ₁ Θ₂) //
        q ∈ Interface.interfaceQuotientFaces n Θ₁ Θ₂ φ.1} :=
      ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) f,
        ⟨f, hP hf, rfl⟩⟩
    have hr : r ∈ sosOuterPhysicalFootprintOrbits P hP := ⟨f, hf, rfl⟩
    have hq : (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ M φ).symm r ∈ W :=
      h ⟨r, hr, rfl⟩
    refine ⟨(sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ M φ).symm r, hq, ?_⟩
    exact congrArg Subtype.val
      ((sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ M φ).apply_symm_apply r)
  · intro h x hx
    rcases hx with ⟨r, hr, hxr⟩
    rcases hr with ⟨f, hf, hrf⟩
    rcases h ⟨f, hf, rfl⟩ with ⟨q, hq, hqf⟩
    have hreq : r = sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ M φ q :=
      Subtype.ext (hrf.trans hqf.symm)
    rw [← hxr, hreq]
    simpa

/-- Source component-footprint containment in quotient plaquettes is equivalent to containment
of its common-lift physical face orbits in the corresponding physical window. -/
theorem sosOuterHistoryComponentFootprint_window_iff
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (W : Set (QuotientReferencePlaquette
      (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂
        (Classical.choose φ.2) (sosOuterSurfaceReference φ hφ)))) :
    (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
      (sosOuterSurfaceReference φ hφ)).symm ''
        sosOuterPhysicalFootprintOrbits
          (Interface.historyFootprint h C)
          (Interface.historyFootprint_subset h C) ⊆ W ↔
      Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        Interface.historyFootprint h C ⊆
          sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W := by
  exact sosOuterPhysicalFootprint_window_iff (sosOuterSurfaceReference φ hφ)
    (Interface.historyFootprint h C) (Interface.historyFootprint_subset h C) W

/-- The carrier equivalence converts the outer quotient-window condition into the physical
premise of the inner-carrier lemma. Thus every inner carried footprint lies in the
quotient window exactly when its actual inner footprint lies in the physical replacement patch,
once all outer footprints are restricted there (Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). -/
theorem sosPositiveBudget_innerWindow_iff_outerPlaquetteWindow
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientReferencePlaquette
      (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂
        (Classical.choose φ.2) (sosOuterSurfaceReference φ hφ))))
    (houter : ∀ a : Interface.HistoryOuterDefect h,
      (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ)).symm ''
        sosOuterPhysicalFootprintOrbits
          (Interface.historyOuterFootprint h a)
          (by intro q hq; exact hq.1) ⊆ W)
    (γ : Interface.HistoryInnerDefect h) :
    Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        Interface.historyCarriedFootprint h γ ⊆
          sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W ↔
      Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        Interface.historyInnerFootprint h γ ⊆
          Interface.interfaceReplacementPatch n Θ₁ Θ₂ h.intermediate φ.1
            (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W) := by
  apply sosPositiveBudget_innerWindow_iff_carriedWindow h
  intro a
  exact (sosOuterPhysicalFootprint_window_iff (sosOuterSurfaceReference φ hφ)
    (Interface.historyOuterFootprint h a) (by intro q hq; exact hq.1) W).mp (houter a)

/-- The replacement-window area identity over the quotient dot-and-arrow carrier, with its
physical face-orbit size identified exactly with `|W|` (Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]).
The premise is the source restriction that every overlap-component footprint lies in the
quotient window after transport by the proved carrier bijection. -/
theorem sosPositiveBudget_replacementWindow_area_from_outerPlaquettes
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientReferencePlaquette
      (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂
        (Classical.choose φ.2) (sosOuterSurfaceReference φ hφ))))
    (hW : ∀ C : (Interface.historyOverlapGraph h).ConnectedComponent,
      Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        Interface.historyFootprint h C ⊆
          sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W) :
    (Interface.interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.1
      (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W)).Finite ∧
      ((Interface.interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.1
        (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W)).ncard : ℝ) =
        W.ncard + h.excess := by
  have harea := sosPositiveBudget_replacementWindow_area h
    (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W)
    (sosOuterPhysicalWindow_subset_reference (sosOuterSurfaceReference φ hφ) W) hW
  refine ⟨harea.1, ?_⟩
  calc
    _ = (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W).ncard + h.excess :=
      harea.2
    _ = W.ncard + h.excess := by
      rw [sosOuterPhysicalWindow_ncard]

/-- The intermediate replacement-window area under only the first-stage restriction. The
outer quotient footprints are transported to physical face orbits, and the intermediate-area
identity uses the outer-only removal cover from `PositiveBudgetSetWindow`
(Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). -/
theorem sosPositiveBudget_intermediateReplacementWindow_area_from_outerPlaquettes
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientReferencePlaquette
      (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂
        (Classical.choose φ.2) (sosOuterSurfaceReference φ hφ))))
    (houter : ∀ a : Interface.HistoryOuterDefect h,
      (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ)).symm ''
        sosOuterPhysicalFootprintOrbits
          (Interface.historyOuterFootprint h a)
          (by intro q hq; exact hq.1) ⊆ W) :
    (Interface.interfaceReplacementPatch n Θ₁ Θ₂ h.intermediate φ.1
      (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W)).Finite ∧
      ((Interface.interfaceReplacementPatch n Θ₁ Θ₂ h.intermediate φ.1
        (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W)).ncard : ℝ) =
        W.ncard +
          ((TiltedIsing.isingEnergy n h.intermediate : ℝ) -
            TiltedIsing.isingEnergy n φ.1) := by
  have harea := sosPositiveBudget_intermediateReplacementWindow_area h
    (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W)
    (sosOuterPhysicalWindow_subset_reference (sosOuterSurfaceReference φ hφ) W)
    (by
      intro a
      exact (sosOuterPhysicalFootprint_window_iff
        (sosOuterSurfaceReference φ hφ)
        (Interface.historyOuterFootprint h a)
        (by intro q hq; exact hq.1) W).mp (houter a))
  refine ⟨harea.1, ?_⟩
  calc
    _ = (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W).ncard +
        ((TiltedIsing.isingEnergy n h.intermediate : ℝ) -
          TiltedIsing.isingEnergy n φ.1) := harea.2
    _ = W.ncard +
        ((TiltedIsing.isingEnergy n h.intermediate : ℝ) -
          TiltedIsing.isingEnergy n φ.1) := by
      rw [sosOuterPhysicalWindow_ncard]

/-- The same replacement-window identity with its hypothesis stated directly in the source
quotient carrier: all history component footprints are contained in `W`. -/
theorem sosPositiveBudget_replacementWindow_area_from_quotientComponents
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientReferencePlaquette
      (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂
        (Classical.choose φ.2) (sosOuterSurfaceReference φ hφ))))
    (hW : ∀ C : (Interface.historyOverlapGraph h).ConnectedComponent,
      (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ)).symm ''
        sosOuterPhysicalFootprintOrbits
          (Interface.historyFootprint h C)
          (Interface.historyFootprint_subset h C) ⊆ W) :
    (Interface.interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.1
      (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W)).Finite ∧
      ((Interface.interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.1
        (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W)).ncard : ℝ) =
        W.ncard + h.excess := by
  apply sosPositiveBudget_replacementWindow_area_from_outerPlaquettes h W
  intro C
  exact (sosOuterHistoryComponentFootprint_window_iff h C W).mp (hW C)

/-- The source restriction on both stages implies that every connected-component footprint is
contained in the physical representative of the quotient window. Outer defects use the proved
dot-and-arrow carrier equivalence; inner defects use their carried footprint directly
(Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). -/
theorem sosPositiveBudget_historyComponentFootprint_subset
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientReferencePlaquette
      (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂
        (Classical.choose φ.2) (sosOuterSurfaceReference φ hφ))))
    (houter : ∀ a : Interface.HistoryOuterDefect h,
      (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ)).symm ''
        sosOuterPhysicalFootprintOrbits
          (Interface.historyOuterFootprint h a)
          (by intro q hq; exact hq.1) ⊆ W)
    (hinner : ∀ γ : Interface.HistoryInnerDefect h,
      Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        Interface.historyCarriedFootprint h γ ⊆
          sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      Interface.historyFootprint h C ⊆
        sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W := by
  intro q hq
  rcases hq with ⟨r, hr, rfl⟩
  rcases Set.mem_iUnion₂.mp hr with ⟨d, hd, hrAssigned⟩
  rcases d with a | γ
  · have houterPhysical := (sosOuterPhysicalFootprint_window_iff
      (sosOuterSurfaceReference φ hφ)
      (Interface.historyOuterFootprint h a) (by intro q hq; exact hq.1) W).mp (houter a)
    exact houterPhysical ⟨r, by simpa [Interface.historyAssignedFootprint] using hrAssigned, rfl⟩
  · exact hinner γ ⟨r, by simpa [Interface.historyAssignedFootprint] using hrAssigned, rfl⟩

/-- The exact replacement-window area identity under the source's two-stage restriction: every
outer footprint is in the quotient window and every inner carried footprint is in its physical
image (Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). -/
theorem sosPositiveBudget_replacementWindow_area_from_historyRestrictions
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientReferencePlaquette
      (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂
        (Classical.choose φ.2) (sosOuterSurfaceReference φ hφ))))
    (houter : ∀ a : Interface.HistoryOuterDefect h,
      (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ)).symm ''
        sosOuterPhysicalFootprintOrbits
          (Interface.historyOuterFootprint h a)
          (by intro q hq; exact hq.1) ⊆ W)
    (hinner : ∀ γ : Interface.HistoryInnerDefect h,
      Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        Interface.historyCarriedFootprint h γ ⊆
          sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W) :
    (Interface.interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.1
      (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W)).Finite ∧
      ((Interface.interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.1
        (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W)).ncard : ℝ) =
        W.ncard + h.excess := by
  apply sosPositiveBudget_replacementWindow_area_from_outerPlaquettes h W
  intro C
  exact sosPositiveBudget_historyComponentFootprint_subset h W houter hinner C

/-- For the actual outer footprint of a history, containment of its projected physical face
orbits in the physical window corresponding to `W` is equivalent to containment of its pulled
back quotient plaquettes in `W` (Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). This is the source
footprint/window clause after the carrier bijection above. -/
theorem sosOuterHistoryFootprint_window_iff
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (a : Interface.HistoryOuterDefect h)
    (W : Set (QuotientReferencePlaquette
      (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂
        (Classical.choose φ.2) (sosOuterSurfaceReference φ hφ)))) :
    (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
      (sosOuterSurfaceReference φ hφ)).symm ''
        sosOuterPhysicalFootprintOrbits
          (Interface.historyOuterFootprint h a)
          (by intro q hq; exact hq.1) ⊆ W ↔
      sosOuterPhysicalFootprintOrbits
          (Interface.historyOuterFootprint h a)
          (by intro q hq; exact hq.1) ⊆
        (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
          (sosOuterSurfaceReference φ hφ) '' W) := by
  exact equiv_symm_image_subset_iff _ _ _

end TiltedIsing.Impl.Sos

end

/-!
## Outer quotient plaquettes and physical face orbits

Lean statement, verbatim:

```lean
noncomputable def sosOuterPlaquetteRawFaceEquiv
 (n Θ₁ Θ₂ : ℕ+) (M: ℕ)
 (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M):
 QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
 (periodicFiberPressureHeight n Θ₁ Θ₂ M φ) ≃
 {q: Interface.QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) //
 q ∈ Interface.interfaceQuotientFaces n Θ₁ Θ₂ φ.1}
```

* Fixed monotone periodic reference `φ`: the `SosPeriodicMonotoneReference` binder, which
 contains both its finite-period carrier and monotonicity proof.
* Outer quotient and reference height: `periodicFiberPressureQuotient` and
 `periodicFiberPressureHeight` in the domain type.
* Physical finite quotient and source reference-face condition: the subtype in the codomain.
* Bijection, retaining dot/arrow type, direction, and arrow occurrence index: the `Equiv`
 conclusion. It projects each quotient reference plaquette to exactly one oriented physical
 face orbit of `φ` and has an inverse on the entire physical reference-face carrier.

```text
'TiltedIsing.Impl.Sos.sosOuterPlaquetteRawFaceEquiv' depends on axioms:
 [propext, Classical.choice, Quot.sound]
```

## Source outer-footprint/window correspondence

The declarations `sosOuterPhysicalFootprint_window_iff` and
`sosOuterHistoryFootprint_window_iff` state the containment equivalence explicitly. The former
is for any set of source oriented reference faces; the latter specializes it to `Pα` from an
actual two-step history. The quotient window is pulled back through the inverse of
`sosOuterPlaquetteRawFaceEquiv`; the physical window is its image in the common oriented-face
quotient.

## Replacement-window area under the source restrictions

```lean
theorem sosPositiveBudget_replacementWindow_area_from_historyRestrictions
 {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
 {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (W: Set (QuotientReferencePlaquette
 (periodicFiberPressureQuotient n Θ₁ Θ₂)
 (periodicFiberPressureHeight n Θ₁ Θ₂
 (Classical.choose φ.2) (sosOuterSurfaceReference φ hφ))))
 (houter: ∀ a: Interface.HistoryOuterDefect h,
 (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
 (sosOuterSurfaceReference φ hφ)).symm ''
 sosOuterPhysicalFootprintOrbits
 (Interface.historyOuterFootprint h a)
 (by intro q hq; exact hq.1) ⊆ W)
 (hinner: ∀ γ : Interface.HistoryInnerDefect h,
 Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 Interface.historyCarriedFootprint h γ ⊆
 sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W):
 (Interface.interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.1
 (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W)).Finite ∧
 ((Interface.interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.1
 (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W)).ncard: ℝ) =
 W.ncard + h.excess
```

* Fixed monotone reference and actual two-step history: `φ`, `hφ`, and `h`.
* Source reference window: `W` in the outer dot-and-arrow quotient carrier.
* Outer defects constrained by `Pα ⊆ W`: `houter`, transported by the proved face-orbit
 bijection.
* Inner defects constrained by `Rγ ⊆ W`: `hinner`, expressed in the induced physical image
 of `W`.
* Exact replacement-window finiteness and area `|W| + E₁ + E₂`: the conclusion, with
 `sosOuterPhysicalWindow_ncard` identifying the physical-orbit area with `W.ncard`.

This geometric result does not identify the
restricted two-step partition sum with the iterated outer/inner sums and does not prove
`st:sos-positive-budget`.
-/

/-!
## Intermediate replacement-window area under the outer restriction

```lean
theorem sosPositiveBudget_intermediateReplacementWindow_area_from_outerPlaquettes
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientReferencePlaquette
      (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂
        (Classical.choose φ.2) (sosOuterSurfaceReference φ hφ))))
    (houter : ∀ a : Interface.HistoryOuterDefect h,
      (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ)).symm ''
        sosOuterPhysicalFootprintOrbits
          (Interface.historyOuterFootprint h a)
          (by intro q hq; exact hq.1) ⊆ W) :
    (Interface.interfaceReplacementPatch n Θ₁ Θ₂ h.intermediate φ.1
      (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W)).Finite ∧
      ((Interface.interfaceReplacementPatch n Θ₁ Θ₂ h.intermediate φ.1
        (sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W)).ncard : ℝ) =
        W.ncard +
          ((TiltedIsing.isingEnergy n h.intermediate : ℝ) -
            TiltedIsing.isingEnergy n φ.1)
```

* The fixed reference and its monotonicity are `φ` and `hφ`; `h` is the two-step history.
* `W` is the arbitrary outer quotient reference-plaquette window.
* `houter` states exactly that each outer footprint is contained in `W`, pulled back through
  the quotient-to-physical face correspondence.
* The finite intermediate replacement patch and its area `|W| + E₁` are the conclusion.

-/
