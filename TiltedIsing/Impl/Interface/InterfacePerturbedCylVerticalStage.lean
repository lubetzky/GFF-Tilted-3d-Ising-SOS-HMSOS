-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylQuotient
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylEnergy
public import TiltedIsing.Impl.Tetris.QuotientActivity
public import TiltedIsing.Impl.Sos.ActualLayerDefectEquiv

/-! # A vertical defect over `P` is a state of the generic quotient fibre

For a reference `R` that is `P`-periodic, vertically antitone and has vertical ends, the
configuration of a `CylAxisDefect P 2 R` is a state of the generic quotient one-step fibre
`QuotientOneStepFiber (cylQuotient P …) (cylHeight R)`, with the same support (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube}

/-- The column charge of `R` as a height on the transverse plane. -/
def cylHeight (R : Cube → Bool) : Square → ℤ := fun x => charge (column R x)

theorem hasFiberEnds_two_of_verticalEnds {σ : Cube → Bool} (h : HasVerticalEnds σ) :
    HasFiberEnds 2 σ := fun c => h (c.1, c.2.1)

/-- A `P`-periodic configuration with vertical ends has charge offsets given by the
quotient height offset. -/
theorem cylHeight_periodic (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P)
    {R : Cube → Bool} (hper : CylPeriodic P R) (hends : HasVerticalEnds R)
    (x : Square) (p : (cylQuotient P hinj hfin).periods) :
    cylHeight R (x + p.1) = cylHeight R x + (cylQuotient P hinj hfin).heightOffset p := by
  have hp := Classical.choose_spec p.2
  set t := Classical.choose p.2 with ht
  have hproj : axisProjection 2 (P t) = p.1 := hp
  have hperiod : Function.Periodic R (P t) := fun c => hper t c
  have hcharge := fiberCharge_period 2 R (hasFiberEnds_two_of_verticalEnds hends) (P t) hperiod
    (x.1, x.2, 0)
  have hbase : fiber 2 R ((x.1, x.2, 0) + P t) = column R (x + p.1) := by
    funext z
    have h1 : (P t).1 = p.1.1 := congrArg Prod.fst hproj
    have h2 : (P t).2.1 = p.1.2 := congrArg Prod.snd hproj
    simp [column, fiber, setCubeCoord, Prod.fst_add, Prod.snd_add, h1, h2]
  change charge (column R (x + p.1)) = charge (column R x) + (P t).2.2
  rw [← hbase, hcharge]
  rfl

/-- The graph height of `R` as a quotient-periodic height. -/
def cylQuotientHeight (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P)
    {R : Cube → Bool} (hper : CylPeriodic P R) (hends : HasVerticalEnds R) :
    QuotientPeriodicHeight (cylQuotient P hinj hfin) :=
  ⟨cylHeight R, cylHeight_periodic hinj hfin hper hends⟩

/-- A vertically antitone configuration with vertical ends is the graph of its column charges. -/
theorem sosSpin_cylHeight {R : Cube → Bool} (hanti : AntitoneIn 2 R)
    (hends : HasVerticalEnds R) : sosSpin (cylHeight R) = R := by
  funext c
  have hg := isGraphConfiguration_of_antitone2_ends hanti hends (c.1, c.2.1) c.2.2
  have hcol : TiltedIsing.columnHeight R (c.1, c.2.1) = cylHeight R (c.1, c.2.1) :=
    (charge_column_eq_columnHeight R (c.1, c.2.1)).symm
  change decide (c.2.2 < cylHeight R (c.1, c.2.1)) = R c
  rw [← hcol]
  exact hg.symm

/-- Translation by a quotient physical period is translation by the corresponding element of
`range P`. -/
theorem quotientTranslateCube_cyl (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P)
    (p : (cylQuotient P hinj hfin).periods) (c : Cube) :
    quotientTranslateCube (cylQuotient P hinj hfin) p c = c + P (Classical.choose p.2) := by
  have hp := Classical.choose_spec p.2
  have hproj : axisProjection 2 (P (Classical.choose p.2)) = p.1 := hp
  have h1 : (P (Classical.choose p.2)).1 = p.1.1 := congrArg Prod.fst hproj
  have h2 : (P (Classical.choose p.2)).2.1 = p.1.2 := congrArg Prod.snd hproj
  change (c.1 + p.1.1, c.2.1 + p.1.2, c.2.2 + (P (Classical.choose p.2)).2.2) = _
  ext <;> simp [h1, h2]

variable (P)
variable {hinj : CylNoVerticalPeriod P} {hfin : CylFiniteIndex P}
variable {R : Cube → Bool}

/-- The configuration of a vertical defect is a state of the generic quotient fibre over the
column charges of `R`. -/
def cylDefectFiber (hper : CylPeriodic P R) (hends : HasVerticalEnds R)
    (d : CylAxisDefect P 2 R) :
    QuotientOneStepFiber (cylQuotient P hinj hfin) (cylQuotientHeight hinj hfin hper hends) :=
  ⟨d.configuration, fun p c => by
      rw [quotientTranslateCube_cyl hinj hfin]
      exact d.periodicBubbleFree.1 _ c,
    d.periodicBubbleFree.2, fun x => by
      have hdends : HasFiberEnds 2 d.configuration :=
        hasFiberEnds_two_of_verticalEnds d.periodicBubbleFree.2.1
      have h := tetris_preserves_charge 2 d.configuration hdends (x.1, x.2, 0)
      rw [d.tetrisImage] at h
      exact h.symm⟩

variable {P}

theorem cylDefectFiber_val (hper : CylPeriodic P R) (hends : HasVerticalEnds R)
    (d : CylAxisDefect P 2 R) :
    (cylDefectFiber P (hinj := hinj) (hfin := hfin) hper hends d).1 = d.configuration := rfl

/-- The quotient support of the state of a defect is the support of the defect. -/
theorem cylDefectFiber_support (hper : CylPeriodic P R) (hends : HasVerticalEnds R)
    (hanti : AntitoneIn 2 R) (d : CylAxisDefect P 2 R) :
    quotientFiberDefectSupport (cylQuotient P hinj hfin) (cylQuotientHeight hinj hfin hper hends)
      (cylDefectFiber P hper hends d) = d.support := by
  ext v
  have hdiff : PlaneDiffSupport d.configuration (cylHeight R) = axisDefectSupport 2 d.configuration R := by
    ext x
    simp only [PlaneDiffSupport, axisDefectSupport, Set.mem_setOf_eq]
    rw [sosSpin_cylHeight hanti hends]
    rfl
  change quotientSiteRepresentative (cylQuotient P hinj hfin) v ∈
      PlaneDiffSupport d.configuration (cylHeight R) ↔ v ∈ d.support
  rw [hdiff, d.supportLiftEq]
  change (QuotientAddGroup.mk (quotientSiteRepresentative (cylQuotient P hinj hfin) v) :
    CylAxisSquareTorus P 2) ∈ d.support ↔ v ∈ d.support
  exact iff_of_eq (congrArg (fun w : CylAxisSquareTorus P 2 => w ∈ d.support)
    (quotientSiteRepresentative_spec (cylQuotient P hinj hfin) v))

/-- The excess of the state of a defect with nonempty support is the energy drop. -/
theorem cylDefectFiber_excess (hper : CylPeriodic P R) (hends : HasVerticalEnds R)
    (hanti : AntitoneIn 2 R) (d : CylAxisDefect P 2 R) (hne : d.support.Nonempty) :
    (quotientFiberExcess (cylQuotient P hinj hfin) (cylQuotientHeight hinj hfin hper hends)
      (cylDefectFiber P hper hends d) : ℝ) =
      (cylEnergy P d.configuration : ℝ) - cylEnergy P R := by
  set Q := cylQuotient P hinj hfin
  set h := cylQuotientHeight hinj hfin hper hends with hh
  set s := cylDefectFiber P (hinj := hinj) (hfin := hfin) hper hends d with hs
  have hsupp := cylDefectFiber_support (hinj := hinj) (hfin := hfin) hper hends hanti d
  have hmod : IsQuotientModification Q s.1 h
      (quotientFiberDefectSupport Q h s : Set (TransverseQuotientSites Q)) := by
    refine ⟨s.2.1, s.2.2.1, s.2.2.2, ?_⟩
    have := quotientFiberDefectSupport_lift Q h s
    rw [this, quotientFiberDefectSupportFinset_coe_eq]
  have hid := quotientPreimageExcessOn_eq_quotientIsingEnergy_sub Q h s.1 _ hmod
  have hG : sosSpin h.1 = R := sosSpin_cylHeight hanti hends
  have hσE : cylEnergy P d.configuration = quotientIsingEnergy Q d.configuration :=
    cylEnergy_eq_quotientIsingEnergy hinj hfin d.periodicBubbleFree.1 d.periodicBubbleFree.2.1
  have hRE : cylEnergy P R = quotientIsingEnergy Q R :=
    cylEnergy_eq_quotientIsingEnergy hinj hfin hper hends
  have hpos : 0 < quotientFiberExcess Q h s := by
    have h2 := quotientFiberExcess_ge_two_card Q h s
    have hcard : 0 < (quotientFiberDefectSupportFinset Q h s).card := by
      apply Finset.card_pos.mpr
      obtain ⟨v, hv⟩ := hne
      refine ⟨v, ?_⟩
      have : v ∈ quotientFiberDefectSupport Q h s := by rw [hsupp]; exact hv
      have h' : v ∈ (quotientFiberDefectSupportFinset Q h s :
          Set (TransverseQuotientSites Q)) := by
        rw [quotientFiberDefectSupportFinset_coe_eq]; exact this
      exact Finset.mem_coe.mp h'
    omega
  have hex : quotientFiberExcess Q h s =
      quotientIsingEnergy Q d.configuration - quotientIsingEnergy Q (sosSpin h.1) := hid
  rw [hG] at hex
  rw [← hRE, ← hσE] at hex
  have hlt : cylEnergy P R < cylEnergy P d.configuration := by
    by_contra hge
    have : cylEnergy P d.configuration - cylEnergy P R = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hge)
    omega
  rw [hex, Nat.cast_sub hlt.le]

end
end TiltedIsing.Impl.Interface
end
