-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitFiniteDecoder
public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitMarkedWindow
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionCore
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # SOS window decoder for the column readout of complete marks

§6.4 [`sec:sos-physical-limit`]. This projects the complete marked observations to the
reference height and the two stage flags needed at each cube. The projection
uses the common reference lift. Each patch certificate tests the two
transition cubes of each stage.
-/

public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section

/-- The part of the two-stage component marks read by the column decoder. -/
abbrev SosMarkedColumnReadout := (HexCoord → ℤ) × (Cube → Bool × Bool)

/-- The shared raw matching and projected marked data. -/
abbrev SosMarkedColumnData := PhysicalPalmDiagonalData SosMarkedColumnReadout

instance : OpensMeasurableSpace SosMarkedColumnData := by
  change OpensMeasurableSpace
    (((HexVertex × HexVertex) → Bool) × ((HexCoord → ℤ) × (Cube → Bool × Bool)))
  letI : OpensMeasurableSpace (Cube → Bool × Bool) :=
    @Pi.opensMeasurableSpace Cube (fun _ => Bool × Bool) _ _ _ _ _
  letI : OpensMeasurableSpace (HexCoord → ℤ) :=
    @Pi.opensMeasurableSpace HexCoord (fun _ => ℤ) _ _ _ _ _
  letI : OpensMeasurableSpace ((HexVertex × HexVertex) → Bool) :=
    @Pi.opensMeasurableSpace (HexVertex × HexVertex) (fun _ => Bool) _ _ _ _ _
  exact Prod.opensMeasurableSpace

instance : BorelSpace SosMarkedColumnData := by
  change BorelSpace
    (((HexVertex × HexVertex) → Bool) × ((HexCoord → ℤ) × (Cube → Bool × Bool)))
  letI : BorelSpace (Cube → Bool × Bool) :=
    @Pi.borelSpace Cube (fun _ => Bool × Bool) _ _ _ _ _
  letI : BorelSpace (HexCoord → ℤ) :=
    @Pi.borelSpace HexCoord (fun _ => ℤ) _ _ _ _ _
  letI : BorelSpace ((HexVertex × HexVertex) → Bool) :=
    @Pi.borelSpace (HexVertex × HexVertex) (fun _ => Bool) _ _ _ _ _
  exact Prod.borelSpace

/-- Marking the changes of the two actual stages in their common lift.
Both flags retain the sign through the spin of the preceding stage. -/
@[expose] def sosMarkedColumnReadoutOfTriple (p : SosPhysicalTriple) : SosMarkedColumnReadout :=
  (p 2, fun c =>
    let z : HexCoord := (c.1,c.2.1)
    let k := c.2.2
    (decide (decide (k < p 1 z) ≠ decide (k < p 2 z)),
      decide (decide (k < p 0 z) ≠ decide (k < p 1 z))))

/-- The finite projection on every orbit, using the distinguished Palm lift
whenever the origin reference face is horizontal. -/
def sosMarkedColumnObservation {n Θ₁ Θ₂ : ℕ+}
    (q : PhysicalSosDiagonalOrbit n Θ₁ Θ₂) : SosMarkedColumnReadout :=
  if hq : physicalSosPalmEvent q then
    sosMarkedColumnReadoutOfTriple
      (physicalSosHistoryHeights ((physicalSosPalmEventEquiv n Θ₁ Θ₂).symm ⟨q, hq⟩).1.1)
  else sosMarkedColumnReadoutOfTriple (physicalSosHistoryHeights q.out.1)

theorem sosMarkedColumnObservation_on_atom {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosRoot n Θ₁ Θ₂) :
    (sosPhysicalRootDiagonalObservation sosMarkedColumnObservation S).2 =
      sosMarkedColumnReadoutOfTriple (sosPhysicalTripleOfAtom S) := by
  let e := physicalSosPalmEventEquiv n Θ₁ Θ₂
  let a := physicalSosPalmCommonRoot S
  change (if hq : physicalSosPalmEvent (e a).1 then
    sosMarkedColumnReadoutOfTriple (physicalSosHistoryHeights (e.symm ⟨(e a).1, hq⟩).1.1)
    else _) = _
  rw [dite_eq_left (e a).2]
  change sosMarkedColumnReadoutOfTriple (physicalSosHistoryHeights (e.symm (e a)).1.1) = _
  rw [e.symm_apply_apply]
  rfl

private def stageSpin (d : SosMarkedColumnReadout) (j : Fin 2) (z : HexCoord) (k : ℤ) : Bool :=
  let ref := decide (k < d.1 z)
  let f := d.2 (z.1,z.2,k)
  let mid := if f.1 then !ref else ref
  if j = 1 then mid else if f.2 then !mid else mid

private theorem stageSpin_ofTriple (p : SosPhysicalTriple) (j : Fin 2) (z : HexCoord) (k : ℤ) :
    stageSpin (sosMarkedColumnReadoutOfTriple p) j z k =
      decide (k < p (if j = 0 then 0 else 1) z) := by
  fin_cases j <;> by_cases h₀ : k < p 0 z <;> by_cases h₁ : k < p 1 z <;>
    by_cases h₂ : k < p 2 z <;> simp [stageSpin, sosMarkedColumnReadoutOfTriple, h₀, h₁, h₂]

private theorem stageSpin_continuous (j : Fin 2) (z : HexCoord) (k : ℤ) :
    Continuous (fun ω : SosMarkedColumnData => stageSpin ω.2 j z k) := by
  let eval (ω : SosMarkedColumnData) : ℤ × (Bool × Bool) :=
    (ω.2.1 z, ω.2.2 (z.1,z.2,k))
  have heval : Continuous eval :=
    ((continuous_apply z).comp continuous_snd.fst).prodMk
      ((continuous_apply (z.1,z.2,k)).comp continuous_snd.snd)
  let f : ℤ × (Bool × Bool) → Bool := fun x =>
    let ref := decide (k < x.1)
    let mid := if x.2.1 then !ref else ref
    if j = 1 then mid else if x.2.2 then !mid else mid
  exact (continuous_of_discreteTopology : Continuous f).comp heval

/-- The readout agrees with a graph in both stages of each column. -/
def SosMarkedGraphReadout (ω : SosMarkedColumnData) : Prop :=
  ∃ p : SosPhysicalTriple, ω.2 = sosMarkedColumnReadoutOfTriple p

/-- Both sets of changes in a column are bounded in the common lift. -/
@[expose] def SosMarkedColumnChangesBounded (d : SosMarkedColumnReadout) : Prop :=
  ∀ z : HexCoord, ∃ L U : ℤ, ∀ k : ℤ, k < L ∨ U ≤ k →
    d.2 (z.1,z.2,k) = (false,false)

/-- The countable tests for bounded changes define a measurable event. -/
theorem measurableSet_sosMarkedColumnChangesBounded :
    MeasurableSet {ω : SosMarkedColumnData | SosMarkedColumnChangesBounded ω.2} := by
  unfold SosMarkedColumnChangesBounded
  simp only [Set.setOf_forall, Set.setOf_exists]
  exact MeasurableSet.iInter fun z => MeasurableSet.iUnion fun L : ℤ =>
    MeasurableSet.iUnion fun U : ℤ => MeasurableSet.iInter fun k : ℤ =>
      MeasurableSet.iInter fun _ : k < L ∨ U ≤ k =>
        (measurableSet_singleton _).preimage
          ((measurable_pi_apply (z.1,z.2,k)).comp (measurable_snd.comp measurable_snd))

private theorem markedGraphReadout_of_bounded_antitone (ω : SosMarkedColumnData)
    (hb : SosMarkedColumnChangesBounded ω.2)
    (ha : ∀ (j : Fin 2) (z : HexCoord), Antitone (stageSpin ω.2 j z)) :
    SosMarkedGraphReadout ω := by
  have hg (j : Fin 2) (z : HexCoord) :
      ∃ h : ℤ, stageSpin ω.2 j z = fun k => decide (k < h) := by
    obtain ⟨L,U,hLU⟩ := hb z
    let f := stageSpin ω.2 j z
    suffices he : HasEnds f from ⟨charge f, sorted_unique f he f he (ha j z) rfl⟩
    refine ⟨⟨min L (ω.2.1 z), ?_⟩, ⟨max U (ω.2.1 z), ?_⟩⟩
    · intro k hk
      have hL := hk.trans_le (min_le_left L _)
      have hr := hk.trans_le (min_le_right L _)
      simp [f, stageSpin, hLU k (Or.inl hL), hr]
    · intro k hk
      have hU := (le_max_left U _).trans hk
      have hr := not_lt_of_ge ((le_max_right U _).trans hk)
      simp [f, stageSpin, hLU k (Or.inr hU), hr]
  choose h hh using hg
  let p : SosPhysicalTriple := fun j z => if j = 2 then ω.2.1 z else h (if j = 0 then 0 else 1) z
  refine ⟨p, Prod.ext rfl ?_⟩
  funext c
  obtain ⟨x,y,k⟩ := c
  have h0 := congrFun (hh 0 (x,y)) k
  have h1 := congrFun (hh 1 (x,y)) k
  change stageSpin ω.2 0 (x,y) k = _ at h0
  change stageSpin ω.2 1 (x,y) k = _ at h1
  change ω.2.2 (x,y,k) = (sosMarkedColumnReadoutOfTriple p).2 (x,y,k)
  simp only [sosMarkedColumnReadoutOfTriple, p, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
  rw [← h0, ← h1]
  by_cases hr : k < ω.2.1 (x,y) <;>
    cases hf : (ω.2.2 (x,y,k)).1 <;> cases hs : (ω.2.2 (x,y,k)).2 <;>
    exact Prod.ext (by simp [stageSpin, hr, hf]) (by simp [stageSpin, hr, hf, hs])

/-- Finite changes in the projected history give both ends. Vertical order
passes through weak convergence by testing two spin coordinates at a time. -/
theorem sosMarkedGraphReadout_ae_of_conditioned_convergence
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ → ℕ+)
    (Q : ProbabilityMeasure SosMarkedColumnData)
    (hlocal : Tendsto (fun k => conditionProbabilityMeasure
      (sosPhysicalDiagonalLaw β hβ (n := n k) (Θ₁ := Θ₁ k) (Θ₂ := Θ₂ k)
        sosMarkedColumnObservation) (physicalPalmCylinder SosMarkedColumnReadout)) atTop (𝓝 Q))
    (hb : ∀ᵐ ω ∂(Q : Measure SosMarkedColumnData), SosMarkedColumnChangesBounded ω.2) :
    ∀ᵐ ω ∂(Q : Measure SosMarkedColumnData), SosMarkedGraphReadout ω := by
  have horder (j : Fin 2) (z : HexCoord) (a b : ℤ) :
      ∀ᵐ ω ∂(Q : Measure SosMarkedColumnData), a ≤ b →
        stageSpin ω.2 j z b ≤ stageSpin ω.2 j z a := by
    by_cases hab : a ≤ b
    · let E : Set SosMarkedColumnData :=
        {ω | ¬stageSpin ω.2 j z b ≤ stageSpin ω.2 j z a}
      have hE : IsClopen E := by
        exact (isClopen_discrete {u : Bool × Bool | ¬u.1 ≤ u.2}).preimage
          ((stageSpin_continuous j z b).prodMk (stageSpin_continuous j z a))
      have hzero (k : ℕ) :
          (conditionProbabilityMeasure
            (sosPhysicalDiagonalLaw β hβ (n := n k) (Θ₁ := Θ₁ k) (Θ₂ := Θ₂ k)
              sosMarkedColumnObservation) (physicalPalmCylinder SosMarkedColumnReadout) :
              Measure SosMarkedColumnData) E = 0 := by
        rw [sosPhysicalConditionedDiagonalMeasure_eq, Measure.smul_apply,
          Measure.sum_apply _ hE.2.measurableSet]
        have hout (S : PhysicalSosRoot (n k) (Θ₁ k) (Θ₂ k)) :
            sosPhysicalRootDiagonalObservation sosMarkedColumnObservation S ∉ E := by
          change ¬ ¬ stageSpin _ j z b ≤ stageSpin _ j z a
          rw [sosMarkedColumnObservation_on_atom, stageSpin_ofTriple, stageSpin_ofTriple]
          apply not_not_intro
          by_cases hb' : b < sosPhysicalTripleOfAtom S (if j = 0 then 0 else 1) z
          · simp [hb', hab.trans_lt hb']
          · simp [hb']
        simp [Measure.smul_apply, Measure.dirac_apply' _ hE.2.measurableSet, hout]
      have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hlocal hE
      have hz' (k : ℕ) : (conditionProbabilityMeasure
          (sosPhysicalDiagonalLaw β hβ (n := n k) (Θ₁ := Θ₁ k) (Θ₂ := Θ₂ k)
            sosMarkedColumnObservation) (physicalPalmCylinder SosMarkedColumnReadout)) E = 0 := by
        exact ENNReal.coe_eq_zero.mp
          ((ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure _ _).trans (hzero k))
      simp_rw [hz'] at ht
      have he0 : (Q : Measure SosMarkedColumnData) E = 0 := by
        rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
          ← tendsto_nhds_unique tendsto_const_nhds ht]
        rfl
      filter_upwards [ae_iff.mpr he0] with ω hω _
      exact hω
    · exact ae_of_all _ fun _ h => (hab h).elim
  have ha : ∀ᵐ ω ∂(Q : Measure SosMarkedColumnData),
      ∀ (j : Fin 2) (z : HexCoord), Antitone (stageSpin ω.2 j z) := by
    simpa only [Antitone] using
      (ae_all_iff.mpr fun j => ae_all_iff.mpr fun z =>
        ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => horder j z a b)
  filter_upwards [hb, ha] with ω hω hanti
  exact markedGraphReadout_of_bounded_antitone ω hω hanti

abbrev SosMarkedWindowValue (F : Finset HexCoord) :=
  {z : HexCoord // z ∈ F} → ℤ × ℤ × ℤ

private def cutCylinder (F : Finset HexCoord) (v : SosMarkedWindowValue F) :
    Set SosMarkedColumnData :=
  {ω | ∀ z : {z : HexCoord // z ∈ F},
    ω.2.1 z = (v z).2.2 ∧
    (stageSpin ω.2 0 z ((v z).1 - 1) = true ∧ stageSpin ω.2 0 z (v z).1 = false) ∧
    (stageSpin ω.2 1 z ((v z).2.1 - 1) = true ∧ stageSpin ω.2 1 z (v z).2.1 = false)}

private theorem cutCylinder_isClopen (F : Finset HexCoord) (v : SosMarkedWindowValue F) :
    IsClopen (cutCylinder F v) := by
  classical
  unfold cutCylinder
  simp only [Set.ofPred_forall, Set.ofPred_and]
  apply isClopen_iInter_of_finite
  intro z
  refine (isClopen_discrete {((v z).2.2)}).preimage
    ((continuous_apply (z : HexCoord)).comp continuous_snd.fst) |>.inter ?_
  exact ((isClopen_discrete {true}).preimage (stageSpin_continuous 0 z ((v z).1 - 1))).inter
      ((isClopen_discrete {false}).preimage (stageSpin_continuous 0 z (v z).1)) |>.inter
    (((isClopen_discrete {true}).preimage (stageSpin_continuous 1 z ((v z).2.1 - 1))).inter
      ((isClopen_discrete {false}).preimage (stageSpin_continuous 1 z (v z).2.1)))

private theorem cutCylinder_iff
    (F : Finset HexCoord) (v : SosMarkedWindowValue F) (ω : SosMarkedColumnData)
    (p : SosPhysicalTriple) (hp : ω.2 = sosMarkedColumnReadoutOfTriple p) :
    ω ∈ cutCylinder F v ↔ sosPhysicalTripleWindow F p = v := by
  change (∀ z : {z : HexCoord // z ∈ F}, _) ↔ _
  constructor
  · intro h
    funext z
    have hz := h z
    generalize hv : v z = w
    obtain ⟨a,b,c⟩ := w
    rw [hp, hv] at hz
    simp only [stageSpin_ofTriple] at hz
    have ha₁ : a - 1 < p 0 z := of_decide_eq_true hz.2.1.1
    have ha₂ : ¬ a < p 0 z := of_decide_eq_false hz.2.1.2
    have hb₁ : b - 1 < p 1 z := of_decide_eq_true hz.2.2.1
    have hb₂ : ¬ b < p 1 z := of_decide_eq_false hz.2.2.2
    have hc : p 2 z = c := hz.1
    change (p 0 z, p 1 z, p 2 z) = (a,b,c)
    have ha : p 0 z = a := by omega
    have hb : p 1 z = b := by omega
    exact Prod.ext ha (Prod.ext hb hc)
  · rintro rfl z
    rw [hp]
    have h₁₀ : (1 : Fin 2) ≠ 0 := by decide
    simp only [stageSpin_ofTriple, sosPhysicalTripleWindow, ite_true, ite_eq_right h₁₀]
    have ha : p 0 z - 1 < p 0 z := by omega
    have hb : p 1 z - 1 < p 1 z := by omega
    exact ⟨rfl, ⟨decide_eq_true ha, decide_eq_false (lt_irrefl _)⟩,
      ⟨decide_eq_true hb, decide_eq_false (lt_irrefl _)⟩⟩

noncomputable local instance (F : Finset HexCoord) : Encodable (SosMarkedWindowValue F) :=
  Encodable.ofCountable _

private def cutAt (F : Finset HexCoord) (j : ℕ) : Set SosMarkedColumnData :=
  match Encodable.decode (α := SosMarkedWindowValue F) j with
  | none => ∅
  | some v => cutCylinder F v

private def cutValue (F : Finset HexCoord) (j : ℕ) : SosMarkedWindowValue F :=
  (Encodable.decode j).getD (fun _ => (0,0,0))

private theorem cutAt_isClopen (F : Finset HexCoord) (j : ℕ) :
    IsClopen (cutAt F j) := by
  unfold cutAt
  split
  · exact isClopen_empty
  · exact cutCylinder_isClopen F _

private def cutCell (F : Finset HexCoord) : ℕ → Set SosMarkedColumnData :=
  disjointed (cutAt F)

private theorem cutCell_isClopen (F : Finset HexCoord) (j : ℕ) :
    IsClopen (cutCell F j) :=
  disjointedRec (fun _ i hi => hi.diff (cutAt_isClopen F i)) (cutAt_isClopen F j)

private theorem cutCell_cover (F : Finset HexCoord) (ω : SosMarkedColumnData)
    (p : SosPhysicalTriple) (hp : ω.2 = sosMarkedColumnReadoutOfTriple p) :
    ∃ j, ω ∈ cutCell F j := by
  apply Set.mem_iUnion.mp
  unfold cutCell
  rw [iUnion_disjointed]
  refine Set.mem_iUnion.mpr ⟨Encodable.encode (sosPhysicalTripleWindow F p), ?_⟩
  simpa only [cutAt, Encodable.encodek] using
    (cutCylinder_iff F (sosPhysicalTripleWindow F p) ω p hp).mpr rfl

private theorem readoutDecoder_exists (F : Finset HexCoord) :
    ∃ f : SosMarkedColumnData → SosMarkedWindowValue F,
      Measurable f ∧ ∀ j ω, ω ∈ cutCell F j → f ω = cutValue F j := by
  apply exists_measurable_piecewise (cutCell F)
    (fun j => (cutCell_isClopen F j).2.measurableSet)
    (fun j _ => cutValue F j) (fun _ => measurable_const)
  intro i j hij ω hω
  exact (Set.disjoint_left.mp (disjoint_disjointed (cutAt F) hij) hω.1 hω.2).elim

private theorem readoutDecoder_eq (F : Finset HexCoord)
    (ω : SosMarkedColumnData) (p : SosPhysicalTriple) (hp : ω.2 = sosMarkedColumnReadoutOfTriple p) :
    (readoutDecoder_exists F).choose ω = sosPhysicalTripleWindow F p := by
  obtain ⟨j, hj⟩ := cutCell_cover F ω p hp
  have hmem : ω ∈ cutAt F j := disjointed_le (cutAt F) j hj
  rw [(readoutDecoder_exists F).choose_spec.2 j ω hj]
  unfold cutAt at hmem
  unfold cutValue
  cases h : Encodable.decode (α := SosMarkedWindowValue F) j with
  | none => simp [h] at hmem
  | some v =>
    simp only [h, Option.getD_some] at hmem ⊢
    exact ((cutCylinder_iff F v ω p hp).mp hmem).symm

/-- A single measurable decoder works for the limiting readout and every
physical atom, including wrapping components. Its finite certificates
test both stage cuts in each column. The a.e. hypothesis is graph
realization of the projected marks under the conditioned limit law. -/
def sosPhysicalWindowDecoder_of_markedReadout
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ → ℕ+)
    (Q : ProbabilityMeasure SosMarkedColumnData)
    (hQ : ∀ᵐ ω ∂(Q : Measure SosMarkedColumnData), SosMarkedGraphReadout ω)
    (F : Finset HexCoord) :
    WindowDecoder SosMarkedColumnData SosPhysicalTriple (SosMarkedWindowValue F)
      (fun k => conditionProbabilityMeasure
        (sosPhysicalDiagonalLaw β hβ (n := n k) (Θ₁ := Θ₁ k) (Θ₂ := Θ₂ k)
          sosMarkedColumnObservation) (physicalPalmCylinder SosMarkedColumnReadout)) Q
      (fun k => sosPhysicalTripleLaw β hβ (n k) (Θ₁ k) (Θ₂ k)) where
  decode := (readoutDecoder_exists F).choose
  decodeMeasurable := (readoutDecoder_exists F).choose_spec.1
  observe := sosPhysicalTripleWindow F
  observeContinuous := sosPhysicalTripleWindow_continuous F
  finiteVolumeDecode := fun _ => (readoutDecoder_exists F).choose
  finiteVolumeDecodeMeasurable := fun _ => (readoutDecoder_exists F).choose_spec.1
  finiteVolumeRepresentation := by
    intro k
    apply Subtype.ext
    exact sosPhysicalWindowLaw_eq_map_of_atomDecoder β hβ sosMarkedColumnObservation F _
      (readoutDecoder_exists F).choose_spec.1 (fun S =>
        readoutDecoder_eq F _ _ (sosMarkedColumnObservation_on_atom S))
  patchCylinder := cutCell F
  patchCylinderClopen := cutCell_isClopen F
  patchValue := cutValue F
  decodeOnPatch := (readoutDecoder_exists F).choose_spec.2
  patchCover := by
    filter_upwards [hQ] with ω hω
    obtain ⟨p, hp⟩ := hω
    exact cutCell_cover F ω p hp
  patchThreshold := fun _ => 0
  patchAgreement := fun j _ _ => (readoutDecoder_exists F).choose_spec.2 j
  diagonalTranslate := fun _ => id
  physicalReroot := fun _ => id
  physicalRerootContinuous := fun _ => continuous_id
  translationCovariant := fun _ _ => rfl

/-- Projected conditioned local convergence yields the physical window
limit through the same marked readout decoder. -/
theorem sosPhysicalWindowConverges_of_markedReadout
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ → ℕ+)
    (Q : ProbabilityMeasure SosMarkedColumnData)
    (hQ : ∀ᵐ ω ∂(Q : Measure SosMarkedColumnData), SosMarkedGraphReadout ω)
    (hlocal : Tendsto (fun k => conditionProbabilityMeasure
      (sosPhysicalDiagonalLaw β hβ (n := n k) (Θ₁ := Θ₁ k) (Θ₂ := Θ₂ k)
        sosMarkedColumnObservation) (physicalPalmCylinder SosMarkedColumnReadout)) atTop (𝓝 Q))
    (F : Finset HexCoord) :
    Tendsto (fun k => (sosPhysicalTripleLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
      (sosPhysicalTripleWindow F)) atTop
      (𝓝 (Q.map (sosPhysicalWindowDecoder_of_markedReadout β hβ n Θ₁ Θ₂ Q hQ F).decode)) :=
  physical_reconstruction_finite_patch_limit_of_conditioned_local_convergence _ _ _
    (sosPhysicalWindowDecoder_of_markedReadout β hβ n Θ₁ Θ₂ Q hQ F) hlocal

/-- A continuous common-lift readout of the conditioned complete-history laws
feeds the physical decoder. The finite-volume comparison is needed only eventually,
and finite changes of the limiting histories give the graph support, §6.4 [`sec:sos-physical-limit`]. -/
theorem sosPhysicalWindowConverges_of_historyProjection
    {History : Type*} [TopologicalSpace History] [MeasurableSpace History]
    [OpensMeasurableSpace History]
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ → ℕ+)
    (P : ℕ → ProbabilityMeasure History) (Q : ProbabilityMeasure History)
    (project : History → SosMarkedColumnData) (hproject : Continuous project)
    (hlocal : Tendsto P atTop (𝓝 Q))
    (hfinite : ∀ᶠ k in atTop,
      (P k).map project = conditionProbabilityMeasure
        (sosPhysicalDiagonalLaw β hβ (n := n k) (Θ₁ := Θ₁ k) (Θ₂ := Θ₂ k)
          sosMarkedColumnObservation) (physicalPalmCylinder SosMarkedColumnReadout))
    (hb : ∀ᵐ ω ∂(Q.map project : Measure SosMarkedColumnData),
      SosMarkedColumnChangesBounded ω.2) (F : Finset HexCoord) :
    ∃ decode : SosMarkedColumnData → SosMarkedWindowValue F,
      Measurable decode ∧
        Tendsto (fun k => (sosPhysicalTripleLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
          (sosPhysicalTripleWindow F)) atTop (𝓝 ((Q.map project).map decode)) := by
  have hcond :=
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P Q hlocal hproject).congr' hfinite
  have hgraph := sosMarkedGraphReadout_ae_of_conditioned_convergence
    β hβ n Θ₁ Θ₂ (Q.map project) hcond hb
  let D := sosPhysicalWindowDecoder_of_markedReadout β hβ n Θ₁ Θ₂ (Q.map project) hgraph F
  exact ⟨D.decode, D.decodeMeasurable,
    sosPhysicalWindowConverges_of_markedReadout β hβ n Θ₁ Θ₂ (Q.map project) hgraph hcond F⟩

/-- The complete measurable decoder obtained from the singleton
column certificates. Each certificate determines all three heights. -/
def sosDecodeMarkedTriple (ω : SosMarkedColumnData) : SosPhysicalTriple :=
  fun j z =>
    let a := (readoutDecoder_exists ({z} : Finset HexCoord)).choose ω
      ⟨z, Finset.mem_singleton_self z⟩
    if j = 0 then a.1 else if j = 1 then a.2.1 else a.2.2

theorem sosDecodeMarkedTriple_measurable : Measurable sosDecodeMarkedTriple := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro z
  have h := (measurable_pi_apply ⟨z, Finset.mem_singleton_self z⟩).comp
    (readoutDecoder_exists ({z} : Finset HexCoord)).choose_spec.1
  fin_cases j
  · exact measurable_fst.comp h
  · exact measurable_fst.comp (measurable_snd.comp h)
  · exact measurable_snd.comp (measurable_snd.comp h)

/-- On every graph readout the complete decoder gives the original
physical triple, so it agrees with all finite window decoders. -/
theorem sosDecodeMarkedTriple_eq (ω : SosMarkedColumnData) (p : SosPhysicalTriple)
    (hp : ω.2 = sosMarkedColumnReadoutOfTriple p) :
    sosDecodeMarkedTriple ω = p := by
  funext j z
  unfold sosDecodeMarkedTriple
  rw [readoutDecoder_eq _ ω p hp]
  fin_cases j <;> rfl

/-- Under physical rerooting each flag follows its cube and the reference
height is subtracted from all three stages. -/
@[expose] def sosMarkedColumnShift (v : HexCoord) (d : SosMarkedColumnReadout) : SosMarkedColumnReadout :=
  (fun z => d.1 (z + v) - d.1 v,
    fun c => d.2 (c.1 + v.1, c.2.1 + v.2, c.2.2 + d.1 v))

theorem sosMarkedColumnReadoutOfTriple_shift (v : HexCoord) (p : SosPhysicalTriple) :
    sosMarkedColumnReadoutOfTriple (sosPhysicalTripleShift v p) =
      sosMarkedColumnShift v (sosMarkedColumnReadoutOfTriple p) := by
  apply Prod.ext
  · rfl
  funext c
  rcases c with ⟨x,y,k⟩
  have he (j : Fin 3) :
      k < p j (x + v.1, y + v.2) - p 2 v ↔ k + p 2 v < p j (x + v.1, y + v.2) := by omega
  simp only [sosMarkedColumnReadoutOfTriple, sosMarkedColumnShift, sosPhysicalTripleShift]
  simp only [Prod.add_def, he]

/-- Covariance of the full decoded SOS triple on the common graph
event. The raw matching coordinates can be carried through independently. -/
theorem sosDecodeMarkedTriple_shift (v : HexCoord) (ω η : SosMarkedColumnData)
    (hω : SosMarkedGraphReadout ω) (hη : η.2 = sosMarkedColumnShift v ω.2) :
    sosDecodeMarkedTriple η = sosPhysicalTripleShift v (sosDecodeMarkedTriple ω) := by
  obtain ⟨p, hp⟩ := hω
  rw [sosDecodeMarkedTriple_eq ω p hp]
  apply sosDecodeMarkedTriple_eq
  rw [hη, hp, sosMarkedColumnReadoutOfTriple_shift]

/-- The complete decoder identifies every finite physical window of the
limit of the actual conditioned marked laws. -/
theorem sosPhysicalWindowsConverge_of_decodedMarkedLaw
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ → ℕ+)
    (Q : ProbabilityMeasure SosMarkedColumnData)
    (hQ : ∀ᵐ ω ∂(Q : Measure SosMarkedColumnData), SosMarkedGraphReadout ω)
    (hlocal : Tendsto (fun k => conditionProbabilityMeasure
      (sosPhysicalDiagonalLaw β hβ (n := n k) (Θ₁ := Θ₁ k) (Θ₂ := Θ₂ k)
        sosMarkedColumnObservation) (physicalPalmCylinder SosMarkedColumnReadout)) atTop (𝓝 Q))
    (F : Finset HexCoord) :
    Tendsto (fun k => (sosPhysicalTripleLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map
      (sosPhysicalTripleWindow F)) atTop
      (𝓝 ((Q.map sosDecodeMarkedTriple).map (sosPhysicalTripleWindow F))) := by
  have he : Q.map (sosPhysicalWindowDecoder_of_markedReadout β hβ n Θ₁ Θ₂ Q hQ F).decode =
      (Q.map sosDecodeMarkedTriple).map (sosPhysicalTripleWindow F) := by
    apply Subtype.ext
    change (Q.map (sosPhysicalWindowDecoder_of_markedReadout β hβ n Θ₁ Θ₂ Q hQ F).decode :
      Measure (SosMarkedWindowValue F)) =
      ((Q.map sosDecodeMarkedTriple).map (sosPhysicalTripleWindow F) : Measure (SosMarkedWindowValue F))
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (sosPhysicalTripleWindow_continuous F).measurable
      sosDecodeMarkedTriple_measurable]
    apply Measure.map_congr
    filter_upwards [hQ] with ω ⟨p, hp⟩
    change (readoutDecoder_exists F).choose ω =
      sosPhysicalTripleWindow F (sosDecodeMarkedTriple ω)
    rw [readoutDecoder_eq F ω p hp, sosDecodeMarkedTriple_eq ω p hp]
  rw [← he]
  exact sosPhysicalWindowConverges_of_markedReadout β hβ n Θ₁ Θ₂ Q hQ hlocal F

end
end TiltedIsing.Impl.Transfer
end
