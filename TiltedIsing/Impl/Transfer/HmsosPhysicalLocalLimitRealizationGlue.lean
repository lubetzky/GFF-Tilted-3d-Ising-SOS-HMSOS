-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCanonicalLaw
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCylinderSupport
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAnchoringRigidity
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitEmbeddedMonotonicity
import TiltedIsing.Impl.Sos.SmallLocalityStateEquiv
import TiltedIsing.Impl.Tetris.QuotientInjectivity
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Realization of compatible limiting HMSOS windows

The proper lift supplies the reference and its ends (the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]).
A separate gluing argument assembles the locally realizable marked lists
used in the decoder and charge calculation (the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Hmsos
open scoped Classical ENNReal
noncomputable section

noncomputable local instance realizationQuotientSiteDecidableEq (Q : FiniteTransverseQuotient) :
    DecidableEq (TransverseQuotientSites Q) := Classical.decEq _

/-- Simultaneous finite-window realization over a fixed proper reference.
The comparison includes every subwindow of the test window. -/
def HmsosPlanarWindowsRealizable (φ : PlanarFootprintReference)
    (D : HmsosCommonDecoration) : Prop :=
  ∀ A : Finset HexVertex, ∃ σ : HmsosPlanarDefectConfiguration φ,
    ∀ B ⊆ A, D B = hmsosCommonPlanarObservation φ σ B

/-- Compatible finite-window realizations over one lift determine a
single admissible family with the original observation in every window. -/
theorem hmsosPlanarWindowsRealizable_glue
    (φ : PlanarFootprintReference) (D : HmsosCommonDecoration)
    (h : HmsosPlanarWindowsRealizable φ D) :
    ∃ σ : HmsosPlanarDefectConfiguration φ,
      ∀ A, D A = hmsosCommonPlanarObservation φ σ A := by
  choose S hS using h
  let marks (A : Finset HexVertex) := hmsosPlanarDefectList φ (S A) A
  have same (A B : Finset HexVertex) (hAB : A ⊆ B) :
      marks A = hmsosPlanarDefectList φ (S B) A := by
    apply hmsosCommonList_eq_of_admissible φ
    · exact fun d hd => (S A).admissible d ((mem_hmsosPlanarDefectList φ (S A) A d).mp hd).1
    · exact fun d hd => (S B).admissible d ((mem_hmsosPlanarDefectList φ (S B) A d).mp hd).1
    · exact Sum.inl.inj ((hS A A (Finset.Subset.refl A)).symm.trans (hS B A hAB))
  let σ : HmsosPlanarDefectConfiguration φ :=
    { present := {d | ∃ A, d ∈ marks A}
      admissible := by
        rintro d ⟨A, hd⟩
        exact (S A).admissible d ((mem_hmsosPlanarDefectList φ (S A) A d).mp hd).1
      separated := by
        rintro d ⟨A, hd⟩ e ⟨B, he⟩ hne
        rw [same A (A ∪ B) Finset.subset_union_left] at hd
        rw [same B (A ∪ B) Finset.subset_union_right] at he
        exact (S (A ∪ B)).separated d ((mem_hmsosPlanarDefectList φ _ A d).mp hd).1
          e ((mem_hmsosPlanarDefectList φ _ B e).mp he).1 hne }
  refine ⟨σ, fun A => (hS A A (Finset.Subset.refl A)).trans ?_⟩
  have hlist : marks A = hmsosPlanarDefectList φ σ A := by
    apply Finset.ext
    intro d
    constructor
    · intro hd
      apply (mem_hmsosPlanarDefectList φ σ A d).mpr
      exact ⟨⟨A, hd⟩, ((mem_hmsosPlanarDefectList φ (S A) A d).mp hd).2⟩
    · intro hd
      obtain ⟨hd', hmeet⟩ := (mem_hmsosPlanarDefectList φ σ A d).mp hd
      change ∃ B, d ∈ marks B at hd'
      obtain ⟨B, hdB⟩ := hd'
      rw [same B (A ∪ B) Finset.subset_union_right] at hdB
      rw [same A (A ∪ B) Finset.subset_union_left]
      exact (mem_hmsosPlanarDefectList φ _ A d).mpr
        ⟨((mem_hmsosPlanarDefectList φ _ B d).mp hdB).1, hmeet⟩
  exact congrArg (fun F => Sum.inl (Quotient.mk hmsosPlanarCommonListSetoid F)) hlist

/-- The proper-lift source lemma gives the reference needed by realization,
on the identified raw joint law and before any defect-support assertion. -/
theorem hmsosProperReference_realizable_ae
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData),
      ∃ φ : PlanarFootprintReference, ω.1 = (fun e => decide
        ((hmsosUnsortHex e.1, hmsosUnsortHex e.2) ∈ φ.tiling)) := by
  have hends : ∀ᵐ M ∂(((Q : Measure HmsosCommonDiagonalData).map
        (hmsosDecoratedRealization M₀)).map Prod.fst),
      ∀ i : Fin 3, HasFiberEnds i (matchingSurface M) := by
    rw [hmsosPhysicalLocalLimit_realizedReferenceLaw M₀ Q L hmarg]
    exact (positive_density_proper_lift_fibers_height_unconditional L).mono fun _ h => h.1
  filter_upwards [ae_of_ae_map (hmsosDecoratedRealization_measurable M₀).aemeasurable
      (ae_of_ae_map measurable_fst.aemeasurable hends),
    hmsosPhysicalLocalLimit_rawReference_realizable_ae Q L hmarg] with ω he hω
  let M := hmsosRawMatchingRealization M₀ ω.1
  have hM : hmsosRawMatchingObservation M = ω.1 := by
    obtain ⟨N, hN⟩ := hω
    change hmsosRawMatchingObservation (hmsosRawMatchingRealization M₀ ω.1) = ω.1
    rw [← hN, hmsosRawMatchingRealization_encode]
  exact ⟨hmsosPalmPlanarReference M he,
    hM.symm.trans (hmsosPalmPlanarReference_rawMatching M he).symm⟩

/-- The planar branch of the joint limit has whole finite-mark
representatives simultaneously in every finite window, the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`].
Admissibility against the limiting reference is a separate obligation. -/
theorem hmsosJointLimit_finiteMarks_ae
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hQ : HmsosStationaryMixingDiagonalLaw Q) :
    ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), ∀ A : Finset HexVertex,
      ∃ F : Finset HmsosPlanarDefectMark,
        ω.2 A = .inl (Quotient.mk hmsosPlanarCommonListSetoid F) := by
  filter_upwards [hQ.1] with ω hω
  intro A
  obtain ⟨L, hL⟩ := hω A
  obtain ⟨F, rfl⟩ := Quotient.exists_rep L
  exact ⟨F, hL⟩

private theorem horizontal_marked_path (σ : Cube → Bool) (c : Cube)
    (ε : Bool) (δ : ℤ) (hδ : δ = -1 ∨ δ = 1) (m : ℕ)
    (hline : ∀ j : ℕ, σ (c.1 + (j : ℤ) * δ, c.2) = ε) :
    Relation.ReflTransGen
      (fun x y => σ x = ε ∧ σ y = ε ∧ TiltedIsing.StarAdj x y)
      c (c.1 + (m : ℤ) * δ, c.2) := by
  induction m with
  | zero => simpa using (Relation.ReflTransGen.refl (a := c))
  | succ m ih =>
      refine Relation.ReflTransGen.tail ih ⟨hline m, hline (m + 1), ?_⟩
      rcases hδ with rfl | rfl <;>
        simp only [TiltedIsing.StarAdj, Prod.mk.injEq, Nat.cast_succ] <;>
        constructor <;> first | omega | ring_nf <;> norm_num

/-- Once an isolated planar mark satisfies the transverse spin order,
the global plane no-bubble and surface-connectivity tests follow.
The sorting fibres have the reference ends after a finite change.
An occupied (respectively vacant) cube follows the negative
(respectively positive) first-coordinate ray to an unchanged column. -/
theorem hmsosPlanarMarkedSpin_admissible_of_localMonotonicity
    (φ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hmono : HMSOSLocalMonotonicity (hmsosPlanarMarkedSpin φ d)) :
    AdmissibleOneStep (hmsosPlanarMarkedSpin φ d) := by
  let σ := hmsosPlanarMarkedSpin φ d
  have hstay (x : Cube) (hx : x ∉ d.2) : σ x = φ.spin x := by
    simp [σ, hmsosPlanarMarkedSpin, hx]
  have hend : HasFiberEnds 2 σ :=
    sosSmallLocality_finiteChange_hasFiberEnds φ.spin σ d.2 d.2.finite_toSet hstay 2 (φ.ends 2)
  have hline (c : Cube) : Antitone (fun x : ℤ => σ (x, c.2)) :=
    antitone_int_of_succ_le (fun x => hmono.1 (x, c.2))
  obtain ⟨l, hl⟩ := (d.2.finite_toSet.image Prod.fst).bddBelow
  obtain ⟨r, hr⟩ := (d.2.finite_toSet.image Prod.fst).bddAbove
  have hcolumn (x y z : ℤ) (hx : x < l ∨ r < x) : σ (x, y, z) = φ.spin (x, y, z) := by
    apply hstay
    intro hm
    have hlo := hl ⟨(x, y, z), hm, rfl⟩
    have hhi := hr ⟨(x, y, z), hm, rfl⟩
    omega
  have hnb : PlaneNoBubble σ := by
    refine ⟨fun x => hend (x.1, x.2, 0), ?_, ?_⟩
    · intro c hc
      let m := (c.1 - l + 1).toNat + 1
      have hm : c.1 - (m : ℤ) < l := by dsimp [m]; omega
      have hsign (j : ℕ) : σ (c.1 + (j : ℤ) * (-1), c.2) = true := by
        have h := hline c (show c.1 + (j : ℤ) * (-1) ≤ c.1 by simp)
        change σ c ≤ σ (c.1 + (j : ℤ) * (-1), c.2) at h
        rw [hc] at h
        exact le_antisymm le_top h
      let x := c.1 + (m : ℤ) * (-1)
      have hx : x < l := by simpa [x, sub_eq_add_neg] using hm
      have hs : φ.spin (x, c.2) = true :=
        (hcolumn x c.2.1 c.2.2 (Or.inl hx)).symm.trans (hsign m)
      refine ⟨(x, c.2), horizontal_marked_path σ c true (-1) (Or.inl rfl) m hsign,
        ⟨(x, c.2.1), c.2.2 + 1, rfl, rfl, by change c.2.2 < c.2.2 + 1; omega, ?_⟩⟩
      intro z hz
      rw [hcolumn x c.2.1 z (Or.inl hx)]
      have h := hmsosPlanarReference_antitone_cube φ
        (show (x, c.2.1, z) ≤ (x, c.2) from ⟨le_rfl, le_rfl, by change z ≤ c.2.2; omega⟩)
      rw [hs] at h
      exact le_antisymm le_top h
    · intro c hc
      let m := (r - c.1 + 1).toNat + 1
      have hm : r < c.1 + (m : ℤ) := by dsimp [m]; omega
      have hsign (j : ℕ) : σ (c.1 + (j : ℤ) * 1, c.2) = false := by
        have h := hline c (show c.1 ≤ c.1 + (j : ℤ) * 1 by omega)
        change σ (c.1 + (j : ℤ) * 1, c.2) ≤ σ c at h
        rw [hc] at h
        exact le_antisymm h bot_le
      let x := c.1 + (m : ℤ) * 1
      have hx : r < x := by simpa [x] using hm
      have hs : φ.spin (x, c.2) = false :=
        (hcolumn x c.2.1 c.2.2 (Or.inr hx)).symm.trans (hsign m)
      refine ⟨(x, c.2), horizontal_marked_path σ c false 1 (Or.inr rfl) m hsign,
        ⟨(x, c.2.1), c.2.2, rfl, rfl, le_rfl, ?_⟩⟩
      intro z hz
      rw [hcolumn x c.2.1 z (Or.inr hx)]
      have h := hmsosPlanarReference_antitone_cube φ
        (show (x, c.2) ≤ (x, c.2.1, z) from ⟨le_rfl, le_rfl, hz⟩)
      rw [hs] at h
      exact le_antisymm h bot_le
  exact (admissibleOneStep_iff_planeNoBubble σ).2
    ⟨hnb, quotientPlaneNoBubble_surfaceConnected σ hnb⟩

private theorem quotient_component_subset (Q : FiniteTransverseQuotient)
    (U D : Finset (TransverseQuotientSites Q))
    (hD : D ∈ quotientSupportComponentFamily Q U) : D ⊆ U := by
  obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hD
  intro x hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
  exact y.property

/-- A full embedded torus mark is an admissible finite planar defect over
the lifted periodic reference. This is the local admissibility part of
§6.3.1 [`sec:hmsos-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`], before comparison with the limiting
reference. The support carries every changed cube in its sorting fibre. -/
theorem hmsosEmbeddedPeriodicMark_admissible_of_supportLift {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
      (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight σ))
    (S : Finset Square)
    (hne : (hmsosEmbeddedPeriodicMark ψ σ D S).1.Nonempty)
    (hconn : SqStarConnected ((hmsosEmbeddedPeriodicMark ψ σ D S).1 : Set Square))
    (hinj : Set.InjOn (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂)
      (nbhd2 ((hmsosEmbeddedPeriodicMark ψ σ D S).1 : Set Square)))
    (hproj : (hmsosEmbeddedPeriodicMark ψ σ D S).1.image
      (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂) = D) :
    HmsosPlanarMarkAdmissible (hmsosPeriodicPlanarReference ψ)
      (hmsosEmbeddedPeriodicMark ψ σ D S) := by
  classical
  let m := hmsosEmbeddedPeriodicMark ψ σ D S
  let E := m.1
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let U := quotientFiberDefectSupportFinset Q ψ.quotientHeight σ
  have hE (x : Square) :
      x ∈ E ↔ x ∈ S ∧ (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) ∈ D :=
    Finset.mem_filter
  have hdiff (c : Cube) :
      c ∈ m.2 ↔ squareOfCube c ∈ E ∧ σ.val c ≠ ψ.sortSpin c := by
    simp only [m, hmsosEmbeddedPeriodicMark, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, hmsosIsolatedSpinChange, ψ.quotientHeight_spin, hE]
    by_cases h : (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∈ D
    · simp [h]
    · simp [h]
  have hsubset : D ⊆ U := quotient_component_subset Q U D hD
  have himage : m.2.image squareOfCube = E := by
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
      exact ((hdiff c).mp hc).1
    · intro hx
      have hxU : (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) ∈ U :=
        hsubset ((hE x).mp hx).2
      have hplane : x ∈ PlaneDiffSupport σ.val ψ.quotientHeight.val := by
        rw [quotientFiberDefectSupport_lift Q ψ.quotientHeight σ]
        exact hxU
      have hne : column σ.val x ≠ column ψ.sortSpin x := by
        rw [← ψ.quotientHeight_spin]
        exact hplane
      obtain ⟨z, hz⟩ := Function.ne_iff.mp hne
      exact Finset.mem_image.mpr ⟨(x.1, x.2, z),
        (hdiff _).mpr ⟨by simpa [squareOfCube], hz⟩, rfl⟩
  have horder := hmsosEmbeddedPeriodicMark_localMonotonicity ψ σ hmono D hD S
    hinj hproj
  refine ⟨hne, hconn, himage,
    hmsosPlanarMarkedSpin_admissible_of_localMonotonicity _ _ horder, horder, ?_⟩
  have hspin (c : Cube) :
      hmsosPlanarMarkedSpin (hmsosPeriodicPlanarReference ψ) m c =
        if squareOfCube c ∈ E then σ.val c else ψ.sortSpin c := by
    simpa only [hE] using hmsosEmbeddedPeriodicMark_spin ψ σ D S c
  funext c
  have hstay (z : ℤ) : squareOfCube (setCubeCoord c 2 z) = squareOfCube c := rfl
  have hf : fiber 2 (hmsosPlanarMarkedSpin (hmsosPeriodicPlanarReference ψ) m) c =
      if squareOfCube c ∈ E then column σ.val (squareOfCube c)
        else column ψ.sortSpin (squareOfCube c) := by
    split_ifs with hm <;> funext z
    · change hmsosPlanarMarkedSpin (hmsosPeriodicPlanarReference ψ) m
        (setCubeCoord c 2 z) = _
      rw [hspin, hstay, if_pos hm]
      rfl
    · change hmsosPlanarMarkedSpin (hmsosPeriodicPlanarReference ψ) m
        (setCubeCoord c 2 z) = _
      rw [hspin, hstay, if_neg hm]
      rfl
  change sorted (fiber 2 (hmsosPlanarMarkedSpin (hmsosPeriodicPlanarReference ψ) m) c)
    (cubeCoord c 2) = ψ.sortSpin c
  rw [hf]
  split_ifs
  · rw [sorted, σ.property.2.2, ← ψ.quotientHeight_spin]
    rfl
  · rw [← ψ.quotientHeight_spin]
    have hc : column (sosSpin ψ.quotientHeight.val) (squareOfCube c) =
      fun z => decide (z < ψ.quotientHeight.val (squareOfCube c)) := rfl
    rw [hc, sorted, charge_graphColumn]
    rfl

/-- The observed embedded mark is admissible over its lifted periodic reference. -/
theorem hmsosEmbeddedPeriodicMark_admissible {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
      (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight σ))
    (A : Finset HexVertex) (S : Finset Square)
    (hemb : HmsosEmbeddedSupport ψ A D (hmsosEmbeddedPeriodicMark ψ σ D S).1) :
    HmsosPlanarMarkAdmissible (hmsosPeriodicPlanarReference ψ)
      (hmsosEmbeddedPeriodicMark ψ σ D S) :=
  hmsosEmbeddedPeriodicMark_admissible_of_supportLift ψ σ hmono D hD S
    hemb.1 hemb.2.1 hemb.2.2.1 hemb.2.2.2.1

/-- A finite mark's admissibility is preserved by changing the reference
while keeping the whole sorting columns in the support's two-neighbourhood.
The occupied and vacant ends are already part of both proper references. -/
theorem hmsosPlanarMarkAdmissible_of_columnAgreement
    (φ ψ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hd : HmsosPlanarMarkAdmissible ψ d)
    (href : ∀ c, squareOfCube c ∈ nbhd2 (d.1 : Set Square) → φ.spin c = ψ.spin c) :
    HmsosPlanarMarkAdmissible φ d := by
  have hnear (x y : Square) (hx : x ∈ d.1) (hxy : x = y ∨ SqStarAdj x y) :
      y ∈ nbhd2 (d.1 : Set Square) := by
    have hdist : sqStarDist y x ≤ 2 := by
      rcases hxy with rfl | hxy
      · simp [sqStarDist_eq_supDist]
      · rw [sqStarDist_eq_supDist]
        exact (sqStarGraph.adj_symm hxy).2.le.trans (by norm_num)
    exact (sInf_le ⟨x, hx, rfl⟩ :
      sqStarDistToSet y (d.1 : Set Square) ≤ (sqStarDist y x : WithTop ℕ)).trans
        (WithTop.coe_le_coe.mpr hdist)
  have heq (c : Cube) (hc : squareOfCube c ∈ nbhd2 (d.1 : Set Square)) :
      hmsosPlanarMarkedSpin φ d c = hmsosPlanarMarkedSpin ψ d c := by
    simp only [hmsosPlanarMarkedSpin, href c hc]
  have hsame (c : Cube) (hc : squareOfCube c ∉ d.1) :
      hmsosPlanarMarkedSpin φ d c = φ.spin c := by
    have hn : c ∉ d.2 := fun h => hc (hd.2.2.1 ▸ Finset.mem_image_of_mem squareOfCube h)
    simp [hmsosPlanarMarkedSpin, hn]
  have hanti (i : Fin 3) (hi : AntitoneIn i (hmsosPlanarMarkedSpin ψ d)) :
      AntitoneIn i (hmsosPlanarMarkedSpin φ d) := by
    intro c
    let b := stepCube c i
    have hxy : squareOfCube c = squareOfCube b ∨ SqStarAdj (squareOfCube c) (squareOfCube b) := by
      fin_cases i <;>
        simp [b, stepCube, setCubeCoord, cubeCoord, squareOfCube, SqStarAdj, Prod.ext_iff]
    change hmsosPlanarMarkedSpin φ d b ≤ hmsosPlanarMarkedSpin φ d c
    by_cases hc : squareOfCube c ∈ d.1
    · rw [heq b (hnear _ _ hc hxy), heq c (hnear _ _ hc (Or.inl rfl))]
      exact hi c
    by_cases hb : squareOfCube b ∈ d.1
    · have hyx : squareOfCube b = squareOfCube c ∨ SqStarAdj (squareOfCube b) (squareOfCube c) :=
        hxy.elim (fun h => Or.inl h.symm) (fun h => Or.inr (sqStarGraph.adj_symm h))
      rw [heq b (hnear _ _ hb (Or.inl rfl)), heq c (hnear _ _ hb hyx)]
      exact hi c
    · rw [hsame b hb, hsame c hc]
      exact hmsosPlanarReference_antitone φ i c
  have hmono : HMSOSLocalMonotonicity (hmsosPlanarMarkedSpin φ d) :=
    ⟨hanti 0 hd.2.2.2.2.1.1, hanti 1 hd.2.2.2.2.1.2⟩
  refine ⟨hd.1, hd.2.1, hd.2.2.1,
    hmsosPlanarMarkedSpin_admissible_of_localMonotonicity φ d hmono, hmono, ?_⟩
  funext c
  have hcol (z : ℤ) : squareOfCube (setCubeCoord c 2 z) = squareOfCube c := rfl
  by_cases hc : squareOfCube c ∈ d.1
  · have hnb := hnear _ _ hc (Or.inl rfl)
    have hf : fiber 2 (hmsosPlanarMarkedSpin φ d) c =
        fiber 2 (hmsosPlanarMarkedSpin ψ d) c := by
      funext z
      exact heq _ (hcol z ▸ hnb)
    have ht : tetris 2 (hmsosPlanarMarkedSpin φ d) c =
        tetris 2 (hmsosPlanarMarkedSpin ψ d) c := by
      simp only [tetris, hf]
    rw [ht, hd.2.2.2.2.2, href c hnb]
  · have hf : fiber 2 (hmsosPlanarMarkedSpin φ d) c = fiber 2 φ.spin c := by
      funext z
      exact hsame _ (hcol z ▸ hc)
    have ht : tetris 2 (hmsosPlanarMarkedSpin φ d) c = tetris 2 φ.spin c := by
      simp only [tetris, hf]
    rw [ht, tetris_eq_self_of_antitone 2 φ.spin (φ.ends 2) (hmsosPlanarReference_antitone φ 2)]

/-- One planar configuration realizes all subwindows of `A` and each
component seen in `A` has at most `r` transverse squares. The marks
retain all changed cubes and their sorting coordinates. -/
def HmsosWindowComponentRealization (φ : PlanarFootprintReference)
    (D : HmsosCommonDecoration) (A : Finset HexVertex) (r : ℕ) : Prop :=
  ∃ σ : HmsosPlanarDefectConfiguration φ,
    (∀ B ⊆ A, D B = hmsosCommonPlanarObservation φ σ B) ∧
    ∀ d ∈ hmsosPlanarDefectList φ σ A, d.1.card ≤ r

/-- Borel–Cantelli on the whole-window component events, followed by
countable simultaneous gluing. The input estimate is on failure of
bounded *admissible realization* over the selected limiting reference,
so this helper can use a component tail only after transferring the full
marks from the finite-volume law. -/
theorem hmsosValidPlanarDiagonalData_ae_of_summable_component_windows
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (reference : HmsosCommonDiagonalData → PlanarFootprintReference)
    (href : ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData),
      ω.1 = (fun e => decide
        ((hmsosUnsortHex e.1, hmsosUnsortHex e.2) ∈ (reference ω).tiling)))
    (htail : ∀ A : Finset HexVertex, (∑' r : ℕ, (Q : Measure HmsosCommonDiagonalData)
      {ω | ¬ HmsosWindowComponentRealization (reference ω) ω.2 A r}) ≠ ∞) :
    ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω := by
  have hall : ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), ∀ A : Finset HexVertex,
      ∃ r : ℕ, HmsosWindowComponentRealization (reference ω) ω.2 A r := by
    rw [ae_all_iff]
    intro A
    filter_upwards [ae_eventually_notMem (htail A)] with ω hω
    obtain ⟨r, hr⟩ := hω.exists
    exact ⟨r, Classical.not_not.mp hr⟩
  filter_upwards [href, hall] with ω hφ h
  obtain ⟨σ, hσ⟩ := hmsosPlanarWindowsRealizable_glue (reference ω) ω.2
    (fun A => let ⟨_, σA, hB, _⟩ := h A; ⟨σA, hB⟩)
  exact ⟨reference ω, σ, hφ, hσ⟩

/-- Deterministic proof ingredient of the local decoding step,
the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The common planar list classes in finite cylinders
have simultaneous admissible representatives over the proper lift. -/
def HmsosJointWindowRealization : Prop :=
  ∀ (n Θ₁ Θ₂ : ℕ → ℕ+) (θ₁ θ₂ : ℝ), 0 < θ₁ → 0 < θ₂ →
    HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
    ∀ observe, HmsosCommonObservationSystemFaithful observe →
    ∀ (ω : HmsosCommonDiagonalData) (φ : PlanarFootprintReference),
      ω.1 = (fun e => decide ((hmsosUnsortHex e.1, hmsosUnsortHex e.2) ∈ φ.tiling)) →
      (∀ A, ∃ L, ω.2 A = .inl L) →
      HmsosCylinderApproximable n Θ₁ Θ₂ observe ω →
      HmsosPlanarWindowsRealizable φ ω.2

/-- Transfer the proper-lift theorem and finite-cylinder support to one
simultaneous family, conditional on deterministic window realization. -/
theorem hmsosValidPlanarDiagonalData_ae_of_window_realization
    (hwindow : HmsosJointWindowRealization) (β θ₁ θ₂ : ℝ)
    (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (n Θ₁ Θ₂ : ℕ → ℕ+) (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (observe : ∀ n Θ₁ Θ₂ : ℕ+,
      PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (ho : HmsosCommonObservationSystemFaithful observe)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hQ : HmsosStationaryMixingDiagonalLaw Q)
    (hconv : HmsosCommonDiagonalConverges β θ₁ θ₂ observe Q)
    (M₀ : PlaneHoneycombMatching) (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω := by
  filter_upwards [hmsosProperReference_realizable_ae M₀ Q L hmarg, hQ.1,
    hmsosJointLimit_cylinderSupport_ae β θ₁ θ₂ hβ n Θ₁ Θ₂ hw observe Q hconv] with ω hr hp ha
  obtain ⟨φ, hφ⟩ := hr
  obtain ⟨σ, hσ⟩ := hmsosPlanarWindowsRealizable_glue φ ω.2
    (hwindow n Θ₁ Θ₂ θ₁ θ₂ hθ₁ hθ₂ hw observe ho ω φ hφ hp ha)
  exact ⟨φ, σ, hφ, hσ⟩

end
end TiltedIsing.Impl.Transfer
end

/-!
# Realization helpers

```lean
def HmsosJointWindowRealization : Prop :=
  ∀ (n Θ₁ Θ₂ : ℕ → ℕ+) (θ₁ θ₂ : ℝ), 0 < θ₁ → 0 < θ₂ →
    HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
    ∀ observe, HmsosCommonObservationSystemFaithful observe →
    ∀ (ω : HmsosCommonDiagonalData) (φ : PlanarFootprintReference),
      ω.1 = (fun e => decide ((hmsosUnsortHex e.1, hmsosUnsortHex e.2) ∈ φ.tiling)) →
      (∀ A, ∃ L, ω.2 A = .inl L) →
      HmsosCylinderApproximable n Θ₁ Θ₂ observe ω →
      HmsosPlanarWindowsRealizable φ ω.2
```

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. A proper lift, a planar branch at each window and arbitrarily-large-volume cylinder agreement are the inputs. The conclusion requires simultaneous realizability of the finitely many full marks, with the same reference. This is a deterministic proof obligation of the assembly.

```lean
theorem hmsosPlanarWindowsRealizable_glue
    (φ : PlanarFootprintReference) (D : HmsosCommonDecoration)
    (h : HmsosPlanarWindowsRealizable φ D) :
    ∃ σ : HmsosPlanarDefectConfiguration φ,
      ∀ A, D A = hmsosCommonPlanarObservation φ σ A
```

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Every finite set of windows admits a simultaneous realization over the specified lift. The conclusion gives one admissible separated family for all windows. Quotient rigidity identifies exact anchored representatives on nested windows.

```lean
theorem hmsosProperReference_realizable_ae
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData),
      ∃ φ : PlanarFootprintReference, ω.1 = (fun e => decide
        ((hmsosUnsortHex e.1, hmsosUnsortHex e.2) ∈ φ.tiling))
```

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]; Lemma 6.5 [`lem:positive-density-proper-lift`]. The identified lozenge marginal supplies the proper reference and its matching edge indicators. The reference type records every fibre end.

```lean
theorem hmsosValidPlanarDiagonalData_ae_of_window_realization
    (hwindow : HmsosJointWindowRealization) (β θ₁ θ₂ : ℝ)
    (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (n Θ₁ Θ₂ : ℕ → ℕ+) (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (observe : ∀ n Θ₁ Θ₂ : ℕ+,
      PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (ho : HmsosCommonObservationSystemFaithful observe)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hQ : HmsosStationaryMixingDiagonalLaw Q)
    (hconv : HmsosCommonDiagonalConverges β θ₁ θ₂ observe Q)
    (M₀ : PlaneHoneycombMatching) (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω
```

The finite-volume sequence, faithful window maps and convergent stationary mixing law supply the cylinder support statement. The positive-density proper-lift theorem gives the reference. The explicit deterministic window-realization helper premise supplies the local families, which glue.

-/
