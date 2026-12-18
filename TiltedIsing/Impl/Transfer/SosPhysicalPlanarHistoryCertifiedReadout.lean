-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryCertifiedCube

/-! # Measurable physical marks of the complete SOS Palm history -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The chart and reference witnesses are evidence for a finite code.
Only the countable codes are enumerated. -/
abbrev SosPalmCertifiedCube (c : Cube) := {p : SosPalmCubeCode // Nonempty (SosPalmCubeCertificate c p)}

local instance (c : Cube) : Encodable (SosPalmCertifiedCube c) := Encodable.ofCountable _

/-- Enumerate the finite, successful SOS cube certificates. -/
def sosPalmCubeInput (c : Cube) (j : ℕ) : Option (SosPalmCertifiedCube c) := Encodable.decode j

/-- The raw clopen cylinder of the selected certificate. -/
def sosPalmCubeInputCylinder (c : Cube) (j : ℕ) : Set SosHistoryJointRecord :=
  match sosPalmCubeInput c j with
  | some p => sosPalmCubeCylinder p.val
  | none => ∅

/-- The native physical mark determined by a certificate. -/
def sosPalmCubeInputValue (c : Cube) (j : ℕ) : ℤ × (Bool × Bool) :=
  match sosPalmCubeInput c j with
  | some p =>
    let C := Classical.choice p.property
    sosPalmCubeValue (sosPalmPlanarReference C.matching C.ends) c p.val.2.2
  | none => (0,false,false)

theorem sosPalmCubeInputCylinder_isClopen (c : Cube) (j : ℕ) :
    IsClopen (sosPalmCubeInputCylinder c j) := by
  unfold sosPalmCubeInputCylinder
  split
  · exact sosPalmCubeCylinder_isClopen _
  · exact isClopen_empty

/-- Earlier certificates take priority. The cells still cover exactly
the union of all successful certified cylinders. -/
def sosPalmCubeCell (c : Cube) (j : ℕ) : Set SosHistoryJointRecord :=
  disjointed (sosPalmCubeInputCylinder c) j

theorem sosPalmCubeCell_isClopen (c : Cube) (j : ℕ) : IsClopen (sosPalmCubeCell c j) :=
  disjointedRec (fun _ i h => h.diff (sosPalmCubeInputCylinder_isClopen c i))
    (sosPalmCubeInputCylinder_isClopen c j)

/-- The disjoint clopen cells admit a common measurable decoder. -/
theorem sosPalmCubeDecode_exists (c : Cube) :
    ∃ f : SosHistoryJointRecord → ℤ × (Bool × Bool), Measurable f ∧
      ∀ j x, x ∈ sosPalmCubeCell c j → f x = sosPalmCubeInputValue c j := by
  apply exists_measurable_piecewise (sosPalmCubeCell c)
    (fun j => (sosPalmCubeCell_isClopen c j).2.measurableSet)
    (fun j _ => sosPalmCubeInputValue c j) (fun _ => measurable_const)
  intro i j hij x hx
  exact (Set.disjoint_left.mp (disjoint_disjointed (sosPalmCubeInputCylinder c) hij)
    hx.1 hx.2).elim

/-- The measurable physical mark at one cube of the diagonal record. -/
def sosPalmCubeDecode (c : Cube) : SosHistoryJointRecord → ℤ × (Bool × Bool) :=
  (sosPalmCubeDecode_exists c).choose

theorem sosPalmCubeDecode_measurable (c : Cube) : Measurable (sosPalmCubeDecode c) :=
  (sosPalmCubeDecode_exists c).choose_spec.1

theorem sosPalmCubeDecode_on_cell (c : Cube) (j : ℕ) {x : SosHistoryJointRecord}
    (hx : x ∈ sosPalmCubeCell c j) :
    sosPalmCubeDecode c x = sosPalmCubeInputValue c j :=
  (sosPalmCubeDecode_exists c).choose_spec.2 j x hx

theorem sosPalmCubeCell_cover_of_certificate (c : Cube) {x : SosHistoryJointRecord}
    (h : ∃ p : SosPalmCubeCode, Nonempty (SosPalmCubeCertificate c p) ∧ x ∈ sosPalmCubeCylinder p) :
    ∃ j, x ∈ sosPalmCubeCell c j := by
  obtain ⟨p,hp,hx⟩ := h
  apply Set.mem_iUnion.mp
  change x ∈ ⋃ j, disjointed (sosPalmCubeInputCylinder c) j
  rw [iUnion_disjointed]
  let a : SosPalmCertifiedCube c := ⟨p,hp⟩
  refine Set.mem_iUnion.mpr ⟨Encodable.encode a,?_⟩
  simpa only [sosPalmCubeInputCylinder, sosPalmCubeInput, Encodable.encodek] using hx

/-- The native Palm lift of the complete record supplies the marked
reference and both flags at every cube by one measurable projection. -/
def sosHistoryPalmMarkedProject (x : SosHistoryJointRecord) : SosMarkedColumnData :=
  (fun e => x (Sum.inl e),
    (fun z => (sosPalmCubeDecode (z.1,z.2,0) x).1,
      fun c => (sosPalmCubeDecode c x).2))

theorem sosHistoryPalmMarkedProject_measurable : Measurable sosHistoryPalmMarkedProject := by
  have href : Measurable (fun x : SosHistoryJointRecord => fun e : HexVertex × HexVertex =>
      x (Sum.inl e)) :=
    Measurable.of_eval fun e => measurable_pi_apply (Sum.inl e)
  have hheight : Measurable (fun x : SosHistoryJointRecord => fun z : Square =>
      (sosPalmCubeDecode (z.1,z.2,0) x).1) :=
    Measurable.of_eval fun z => measurable_fst.comp (sosPalmCubeDecode_measurable (z.1,z.2,0))
  have hflag : Measurable (fun x : SosHistoryJointRecord => fun c : Cube =>
      (sosPalmCubeDecode c x).2) :=
    Measurable.of_eval fun c => measurable_snd.comp (sosPalmCubeDecode_measurable c)
  exact href.prodMk (hheight.prodMk hflag)

/-- Every prioritized certificate on the proper reference gives the
same physical value as direct decoding of its actual query. -/
theorem sosPalmCubeDecode_native
    (x : SosHistoryJointRecord) (M : PlaneHoneycombMatching)
    (hM : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (hx : hmsosRawMatchingObservation M = fun e => x (Sum.inl e))
    (c : Cube) (j : ℕ) (hj : x ∈ sosPalmCubeCell c j)
    (F : Finset SosPlanarHistoryCode)
    (hF : x (Sum.inr (sosCommonLiftColumnWindow (sosPalmPlanarReference M hM) (squareOfCube c))) =
      SosPlanarHistoryObservation.ofCodes F) :
    sosPalmCubeDecode c x = sosPalmCubeValue (sosPalmPlanarReference M hM) c F := by
  rw [sosPalmCubeDecode_on_cell c j hj]
  have h := disjointed_subset (sosPalmCubeInputCylinder c) j hj
  cases hinput : sosPalmCubeInput c j with
  | none => simp [sosPalmCubeInputCylinder,hinput] at h
  | some p =>
    let C := Classical.choice p.property
    have hu : x ∈ sosPalmCubeCylinder p.val := by simpa only [sosPalmCubeInputCylinder,hinput] using h
    have hPatch := hu.1
    change (fun e => x (Sum.inl e)) ∈ hmsosRawReferencePatchCylinder p.val.1 at hPatch
    rw [← hx, hmsosRawReferencePatchCylinder_matching] at hPatch
    have hc := C.columnHeight_eq M hPatch hM
    have hq : p.val.2.1 = sosCommonLiftColumnWindow (sosPalmPlanarReference M hM) (squareOfCube c) := by
      rw [C.query]
      unfold sosCommonLiftColumnWindow columnReferenceFace
      rw [hc]
    have hF' := hu.2
    change x (Sum.inr p.val.2.1) = SosPlanarHistoryObservation.ofCodes p.val.2.2 at hF'
    rw [hq,hF] at hF'
    have hh : F = p.val.2.2 := Option.some.inj hF'
    rw [sosPalmCubeInputValue,hinput,hh]
    exact C.value_eq M hPatch hM

/-- All complete lists and their projected physical marks are shared
on one almost-sure event of the actual conditioned history law. -/
theorem sosHistoryPalmMarkedProject_completeLists_ae
    {β θ₁ θ₂ : ℝ} {hβ : 0 < β} (hR : 2 ≤ historyRadius β)
    {L : StationaryErgodicLozengeLaw} (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    {o : DiagonalPoint} {Q : ProbabilityMeasure SosHistoryJointRecord}
    (hQ : SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q)
    (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂) :
    ∀ᵐ x ∂(conditionProbabilityMeasure Q sosHistoryRecordPalmEvent : Measure SosHistoryJointRecord),
      ∃ (M : PlaneHoneycombMatching) (hM : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)),
        hmsosRawMatchingObservation M = (fun e => x (Sum.inl e)) ∧
        let φ := sosPalmPlanarReference M hM
        ∃ lists : Square → Finset (SosCommonLiftComponent φ β),
          (sosHistoryPalmMarkedProject x).2 = sosMarkedReadoutOfCompleteLists φ lists ∧
          (∀ z w, ∀ d ∈ lists z, ∀ e ∈ lists w, d ≠ e → Disjoint d.1 e.1) ∧
          (∀ z w, ∀ d ∈ lists z,
            SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin w) ∈ d.1 → d ∈ lists w) ∧
          ∀ c : Cube, ∃ j, x ∈ sosPalmCubeCell c j := by
  filter_upwards [sosHistoryJointPalmLimit_nativeReference_of_source hR hL hQ n a b hw]
    with x ⟨hcoh, hcompat, M, hM, hRaw, _, hreal⟩
  let φ := sosPalmPlanarReference M hM
  obtain ⟨lists, hlists, hdis, hcov⟩ := sosHistoryJointRecord_completeColumnLists x hcoh φ hreal
  have hcell (c : Cube) : ∃ j, x ∈ sosPalmCubeCell c j :=
    sosPalmCubeCell_cover_of_certificate c (sosHistoryJointRecord_cubeCertificate x M hM hRaw hcoh hcompat c)
  have hdecode (c : Cube) : sosPalmCubeDecode c x =
      sosPalmCubeValue φ c ((lists (squareOfCube c)).image sosCommonLiftComponentCode) := by
    obtain ⟨j,hj⟩ := hcell c
    exact sosPalmCubeDecode_native x M hM hRaw c j hj _ (hlists _)
  refine ⟨M,hM,hRaw,lists,Prod.ext ?_ ?_,hdis,hcov,hcell⟩
  · exact funext fun z => congrArg Prod.fst (hdecode (z.1,z.2,0))
  · funext c
    have h := congrArg Prod.snd (hdecode c)
    exact h.trans (sosNormalizedHistoryColumnFlags_eq_completeLists φ lists c (hdis _ _))

end
end TiltedIsing.Impl.Transfer
end
