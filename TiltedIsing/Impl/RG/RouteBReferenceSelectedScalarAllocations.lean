-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarFourier
public import TiltedIsing.Impl.RG.RouteBVacuumAllocationSum
public import TiltedIsing.Impl.RG.RouteBReferenceAllocationReadout
import all TiltedIsing.Impl.RG.RouteBReferencePlaneExit
import all TiltedIsing.Impl.RG.RouteBReferenceSignedFibreComparison
import TiltedIsing.Impl.RG.RouteBReferenceMatchedChildCoordinates
import TiltedIsing.Impl.RG.RouteBReferenceRootedVacuumMatching
import TiltedIsing.Impl.RG.RouteBReferenceRelativeMatchingMass
import TiltedIsing.Impl.RG.RouteBReferenceVacuumCutTestedMatching
import all TiltedIsing.Impl.RG.RouteBReferenceVacuumRoutingPhase
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PinnedAllocation

/-! # Fixed allocations of the selected scalar Fourier series -/

public section

open MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- Group the signed Item 5 row at unit multiplier by connected order, colour datum
and ordered source allocation, retaining the actual prepared expansion throughout. -/
theorem routeB_item5Plane_hasSum_allocations_of_summable
    {K : KernelChart} (Q : Item5PrescribedExpansion K) (j : ℕ) (i t : Fin 3) (k : ℝ × ℝ) :
    let e (z : Pt) : SourceWord := [(0,i),(-z,t)]
    let row (x : Pt × BulkVacuumRowIndex 2) :=
      bulkVacuumBBFRow (Q.toPrimitive.paired j) (Q.toPrimitive.sourcePrepared j) (e x.1) x.2
    Summable (fun x => ‖row x‖) →
    HasSum (fun a : Σ r : ℕ, SourceRGVacuumColorDatum (r+1) × (Fin 2 → Fin (r+1)) =>
      ∑' z : Pt, heightTestPhase (packet8ReflInv k) (-z) * 2 *
        ((((a.1+1).factorial : ℂ)⁻¹ * ((e z).length.factorial : ℂ)⁻¹ *
          ∏ l, (((subword (e z) a.2.2 l).length.factorial : ℕ) : ℂ)) *
          sourceRGVacuumContraction (Q.toPrimitive.paired j) (a.1+1) a.2.1
            (fun l => Q.toPrimitive.sourcePrepared j (subword (e z) a.2.2 l))))
      (p180Item5Plane 1 Q j i t k) := by
  classical
  intro e row hMass
  let A := Σ r : ℕ, SourceRGVacuumColorDatum (r+1) × (Fin 2 → Fin (r+1))
  let H (a : A) := BulkVacuumOccurrences a.2.1 ×
    JetKernelOneStepWickHistories a.2.1.family.blackVertex a.2.1.family.whiteVertex
  let E : (Σ a : A, Pt × H a) ≃ Pt × BulkVacuumRowIndex 2 :=
    { toFun := fun ⟨a,z,u,h⟩ => (z,⟨a.1,a.2.1,a.2.2,u,h⟩)
      invFun := fun ⟨z,r,d,o,u,h⟩ => ⟨⟨r,d,o⟩,z,u,h⟩
      left_inv := by rintro ⟨⟨r,d,o⟩,z,u,h⟩; rfl
      right_inv := by rintro ⟨z,r,d,o,u,h⟩; rfl }
  let test (x : Pt × BulkVacuumRowIndex 2) :=
    heightTestPhase (packet8ReflInv k) (-x.1) * (2 * row x)
  have hAll : HasSum test (p180Item5Plane 1 Q j i t k) :=
    routeB_item5Plane_hasSum_BBFRows_of_summable Q j i t k hMass
  let F (a : A) (z : Pt) :=
    heightTestPhase (packet8ReflInv k) (-z) * 2 *
      ((((a.1+1).factorial : ℂ)⁻¹ * ((e z).length.factorial : ℂ)⁻¹ *
        ∏ l, (((subword (e z) a.2.2 l).length.factorial : ℕ) : ℂ)) *
        sourceRGVacuumContraction (Q.toPrimitive.paired j) (a.1+1) a.2.1
          (fun l => Q.toPrimitive.sourcePrepared j (subword (e z) a.2.2 l)))
  have hFibre (a : A) :
      HasSum (fun x : Pt × H a => test (E ⟨a,x⟩)) (∑' z, F a z) := by
    have hInjective : Function.Injective (fun x : Pt × H a => E ⟨a,x⟩) :=
      fun x y h => by cases E.injective h; rfl
    have hAbs : Summable (fun x : Pt × H a => ‖row (E ⟨a,x⟩)‖) :=
      hMass.comp_injective hInjective
    have hTest : Summable (fun x : Pt × H a => ‖test (E ⟨a,x⟩)‖) := by
      simpa only [test, norm_mul, norm_heightTestPhase, one_mul] using
        hAbs.mul_left ‖(2 : ℂ)‖
    have hPoint (z : Pt) : HasSum (fun x : H a => test (E ⟨a,(z,x)⟩)) (F a z) := by
      have h := bulkVacuumBBFRow_hasSum_fixedAllocation_of_summable
        (Q.toPrimitive.paired j) (Q.toPrimitive.sourcePrepared j) (e z)
        a.1 a.2.1 a.2.2 (hAbs.prod_factor z)
      dsimp only [F]
      rw [mul_assoc]
      refine ((h.mul_left 2).mul_left (heightTestPhase (packet8ReflInv k) (-z))).congr_fun ?_
      rintro ⟨u,h⟩
      rfl
    exact hTest.of_norm.hasSum_iff.mpr (hTest.of_norm.hasSum.prod_fiberwise hPoint).tsum_eq.symm
  exact (E.hasSum_iff.mpr hAll).sigma hFibre

/-- Signed equality at each ordered vacuum allocation closes the scalar occurrence
comparison on the same receiver and the prescribed Item 5 expansion. -/
theorem routeB_selectedScalarOccurrenceFourier_of_allocationSums
    (D : AdaptedInfraredCutoffData) (g κ r : ℝ) (c : Fin 3 → Bool → ℂ) (U : State)
    {K : KernelChart} (Q : Item5PrescribedExpansion K) (hκ : 0 ≤ κ) :
    let R j := receiverWords D g c j (U j)
    let row j col o := selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o
    let A := Σ n : ℕ, SourceRGVacuumColorDatum (n+1) × (Fin 2 → Fin (n+1))
    let key (o : SelectedP180ShapeHistory) : A :=
      ⟨o.1.r, packet9RouteBVacuumDatum o.1, fun l => (o.1.sourceSlots l).1⟩
    absoluteRowsTaylorLocalized D g κ R →
    (∀ j col E, MeasurableSet E → HasSum (fun o => row j col o E) (U j 0 2 Fin.elim0 col E)) →
    (∀ j (i t : Fin 3), Summable (fun y : Pt × BulkVacuumRowIndex 2 =>
      ‖bulkVacuumBBFRow (Q.toPrimitive.paired j) (Q.toPrimitive.sourcePrepared j)
        [(0,i),(-y.1,t)] y.2‖)) →
    (∀ j i t (p : ReferenceSamplingPlane), p ∈ Metric.ball 0 r →
      let k := packet8Refl p
      let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
      let e (z : Pt) : SourceWord := [(0,i),(-z,t)]
      ∀ a : A,
        (∑' o : {o // key o = a}, ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
          ∫ᵛ x, packet8ForwardPhase q (displacement D x)
            ∂[ContinuousLinearMap.mul ℝ ℂ; row j ![i,t] o.val]) =
        ∑' z, heightTestPhase (packet8ReflInv k) (-z) * 2 *
          ((((a.1+1).factorial : ℂ)⁻¹ * ((e z).length.factorial : ℂ)⁻¹ *
            ∏ l, (((subword (e z) a.2.2 l).length.factorial : ℕ) : ℂ)) *
            sourceRGVacuumContraction (Q.toPrimitive.paired j) (a.1+1) a.2.1
              (fun l => Q.toPrimitive.sourcePrepared j (subword (e z) a.2.2 l)))) →
    RouteBSelectedScalarOccurrenceFourier D g r c U Q := by
  classical
  intro R row A key hRows hScalar hMass hAllocation j i t p hp
  let k := packet8Refl p
  let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
  let F (x : Pos 0 2) := packet8ForwardPhase q (displacement D x)
  let C := ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2
  let : Countable SelectedP180ShapeHistory := selectedP180ShapeHistory_countable
  have hF : Measurable F :=
    (continuous_forwardPhase q).measurable.comp (measurable_displacement D)
  have hBound (x : Pos 0 2) : ‖F x‖ ≤ 1 := (norm_forwardPhase q (displacement D x)).le
  have hPlane := (routeB_hasSum_integral_of_setwise (row j ![i,t])
    (U j 0 2 Fin.elim0 ![i,t])
    (routeB_localizedScalarVariation_of_absoluteRows D g κ R hκ hRows j ![i,t])
    (hScalar j ![i,t]) F hF hBound).mul_left C
  have hLattice := routeB_item5Plane_hasSum_allocations_of_summable Q j i t k (hMass j i t)
  have hEq := ((hPlane.tsum_fiberwise key).congr_fun
    (fun a => (hAllocation j i t p hp a).symm)).unique hLattice
  change HasSum (fun o => C * ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; row j ![i,t] o])
    (p180Item5Plane 1 Q j i t k)
  exact hEq ▸ hPlane

/-- The incoming readout supplies the absolute child series at the first
field pivot of each vertex in a two-source vacuum cut. -/
theorem routeB_pairCutChildMass_of_preparedIncomingOnBand
    (D : AdaptedInfraredCutoffData) (j : ℕ) {band : ℝ} (hb : 0 ≤ band)
    (d : SelectedP180ScalarShape) (b w : Equiv.Perm (Fin d.q))
    (U : SourceWord → Raw) (B : SelectedPlaneWords)
    (hNeutral : ∀ e f (α : Fin f → JetLeg) x,
      (∑ l, referenceFlavorCharge (α l).1) ≠ 0 → U e f α x = 0)
    (hIncoming : Packet9RouteBPreparedIncomingOnBand D j band 2 U B) :
    let A := relabelledFamily (selectedPlaneOccurrenceFamily d) b w (Equiv.refl (Fin 0))
    let owner (l : Fin 2) := (d.sourceSlots l).1
    ∀ (pivot : ∀ v, Fin (A.words v).length), (∀ v, (pivot v).val = 0) →
      ∀ v, Summable (fun y : Item5ChildAllocation (L := JetLeg) A pivot owner v =>
        ‖U ((item5AllocationSlots owner v).map y.2) (A.words v).length
          (fun l => (y.1.val l).1) (fun l => (y.1.val l).2)‖) := by
  intro A owner pivot hPivot v
  obtain ⟨hDegree, _⟩ := vacuumMatchedChildFieldCoordinates D d b w (Equiv.refl _)
    (fun _ => 0) (fun _ => JetMultiIndex.zero) (fun _ => 0) (fun _ => 0) v
  have hField : 2 ≤ (A.words v).length := by
    rw [← hDegree]
    have hPos := d.fields_positive v
    obtain ⟨n, hn⟩ := d.fields_even v
    omega
  have hEven : Even (A.words v).length := hDegree ▸ d.fields_even v
  have hOrder : (item5AllocationSlots owner v).length ≤ 2 := by
    let E := item5AllocationSlotsEquiv owner v
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (Subtype.val ∘ E) (Subtype.val_injective.comp E.injective)
  exact childMass_of_preparedIncomingOnBand D j band 2 hb A owner pivot v
    hField (Fin.ext (hPivot v)) hEven hOrder U B hNeutral hIncoming

/-- The two rooted lattice characters reproduce the height test on the
ordered source displacement, with the same sign as the plane test. -/
theorem routeB_heightPairPhase_eq_cutSourceCharacters
    (p : ReferenceSamplingPlane) (e : Fin 2 → CoefficientRgEdge) :
    let k := packet8Refl p
    let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
    let u : ReferenceSamplingPlane := (2 * Real.pi)⁻¹ • q
    heightTestPhase (packet8ReflInv k) ((e 1).1 - (e 0).1) =
      ∏ l : Fin 2, Complex.exp (referenceLatticeFourierPairing (![u,-u] l)
        ((finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord (e l).1))) := by
  intro k q u
  rw [routeB_heightPairPhase_eq_nativeAnchors, packet8Refl_packet8ReflInv,
    samplingPhase_eq_routed, routeB_scalarSourceMomenta k, Fin.prod_univ_two]
  have hNeg : referenceWickCenterMomentum k = -referenceWickCenterMomentum (-k) := by
    have h := congrFun (routeB_scalarSourceMomenta k) (0 : Fin 2)
    have h' := congrFun (routeB_scalarSourceMomenta k) (1 : Fin 2)
    simpa using h'.symm.trans (congrArg Neg.neg h)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hNeg]
  have hAnchor (a : CoefficientRgEdge) : anchor a = selectedPatchFourierCoord a.1 := by
    rw [item5_anchor_eq]
    rfl
  rw [hAnchor (e 0), hAnchor (e 1)]
  let x := selectedPatchFourierCoord (e 0).1
  let y := selectedPatchFourierCoord (e 1).1
  have hVec : (![(x-y).1,(x-y).2] : Fin 2 → ℤ) = ![x.1,x.2] - ![y.1,y.2] := by
    funext l
    fin_cases l <;> rfl
  change Complex.exp (referenceLatticeFourierPairing (referenceWickCenterMomentum (-k))
    ![(x-y).1,(x-y).2]) = _
  rw [hVec, map_sub, sub_eq_add_neg, Complex.exp_add, map_neg, AddMonoidHom.neg_apply]
  rfl

/-- At the two-source height momentum, the named incoming readout gives the
signed fixed-matching Fourier identity on the incoming plane words. -/
theorem routeB_pairRootedMatching_fourier_eq_plane_of_incoming
    (D₀ : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (p : ReferenceSamplingPlane)
    {r band : ℝ} (hp : p ∈ Metric.ball 0 r) (hr : r ≤ band)
    (d : SelectedP180ScalarShape) (b w σ : Equiv.Perm (Fin d.q)) (col : Colour)
    (U : SourceWord → Raw) (B : SelectedPlaneWords) :
    let D := physicalNativeShellChart D₀
    let G := sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j)
    let A := relabelledFamily (selectedPlaneOccurrenceFamily d) b w (Equiv.refl (Fin 0))
    let pick := relabelPick d.pick b w (Equiv.refl (Fin 0))
    let owner (l : Fin 2) := (d.sourceSlots l).1
    let k := packet8Refl p
    let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
    let u : ReferenceSamplingPlane := (2 * Real.pi)⁻¹ • q
    let η : Fin 2 → ReferenceSamplingPlane := ![u,-u]
    ‖nativeStepRatio D g j‖ ≤ 1/2 →
    (∀ x y : JetLeg, Summable (fun z : Pt => ‖G.value (x,z) (y,0)‖)) →
    (∀ e f (α : Fin f → JetLeg) x,
      (∑ l, referenceFlavorCharge (α l).1) ≠ 0 → U e f α x = 0) →
    (∀ v (β : ReceiverLegs (d.fields v)) c,
      ¬ PlaneFlavourNeutral D (Prod.fst ∘ β) → B (d.fields v) (d.sources v) β c = 0) →
    (∀ v (β : ReceiverLegs (d.fields v)) c, IsFiniteMeasure (B (d.fields v) (d.sources v) β c).variation) →
    (hIncoming : Packet9RouteBPreparedIncomingOnBand D j band 2 U B) →
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤) →
    let pivot (v : Fin (d.r+1)) : Fin (A.words v).length :=
      ⟨0, (vacuumMatchedChildFieldCoordinates D d b w σ (fun _ => 0)
        (fun _ => JetMultiIndex.zero) (fun _ => 0) η v).1 ▸ d.fields_positive v⟩
    let Child v := Item5ChildAllocation (L := JetLeg) A pivot owner v
    let I := ((v : Fin (d.r+1)) → Child v) × {x : Fin (d.r+1) → Pt // x (owner 0) = 0}
    let z (y : I) l :=
      let a := (y.1 (A.owner l)).1.val (A.wordSlot l)
      (a.1,a.2 + y.2.val (A.owner l))
    let e (y : I) := ((item5PinnedBranchEquiv A pivot owner 0).symm y).2.val
    let N := (((d.r+1).factorial : ℂ)⁻¹ * ∏ v, ((d.sources v).factorial : ℂ)) *
      jetKernelOneStepDatumNormalization (packet9RouteBVacuumDatum d).family
    N * (∑' y : {y : I // (fun l => (item5BranchSourceOffsets y.1 l).2) = col},
      ((∏ v, U ((item5AllocationSlots owner v).map (y.val.1 v).2) (A.words v).length
        (fun l => ((y.val.1 v).1.val l).1) (fun l => ((y.val.1 v).1.val l).2)) *
          gaussianMomentCoefficient (jetKernelOneStepCovariance G.value (z y.val)) σ) *
        heightTestPhase (packet8ReflInv k) (((e y.val) 1).1 - ((e y.val) 0).1)) =
      ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 * selectedPlaneOccurrenceFactor d *
        ∑ ω : Fin d.q → Fin 2, ∑ δ : (v : Fin (d.r+1)) → Fin (d.fields v) → JetMultiIndex,
          let leg (v : Fin (d.r+1)) (l : Fin (d.fields v)) :=
            ((vacuumMatchingLegs D σ ω (fun _ => JetMultiIndex.zero) (pick.symm ⟨v,l⟩)).1, δ v l)
          let χ i := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω (σ.symm i))) = 1)
          let ψ i := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω i)) = 1)
          planeRoutedReadoutTerm D g j A pick (owner 0) χ ψ
            (fun v l => selectedPlaneDirections (leg v l)) d.sourceSlots
            (fun v => B (d.fields v) (d.sources v) (leg v) (fun l => col (d.sourceSlots.symm ⟨v,l⟩)))
            (Sum.elim Fin.elim0 η) σ := by
  intro D G A pick owner k q u η hz hLine hNeutral hPlane hFin hIncoming hc
  have hBand : ∀ l, ‖referenceWickAngularMomentum (η l)‖ ≤ band :=
    routeB_scalarSourceMomenta_mem_band hp hr
  have hη : ∑ l, η l = 0 := by simp [η, Fin.sum_univ_two]
  have hFields (v : Fin (d.r+1)) : 2 ≤ (A.words v).length := by
    obtain ⟨h, _⟩ := vacuumMatchedChildFieldCoordinates D d b w σ (fun _ => 0)
      (fun _ => JetMultiIndex.zero) (fun _ => 0) η v
    rw [← h]
    have hPos := d.fields_positive v
    obtain ⟨n, hn⟩ := d.fields_even v
    omega
  have hBandNonneg := (norm_nonneg _).trans (hBand 0)
  intro pivot Child I z e N
  simp_rw [show ∀ y : I, heightTestPhase (packet8ReflInv k) (((e y) 1).1 - ((e y) 0).1) =
    ∏ l : Fin 2, Complex.exp (referenceLatticeFourierPairing (η l)
      ((finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord (e y l).1))) from
    fun y => routeB_heightPairPhase_eq_cutSourceCharacters p (e y)]
  exact vacuumRootedMatching_fourier_eq_plane_of_incoming
    (D₀ := D₀) (g := g) (j := j) (hz := hz) (s := d) (b := b) (w := w) (σ := σ)
    (col := col) (U := U) (B := B) (η := η) (hη := hη)
    band hBand hFields hLine hNeutral hPlane hFin hIncoming hc
    (routeB_pairCutChildMass_of_preparedIncomingOnBand D j hBandNonneg d b w U B
      hNeutral hIncoming _ (fun _ => rfl))

/-- Summing over the common source pin leaves the height phase at pin zero
when the allocated source colours are the two prescribed colours. -/
theorem routeB_pairHeightTest_sum_pins
    {r N : ℕ} (A : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (v : Fin r) → Fin (A.words v).length) (owner : Fin 2 → Fin r)
    (z : (v : Fin r) → Item5ChildAllocation (L := JetLeg) A pivot owner v)
    (x : {x : Fin r → Pt // x (owner 0) = 0})
    (p : HeightTestPlane) (col : Colour) :
    let e (u : Pt) := ((item5PinnedBranchEquiv A pivot owner u).symm (z,x)).2.val
    let test (w : Fin 2 → CoefficientRgEdge) :=
      if w 0 = (0,col 0) ∧ (w 1).2 = col 1
      then heightTestPhase p ((w 1).1 - (w 0).1) else 0
    (∑' u, test (e u)) =
      if (fun l => (item5BranchSourceOffsets z l).2) = col
      then heightTestPhase p (((e 0) 1).1 - ((e 0) 0).1) else 0 := by
  classical
  intro e test
  have hPin (u : Pt) : anchor (e u 0) = u :=
    ((item5PinnedBranchEquiv A pivot owner u).symm (z,x)).2.property
  have hColour (u : Pt) (l : Fin 2) :
      (e u l).2 = (item5BranchSourceOffsets z l).2 := by
    rw [show e u l = _ from item5PinnedBranchEquiv_symm_source A pivot owner u z x l]
    rfl
  have hZero : anchor ((0,col 0) : CoefficientRgEdge) = 0 :=
    item5SourceAt_anchor 0 (col 0)
  rw [tsum_eq_single (0 : Pt) (fun u hu => by
    have hne : ¬ (e u 0 = (0,col 0) ∧ (e u 1).2 = col 1) := fun h =>
      hu ((hPin u).symm.trans ((congrArg Packet3.anchor h.1).trans hZero))
    exact ite_eq_right hne)]
  have hTest : (e 0 0 = (0,col 0) ∧ (e 0 1).2 = col 1) ↔
      (fun l => (item5BranchSourceOffsets z l).2) = col := by
    constructor
    · intro h
      funext l
      fin_cases l
      · exact (hColour 0 0).symm.trans (congrArg Prod.snd h.1)
      · exact (hColour 0 1).symm.trans h.2
    · intro h
      refine ⟨?_, (hColour 0 1).trans (congrFun h 1)⟩
      calc
        e 0 0 = item5SourceAt (anchor (e 0 0)) (e 0 0).2 :=
          (item5SourceAt_reconstruct _).symm
        _ = (0,col 0) := by rw [hPin, hColour, congrFun h 0]; rfl
  change (if e 0 0 = (0,col 0) ∧ (e 0 1).2 = col 1
      then heightTestPhase p (((e 0) 1).1 - ((e 0) 0).1) else 0) = _
  by_cases h : (fun l => (item5BranchSourceOffsets z l).2) = col
  · exact (ite_eq_left (hTest.mpr h)).trans (ite_eq_left h).symm
  · exact (ite_eq_right (hTest.not.mpr h)).trans (ite_eq_right h).symm

/-- Pinning the first source and fixing both colours leaves one free
displacement on the original ordered source list. -/
theorem routeB_pairHeightTest_tsum_eq_displacements
    (p : HeightTestPlane) (col : Colour) (F : (Fin 2 → CoefficientRgEdge) → ℂ) :
    (∑' e : Fin 2 → CoefficientRgEdge,
      (if e 0 = (0,col 0) ∧ (e 1).2 = col 1
        then heightTestPhase p ((e 1).1 - (e 0).1) else 0) * F e) =
      ∑' z : Pt, heightTestPhase p (-z) * F ![(0,col 0),(-z,col 1)] := by
  classical
  let e (z : Pt) : Fin 2 → CoefficientRgEdge := ![(0,col 0),(-z,col 1)]
  let test (w : Fin 2 → CoefficientRgEdge) :=
    if w 0 = (0,col 0) ∧ (w 1).2 = col 1
    then heightTestPhase p ((w 1).1 - (w 0).1) else 0
  have hInj : Function.Injective e := fun z y h => by
    have hz : -z = -y := congrArg (fun w : Fin 2 → CoefficientRgEdge => (w 1).1) h
    exact neg_injective hz
  have hSupport : (Function.support fun w => test w * F w) ⊆ Set.range e := by
    intro w hw
    have h : w 0 = (0,col 0) ∧ (w 1).2 = col 1 := by
      by_contra hn
      exact hw (show test w * F w = 0 by simp [test, hn])
    refine ⟨-(w 1).1, ?_⟩
    funext l
    fin_cases l
    · exact h.1.symm
    · simp only [e, neg_neg]
      exact Prod.ext rfl h.2.symm
  change (∑' w, test w * F w) = _
  rw [← hInj.tsum_eq hSupport]
  exact tsum_congr (fun z => by simp [test, e])

/-- The colour-restricted height series inherits the absolute relative-placement
mass. Summing the tested rows over the common pin keeps only the original
ordered height read on the prescribed colour fibre. -/
theorem routeB_pairHeightTest_relative_sum_of_mass
    {r N : ℕ} (A : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (v : Fin r) → Fin (A.words v).length) (owner : Fin 2 → Fin r)
    (p : HeightTestPlane) (col : Colour) :
    let I := ((v : Fin r) → Item5ChildAllocation (L := JetLeg) A pivot owner v) ×
      {x : Fin r → Pt // x (owner 0) = 0}
    let e (y : I) (u : Pt) := ((item5PinnedBranchEquiv A pivot owner u).symm y).2.val
    let test (w : Fin 2 → CoefficientRgEdge) :=
      if w 0 = (0,col 0) ∧ (w 1).2 = col 1
      then heightTestPhase p ((w 1).1 - (w 0).1) else 0
    ∀ (rel : I → ℂ), Summable (fun y => ‖rel y‖) →
    Summable (fun y : I × Pt => ‖rel y.1 * test (e y.1 y.2)‖) ∧
      (∑' y : I, rel y * ∑' u : Pt, test (e y u)) =
        ∑' y : {y : I // (fun l => (item5BranchSourceOffsets y.1 l).2) = col},
          rel y.val * heightTestPhase p (((e y.val 0) 1).1 - ((e y.val 0) 0).1) := by
  classical
  intro I e test rel hRel
  have hZero (y : I) (u : Pt) (hu : u ≠ 0) : test (e y u) = 0 := by
    have hp : Packet3.anchor (e y u 0) = u :=
      ((item5PinnedBranchEquiv A pivot owner u).symm y).2.property
    have hz : Packet3.anchor ((0,col 0) : CoefficientRgEdge) = 0 :=
      item5SourceAt_anchor 0 (col 0)
    have hne : ¬ (e y u 0 = (0,col 0) ∧ (e y u 1).2 = col 1) :=
      fun h => hu (hp.symm.trans ((congrArg Packet3.anchor h.1).trans hz))
    exact ite_eq_right hne
  constructor
  · apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
    constructor
    · intro y
      exact (hasSum_single (f := fun u => ‖rel y * test (e y u)‖) 0 (fun u hu => by
        rw [hZero y u hu, mul_zero, norm_zero])).summable
    · refine hRel.of_nonneg_of_le (fun y => tsum_nonneg fun u => norm_nonneg _) ?_
      intro y
      rw [tsum_eq_single (0 : Pt) (fun u hu => by rw [hZero y u hu, mul_zero, norm_zero])]
      dsimp only [test]
      split_ifs
      · rw [norm_mul, norm_heightTestPhase, mul_one]
      · simp
  · let S : Set I := {y | (fun l => (item5BranchSourceOffsets y.1 l).2) = col}
    let F (y : I) := rel y * heightTestPhase p (((e y 0) 1).1 - ((e y 0) 0).1)
    change (∑' y : I, rel y * ∑' u : Pt, test (e y u)) = ∑' y : S, F y
    rw [tsum_subtype]
    apply tsum_congr
    intro y
    rw [routeB_pairHeightTest_sum_pins A pivot owner y.1 y.2 p col]
    by_cases h : (fun l => (item5BranchSourceOffsets y.1 l).2) = col
    · rw [ite_eq_left h]
      exact (Set.indicator_of_mem (show y ∈ S from h) F).symm
    · rw [ite_eq_right h, mul_zero]
      exact (Set.indicator_of_notMem (show y ∉ S from h) F).symm

/-- One connected matching of the restored Item 5 expansion, tested at a
height momentum, has absolute mass and the corresponding pinned colour sum. -/
theorem routeB_pairHeightTest_rootedMatching_of_childMass
    (D₀ : AdaptedInfraredCutoffData) (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ n, V f m hf χ α n = 0)
    (hRatio : ∀ j, 1 + routeBReferenceIncoming (physicalNativeShellChart D₀) g j ≠ 0)
    (j : ℕ) {a : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData a)
    {r q : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+0))
    (pivot : (v : Fin r) → Fin (A.words v).length) (owner : Fin 2 → Fin r)
    (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hLine : ∀ x y : JetLeg, Summable (fun z : Pt => ‖G.value (x,z) (y,0)‖))
    (p : HeightTestPlane) (col : Colour) :
    let Z := packet9RouteBReferenceAllOrderTaylorRun D₀ band g c V hfin
    let U := (routeBRestoreInitialOrdinaryQuartic D₀ g {Z with source := -Z.source}).toPrimitive.sourcePrepared j
    let Child v := Item5ChildAllocation (L := JetLeg) A pivot owner v
    let child (v : Fin r) (y : Child v) :=
      U ((item5AllocationSlots owner v).map y.2) (A.words v).length
        (fun l => (y.1.val l).1) (fun l => (y.1.val l).2)
    (∀ v, Summable (fun y => ‖child v y‖)) →
    let test (e : Fin 2 → CoefficientRgEdge) :=
      if e 0 = (0,col 0) ∧ (e 1).2 = col 1
      then heightTestPhase p ((e 1).1 - (e 0).1) else 0
    let X := (Fin 2 → CoefficientRgEdge) × (Fin (q+q+0) → JetLeg × Pt)
    let row (y : X) :=
      let w := List.ofFn y.1
      test y.1 * (jetKernelOneStepInputProduct A
        (fun v => U (subword w (owner ∘ Fin.cast List.length_ofFn) v) (A.words v).length) y.2 *
        gaussianMomentCoefficient (jetKernelOneStepCovariance G.value (y.2 ∘ Fin.castAdd 0)) σ)
    let I := ((v : Fin r) → Child v) × {x : Fin r → Pt // x (owner 0) = 0}
    let e (y : I) := ((item5PinnedBranchEquiv A pivot owner 0).symm y).2.val
    let place (y : I) (l : Fin (q+q+0)) :=
      let z := (y.1 (A.owner l)).1.val (A.wordSlot l)
      (z.1,z.2 + y.2.val (A.owner l))
    let rel (y : I) := (∏ v, child v (y.1 v)) *
      gaussianMomentCoefficient (jetKernelOneStepCovariance G.value (place y ∘ Fin.castAdd 0)) σ
    Summable (fun y => ‖row y‖) ∧
      (∑' y, row y) = ∑' y : {y : I // (fun l => (item5BranchSourceOffsets y.1 l).2) = col},
        rel y.val * heightTestPhase p (((e y.val) 1).1 - ((e y.val) 0).1) := by
  intro Z U Child child hChild test X row I e place rel
  have hPlace (y : I) : place y ∘ Fin.castAdd 0 = place y := by
    funext l
    exact congrArg (place y) (Fin.ext rfl)
  have hRel : Summable (fun y : I => ‖rel y‖) := by
    simpa only [rel, hPlace] using
      packet9RouteB_relativeMatching_summable_of_childMass G U A pivot owner σ hc hLine hChild
  have hPin := routeB_pairHeightTest_relative_sum_of_mass A pivot owner p col rel hRel
  have hRoot := packet9RouteB_rootedVacuumMatching_of_summable D₀ band g c V hfin hV hRatio
    j G A pivot owner σ test
  have hMass : Summable (fun y : X => ‖row y‖) := hRoot.1.mpr hPin.1
  exact ⟨hMass, (hRoot.2 hMass).trans hPin.2⟩

open Classical in
/-- The lattice height test of a single vacuum allocation is the finite signed
sum over its connected matchings, each on the prescribed pinned colour fibre. -/
theorem routeB_pairHeightTest_vacuumCut_eq_rooted
    (D₀ : AdaptedInfraredCutoffData) (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ n, V f m hf χ α n = 0)
    (hRatio : ∀ j, 1 + routeBReferenceIncoming (physicalNativeShellChart D₀) g j ≠ 0)
    (j : ℕ) (d : SelectedP180ScalarShape) (p : HeightTestPlane) (col : Colour) :
    let D := physicalNativeShellChart D₀
    let G := sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j)
    let Z := packet9RouteBReferenceAllOrderTaylorRun D₀ band g c V hfin
    let U := (routeBRestoreInitialOrdinaryQuartic D₀ g {Z with source := -Z.source}).toPrimitive.sourcePrepared j
    let owner (l : Fin 2) := (d.sourceSlots l).1
    let Dᵥ := packet9RouteBVacuumDatum d
    (∀ x y : JetLeg, Summable (fun z : Pt => ‖G.value (x,z) (y,0)‖)) →
    ∃ b w : Equiv.Perm (Fin d.q),
      let A := relabelledFamily (selectedPlaneOccurrenceFamily d) b w (Equiv.refl (Fin 0))
      ∀ pivot : (v : Fin (d.r+1)) → Fin (A.words v).length,
      let Child v := Item5ChildAllocation (L := JetLeg) A pivot owner v
      let child (v : Fin (d.r+1)) (y : Child v) :=
        U ((item5AllocationSlots owner v).map y.2) (A.words v).length
          (fun l => (y.1.val l).1) (fun l => (y.1.val l).2)
      (∀ v, Summable (fun y => ‖child v y‖)) →
      let I := ((v : Fin (d.r+1)) → Child v) × {x : Fin (d.r+1) → Pt // x (owner 0) = 0}
      let e (y : I) := ((item5PinnedBranchEquiv A pivot owner 0).symm y).2.val
      let place (y : I) (l : Fin (d.q+d.q+0)) :=
        let z := (y.1 (A.owner l)).1.val (A.wordSlot l)
        (z.1,z.2 + y.2.val (A.owner l))
      let rel (σ : Equiv.Perm (Fin d.q)) (y : I) := (∏ v, child v (y.1 v)) *
        gaussianMomentCoefficient (jetKernelOneStepCovariance G.value (place y ∘ Fin.castAdd 0)) σ
      (∑' z : Pt, heightTestPhase p (-z) *
        sourceRGVacuumContraction G (d.r+1) Dᵥ
          (fun v => U (subword [(0,col 0),(-z,col 1)] owner v))) =
        (jetKernelOneStepDatumNormalization Dᵥ.family * A.wickSign) *
          ∑ σ : Equiv.Perm (Fin d.q),
            if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
            then ∑' y : {y : I // (fun l => (item5BranchSourceOffsets y.1 l).2) = col},
              rel σ y.val * heightTestPhase p (((e y.val) 1).1 - ((e y.val) 0).1)
            else 0 := by
  classical
  intro D G Z U owner Dᵥ hLine
  let C := criticalComplexShells D (nativeStepRatio D g) true j
  obtain ⟨b,w,hCut⟩ := vacuumContraction_tested_eq_connectedMatchings_of_summable D C d
  refine ⟨b,w,?_⟩
  intro A pivot Child child hChild I e place rel
  let K (e : Fin 2 → CoefficientRgEdge) (v : Fin (d.r+1)) :=
    U (subword (List.ofFn e) (owner ∘ Fin.cast List.length_ofFn) v)
  let test (e : Fin 2 → CoefficientRgEdge) :=
    if e 0 = (0,col 0) ∧ (e 1).2 = col 1
    then heightTestPhase p ((e 1).1 - (e 0).1) else 0
  have hMatching (σ : Equiv.Perm (Fin d.q))
      (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤) :=
    routeB_pairHeightTest_rootedMatching_of_childMass D₀ band g c V hfin hV hRatio j G
      A pivot owner σ hc hLine p col hChild
  have hIndex := routeB_pairHeightTest_tsum_eq_displacements p col
    (fun e => sourceRGVacuumContraction G (d.r+1) Dᵥ (K e))
  have hK (z : Pt) :
      K ![(0,col 0),(-z,col 1)] = fun v => U (subword [(0,col 0),(-z,col 1)] owner v) := by
    funext v
    dsimp only [K]
    congr 1
  have hIndex' : (∑' e : Fin 2 → CoefficientRgEdge, test e *
      sourceRGVacuumContraction G (d.r+1) Dᵥ (K e)) =
      ∑' z : Pt, heightTestPhase p (-z) *
        sourceRGVacuumContraction G (d.r+1) Dᵥ
          (fun v => U (subword [(0,col 0),(-z,col 1)] owner v)) := by
    simpa only [hK] using hIndex
  have hCast : (Fin.castAdd 0 : Fin (d.q+d.q) → Fin (d.q+d.q+0)) = id :=
    funext fun l => Fin.ext rfl
  rw [← hIndex', hCut test K (fun σ hc => by
    simpa only [hCast, Function.comp_id, Nat.add_zero, A, G, C, K, test, U, Z] using (hMatching σ hc).1)]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  change (if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
    then _ else 0) = _
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · rw [ite_eq_left hc, ite_eq_left hc]
    simpa only [hCast, Function.comp_id, Nat.add_zero, A, G, C, K, test, U, Z, rel, child, place, e] using
      (hMatching σ hc).2
  · rw [ite_eq_right hc, ite_eq_right hc]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
