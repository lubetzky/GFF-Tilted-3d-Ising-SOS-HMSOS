-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedPairingReadout
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedLocalizedIncoming
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumRows
import TiltedIsing.Impl.RG.RouteBReferencePinnedBBFMass
import all TiltedIsing.Impl.RG.RouteBReferencePlaneExit

/-! # The signed scalar Fourier goal on the selected Route B receiver -/

public section

open MeasureTheory Metric
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The signed two-source scalar sum on the selected receiver, at unit
multiplier. The phase, normalization and history index are those of the
third input of `routeB_selectedTestedPairing_of_occurrenceFourier`. -/
@[expose] def RouteBSelectedScalarOccurrenceFourier
    (D : AdaptedInfraredCutoffData) (g r : ℝ) (c : Fin 3 → Bool → ℂ) (U : State)
    {K : KernelChart} (Q : Item5PrescribedExpansion K) : Prop :=
  let R j := receiverWords D g c j (U j)
  let row (j : ℕ) (col : Colour) (o : SelectedP180ShapeHistory) :=
    selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o
  ∀ j i t (p : ReferenceSamplingPlane), p ∈ Metric.ball 0 r →
    let k := packet8Refl p
    let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
    HasSum (fun o : SelectedP180ShapeHistory => ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
      ∫ᵛ x, packet8ForwardPhase q (displacement D x)
        ∂[ContinuousLinearMap.mul ℝ ℂ; row j ![i,t] o])
      (p180Item5Plane 1 Q j i t k)

/-- The scalar displacement test routes the opposite angular momenta
`-k` and `k` through the first and second source slots. -/
theorem routeB_scalarSourceMomenta (k : ℝ × ℝ) :
    let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
    let p : ReferenceSamplingPlane := (2 * Real.pi)⁻¹ • q
    (![p,-p] : Fin 2 → ReferenceSamplingPlane) =
      fun l => referenceWickCenterMomentum (![(-k),k] l) := by
  intro q p
  have hq : referencePairCoordinates.symm k = q := by
    apply referencePairCoordinates.injective
    rw [referencePairCoordinates.apply_symm_apply]
    rcases k with ⟨u,v⟩
    rfl
  funext l
  fin_cases l
  · simp [referenceWickCenterMomentum, hq, p, neg_smul, smul_neg]
  · simp [referenceWickCenterMomentum, hq, p, neg_smul]

/-- Agreement of positive-field words preserves the incoming identity.
This transports the incoming clause across the insertion of the scalar
sector on the same plane state. -/
theorem Packet9RouteBPreparedIncomingOnBand.congr_positiveFields
    {D : AdaptedInfraredCutoffData} {j : ℕ} {band : ℝ} {M : ℕ}
    {L : SourceWord → Raw} {B B' : SelectedPlaneWords}
    (hIncoming : Packet9RouteBPreparedIncomingOnBand D j band M L B)
    (hWords : ∀ f, 0 < f → B' f = B f) :
    Packet9RouteBPreparedIncomingOnBand D j band M L B' := by
  intro f m hf he hm α p ζ c hNeutral hField hBand ξ charge hReciprocal
  simpa only [hWords f (by omega : 0 < f)] using
    hIncoming f m hf he hm α p ζ c hNeutral hField hBand hReciprocal

/-- A tested height momentum inside a radius bounded by the incoming band
gives two in-band source momenta with the same ordering as the scalar test. -/
theorem routeB_scalarSourceMomenta_mem_band
    {p : ReferenceSamplingPlane} {r band : ℝ} (hp : p ∈ Metric.ball 0 r) (hr : r ≤ band) :
    let k := packet8Refl p
    let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
    let u : ReferenceSamplingPlane := (2 * Real.pi)⁻¹ • q
    ∀ l : Fin 2, ‖referenceWickAngularMomentum (![u,-u] l)‖ ≤ band := by
  intro k q u l
  have hk : ‖k‖ ≤ band :=
    (norm_packet8Refl_le p).trans ((mem_ball_zero_iff.mp hp).le.trans hr)
  rw [routeB_scalarSourceMomenta k, referenceWickAngularMomentum_center]
  fin_cases l <;> simpa using hk

/-- The actual Item 5 input gives the lattice half of the scalar series
when its joint BBF history mass is summable. -/
theorem routeB_item5Plane_hasSum_BBFRows_of_summable
    {K : KernelChart} (Q : Item5PrescribedExpansion K) (j : ℕ) (i t : Fin 3) (k : ℝ × ℝ) :
    let row (x : Pt × BulkVacuumRowIndex 2) :=
      bulkVacuumBBFRow (Q.toPrimitive.paired j) (Q.toPrimitive.sourcePrepared j)
        [(0, i), (-x.1, t)] x.2
    Summable (fun x => ‖row x‖) →
    HasSum (fun x => heightTestPhase (packet8ReflInv k) (-x.1) * (2 * row x))
      (p180Item5Plane 1 Q j i t k) := by
  intro row hMass
  let tested (x : Pt × BulkVacuumRowIndex 2) :=
    heightTestPhase (packet8ReflInv k) (-x.1) * (2 * row x)
  have hTest : Summable (fun x => ‖tested x‖) := by
    simpa only [tested, norm_mul, norm_heightTestPhase, one_mul] using
      hMass.mul_left ‖(2 : ℂ)‖
  have hFibres (z : Pt) :
      HasSum (fun u => tested (z,u))
        (heightTestPhase (packet8ReflInv k) (-z) * p180Item5Kernel 1 Q j i t z) := by
    let e : SourceWord := [(0, i), (-z, t)]
    have he : List.ofFn (![(0, i), (-z, t)] : Fin 2 → CoefficientRgEdge) = e := by
      simp [e, List.ofFn_succ]
    have h := bulkVacuumBBFRows_hasSum_of_summable
      (Q.toPrimitive.paired j) (Q.toPrimitive.sourcePrepared j)
      (e := e) (by simp [e]) (hMass.prod_factor z)
    unfold p180Item5Kernel p180Item5Pair
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, he, Item5PrescribedExpansion.connectedOutput,
      sourceRGRawSector, dite_true, one_mul]
    exact (h.mul_left 2).mul_left (heightTestPhase (packet8ReflInv k) (-z))
  have hTotal := (hTest.of_norm.hasSum.prod_fiberwise hFibres).tsum_eq
  change (∑' z, heightTestPhase (packet8ReflInv k) (-z) * p180Item5Kernel 1 Q j i t z) =
    (∑' x, tested x) at hTotal
  change HasSum tested (∑' z, heightTestPhase (packet8ReflInv k) (-z) * p180Item5Kernel 1 Q j i t z)
  rw [hTotal]
  exact hTest.of_norm.hasSum

/-- At the selected fixed price, the lattice side of the scalar comparison
is jointly summable over the pinned displacement and signed histories. -/
theorem routeB_selectedItem5Plane_hasSum_BBFRows_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ}
      {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ band : ℝ, 0 < band → 2*band < Real.pi →
      ∃ δ > 0, ∀ (a : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let A := movingNativeChart (P.O a.1 a.2)
        let D := packet7C3SelectedChart P a
        ∀ (F : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ), F.PinnedViaUV D →
        let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
        let Q := routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }
        ∀ (j : ℕ) (i t : Fin 3) (k : ℝ × ℝ),
          let row (y : Pt × BulkVacuumRowIndex 2) :=
            bulkVacuumBBFRow (Q.toPrimitive.paired j) (Q.toPrimitive.sourcePrepared j)
              [(0,i),(-y.1,t)] y.2
          Summable (fun y => ‖row y‖) ∧
            HasSum (fun y => heightTestPhase (packet8ReflInv k) (-y.1) * (2 * row y))
              (p180Item5Plane 1 Q j i t k) := by
  obtain ⟨S,hS,hFixed⟩ := packet9RouteB_selectedFixedPriceSectors_of_proposition10
    support hsupport hPrinted
  refine ⟨S,hS,?_⟩
  intro W b s P hs band hb hπ
  obtain ⟨κ,ρ,Ci,Cg,Cp,x,δ,hκ,hρ,hCi,hCg,hCp,hδ,hτ,hSmall,hRows⟩ :=
    hFixed P hs band hb hπ
  refine ⟨δ,hδ,?_⟩
  intro a g hg A D F hfin c hPin Z Q j i t k row
  obtain ⟨⟨G⟩,hCov,hSector,hOrd,_⟩ := hRows a g hg F hfin c hPin j
  have hτ' : Real.sqrt Cg / ρ ≤ 1/8 := by linarith
  have hMass : Summable (fun y => ‖row y‖) :=
    routeB_pinnedPairBBF_summable_of_sectorReserve G hCi.le hCg hρ hτ' hSmall
      (Q.toPrimitive.sourcePrepared j) hCov.norm_translate (fun _ => hSector) hOrd i t
  exact ⟨hMass,routeB_item5Plane_hasSum_BBFRows_of_summable Q j i t k hMass⟩

/-- Matching signed sums at each connected order gives the occurrence
Fourier goal. Both sides keep the ordered source colours and their own
complete histories inside each order. -/
theorem routeB_selectedScalarOccurrenceFourier_of_orderSums
    (D : AdaptedInfraredCutoffData) (g κ r : ℝ) (c : Fin 3 → Bool → ℂ) (U : State)
    {K : KernelChart} (Q : Item5PrescribedExpansion K) (hκ : 0 ≤ κ)
    (hRows : absoluteRowsTaylorLocalized D g κ (fun j => receiverWords D g c j (U j)))
    (hScalar : ∀ j col E, MeasurableSet E →
      HasSum (fun o => selectedP180PlaneOccurrenceTerm D g j (receiverWords D g c j (U j))
        col (.inr 1) o E) (U j 0 2 Fin.elim0 col E))
    (hMass : ∀ j (i t : Fin 3), Summable (fun y : Pt × BulkVacuumRowIndex 2 =>
      ‖bulkVacuumBBFRow (Q.toPrimitive.paired j) (Q.toPrimitive.sourcePrepared j)
        [(0,i),(-y.1,t)] y.2‖))
    (hOrder : ∀ j i t (p : ReferenceSamplingPlane), p ∈ Metric.ball 0 r →
      let k := packet8Refl p
      let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
      ∀ n : ℕ,
        (∑' o : {o : SelectedP180ShapeHistory // o.1.r = n},
          ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
          ∫ᵛ x, packet8ForwardPhase q (displacement D x) ∂[ContinuousLinearMap.mul ℝ ℂ;
            selectedP180PlaneOccurrenceTerm D g j (receiverWords D g c j (U j)) ![i,t] (.inr 1) o.val]) =
        ∑' y : {y : Pt × BulkVacuumRowIndex 2 // y.2.1 = n},
          heightTestPhase (packet8ReflInv k) (-y.val.1) * (2 *
            bulkVacuumBBFRow (Q.toPrimitive.paired j) (Q.toPrimitive.sourcePrepared j)
              [(0,i),(-y.val.1,t)] y.val.2)) :
    RouteBSelectedScalarOccurrenceFourier D g r c U Q := by
  intro j i t p hp
  classical
  let R := fun l => receiverWords D g c l (U l)
  let row := fun o => selectedP180PlaneOccurrenceTerm D g j (R j) ![i,t] (.inr 1) o
  let k := packet8Refl p
  let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
  let F (x : Pos 0 2) := packet8ForwardPhase q (displacement D x)
  let C := ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2
  let : Countable SelectedP180ShapeHistory := selectedP180ShapeHistory_countable
  have hF : Measurable F :=
    (continuous_forwardPhase q).measurable.comp (measurable_displacement D)
  have hBound (x : Pos 0 2) : ‖F x‖ ≤ 1 := (norm_forwardPhase q (displacement D x)).le
  have hPlane := (routeB_hasSum_integral_of_setwise row
    (U j 0 2 Fin.elim0 ![i,t])
    (routeB_localizedScalarVariation_of_absoluteRows D g κ R hκ hRows j ![i,t])
    (hScalar j ![i,t]) F hF hBound).mul_left C
  have hLattice := routeB_item5Plane_hasSum_BBFRows_of_summable Q j i t k (hMass j i t)
  have hP := hPlane.tsum_fiberwise (fun o : SelectedP180ShapeHistory => o.1.r)
  have hL := hLattice.tsum_fiberwise (fun y : Pt × BulkVacuumRowIndex 2 => y.2.1)
  have hEq := (hP.congr_fun fun n => (hOrder j i t p hp n).symm).unique hL
  change HasSum (fun o => C * ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; row o])
    (p180Item5Plane 1 Q j i t k)
  exact hEq ▸ hPlane

example (D : AdaptedInfraredCutoffData) (g κ r : ℝ) (c : Fin 3 → Bool → ℂ)
    (U : State) {K : KernelChart} (Q : Item5PrescribedExpansion K)
    (hκ : 0 ≤ κ)
    (hRows : absoluteRowsTaylorLocalized D g κ (fun j => receiverWords D g c j (U j)))
    (hScalar : ∀ j col, IsFiniteMeasure (U j 0 2 Fin.elim0 col).variation ∧
      ∀ E, MeasurableSet E → HasSum (fun o => selectedP180PlaneOccurrenceTerm D g j
        (receiverWords D g c j (U j)) col (.inr 1) o E) (U j 0 2 Fin.elim0 col E))
    (hFourier : RouteBSelectedScalarOccurrenceFourier D g r c U Q) :
    RouteBSelectedTestedPairing D r 1 Q U := by
  exact routeB_selectedTestedPairing_of_occurrenceFourier D g κ r c U 1 Q hκ
    hRows hScalar hFourier

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
