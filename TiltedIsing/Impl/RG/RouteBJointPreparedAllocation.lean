-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
public import TiltedIsing.Impl.RG.RouteBReferenceVacuumJetLabels
public import TiltedIsing.Impl.RG.RouteBReferenceTestedFibres
public import TiltedIsing.Impl.RG.SelectedPlaneContractWithDensityDisc
public import TiltedIsing.Impl.RG.SelectedReceiverAction
public import TiltedIsing.Impl.RG.SourceTransportComparisonR
public import TiltedIsing.Impl.RG.StatementCards
public import TiltedIsing.Impl.Reference.PlaneFlavourNeutral
import TiltedIsing.Impl.RG.RouteBReferenceRoutedComparison

/-! # All-order prepared reference allocation -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Classical MeasureTheory
open scoped BigOperators ENNReal
open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Height PlaneContract

/-- The all-order prepared plane state and the signed allocation comparison
for the sampled reference run. The allocation retains the Wick colours and each
ordered source owner. retains measure-level flavour neutrality at every
source order through `M`, including the ordinary sector. -/
@[expose] def Packet9RouteBJointPreparedAllocation
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin : ∀ f n hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^r •
      V f n hf χ α r).variation Set.univ) ≠ ⊤)
    (T : PlaneContract.State)
    (m : ℕ) (ε R : ℝ) (S : ℕ × ℕ → ℝ) (k₀ : ℕ+) : Prop :=
  let D := physicalNativeShellChart A
  let M := m + 1
  let Z := packet9RouteBReferenceAllOrderTaylorRun A b g c V hfin
  let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
  (3 ≤ M ∧ R / ((k₀ : ℕ) : ℝ) ≤ b ∧ (M : ℝ) * (R / ((k₀ : ℕ) : ℝ)) < 2 * Real.pi) ∧
  V.PinnedViaUV D ∧ 0 < b ∧ 2*b < Real.pi ∧
  (∀ ω, packet9InitialDensity D g ω ≠ 0) ∧
  (∀ f n (hf : 2 ≤ f), Even f → n ≤ M → ∀ β col,
    T 0 f n β col = if ∀ l, (β l).2 = JetMultiIndex.zero then
      ∑ χ : Fin n → Bool,
        ((n.factorial : ℂ) * ∏ l, packet9ChiralityTransport D c (col l) (χ l) /
          ((infraredScale D.shell 0 : ℂ) * packet9InitialDensity D g (if χ l then 1 else -1))) •
        routeBReferenceUVMeasure D g V f n hf χ (fun l => (β l).1) (hfin _ _ _ _ _)
      else 0) ∧
  ∀ j : ℕ,
    let B := prepared D g j (T j)
    let U : SelectedPlaneWords := fun f n β col =>
      ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
        (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
          (fun x => x ∘ Sum.map π.symm id)
    let ok (W : SelectedPlaneWords) {t n : ℕ} {out : Fin t → SelectedPlaneLeg}
        (d : SelectedPlaneShape (m := n) out) (col : Fin n → Fin 3) :=
      let G := selectedPlaneOccurrenceFamily d
      let Y := selectedPlaneVertexInput d W col
      ∀ H : histories d,
        Integrable (fun y : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
          selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j G d.pick
            (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
            (fun i l => selectedPlaneDirections (d.legs i l)) H.1.val H.2.val
            (nativePositionHistoryPlacement G d.pick H 0 y.1 y.2))
          ((referenceUV_coefficientProduct Y).variation.prod
            (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))
    ‖nativeStepRatio D g j‖ ≤ 1/2 ∧
    (∃ W : SelectedPlaneWords,
      (∀ f n (hf : 2 ≤ f), Even f → n ≤ M → ∀ β col,
        IsFiniteMeasure (B f n β col).variation ∧
        IsFiniteMeasure (U f n β col).variation ∧
        (∀ d : SelectedPlaneShape (m := n) β, ok B d col) ∧
        (∀ E, MeasurableSet E →
          HasSum (fun d : SelectedPlaneShape (m := n) β =>
            selectedPlaneOccurrenceRow d D g j B col (.inl ⟨0, by omega⟩) E)
            (W f n β col E)) ∧
        (0 < n → T (j+1) f n β col = W f n β col) ∧
        (¬ PlaneFlavourNeutral D (Prod.fst ∘ β) → U f n β col = 0)) ∧
      let P := prepared D g (j+1) W
      ∀ f, 2 ≤ f → Even f → ∀ col : Fin 0 → Fin 3,
        (∀ β, IsFiniteMeasure (P f 0 β col).variation) ∧
        ∀ (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane),
          (∑ a, μ a) = 0 →
          receiverAction D (prepared D g (j+1) (T (j+1))) col α μ =
            receiverAction D P col α μ) ∧
    (∀ n, n ≤ M → ∀ (col : Fin n → Fin 3) f (hf : 2 ≤ f), Even f →
      ∀ χ τ : Fin f → Bool,
      let α l := ((routeBVacuumJetLegEquiv D).symm ((χ l, τ l), JetMultiIndex.zero)).1
      (∑ l, referenceFlavorCharge (α l)) = 0 →
      ∀ (p : Fin f → ℝ × ℝ) (η : Fin n → ℝ × ℝ),
      (∀ l, momentumNorm (D.A (p l)) < 2 * infraredScale D.shell j) →
      (∀ i, ‖η i‖ ≤ b) →
      let z := (∑ l, infraredPhysicalMomenta D.shell.p α p l) + ∑ i, η i
      InfraredReciprocalMomentum z →
      let s := nativeUVC3LatticeSlots f n hf
      let μ := Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • p l))
        (referenceWickCenterMomentum ∘ η)
      HasSum (fun y : (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+n-1) =>
        let x := y.2.val ∘ s.symm
        let e := fun i => (selectedPatchFourierCoord (x (.inr i)), col i)
        Q.sourcePrepared j (List.ofFn e) f (fun l => (α l,y.1 l)) (x ∘ Sum.inl) *
          (jetSymbolPhase α p (x ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
          ∏ i, o4WardSamplingPhase (η i) (rgIntegerDisplacement (x (.inr i))))
        (if z = 0 then ((f.factorial : ℂ) / n.factorial) * (packet7C3SeedPhysicalFactor D f : ℂ) *
          ∑ δ : Fin f → JetMultiIndex,
            let β := fun l => ((χ l, τ l), δ l)
            receiverLeaf D (U f n β col) (selectedPlaneDirections ∘ β) μ
         else 0)) ∧
    ∀ a : Fin M → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
    ∀ k : ℕ+, k₀ ≤ k →
      let L := packet9LatticeProfiles a k
      let I := Σ e : Fin M → CoefficientRgEdge, BulkVacuumRowIndex (List.ofFn e).length
      let row (e : Fin M → CoefficientRgEdge) :=
        bulkVacuumBBFRow (Q.paired j) (Q.sourcePrepared j) (List.ofFn e)
      let tested (p : I) := ((M.factorial : ℂ) * 1 * (-1 : ℂ)^M * ∏ i, L i (p.1 i)) * row p.1 p.2
      let Alloc := Σ r : ℕ, SourceRGVacuumColorDatum (r+1) × (Fin M → Fin (r+1))
      let root (p : I) : Alloc := ⟨p.2.1,p.2.2.1,p.2.2.2.1 ∘ Fin.cast List.length_ofFn.symm⟩
      let Shape := SelectedPlaneShape (m := M) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)
      let ν (s : (Fin M → Fin 3) × Shape) := selectedPlaneOccurrenceRow s.2 D g j U s.1 (.inr 0)
      let test (s : (Fin M → Fin 3) × Shape) (x : Pos 0 M) (z : PlaneContract.Plane) :=
        ∏ i, packet9TransportedSourceR (fun r _ => if r = s.1 i then 1 else 0) (a i) k true
          (z + physical D (x (.inr i)))
      let F s := (-1 : ℂ)^M * ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
        ∫ᵛ x, (∫ z, test s x z) ∂[ContinuousLinearMap.mul ℝ ℂ; ν s]
      (∀ s : (Fin M → Fin 3) × Shape, ok U s.2 s.1 ∧ IsFiniteMeasure (ν s).variation ∧
        Integrable (Function.uncurry (test s)) ((ν s).variation.prod volume)) ∧
      Summable (fun s => ‖F s‖) ∧
      (∀ e : Fin M → CoefficientRgEdge, Summable (fun u => ‖row e u‖)) ∧
      Summable (fun p => ‖tested p‖) ∧
      ∀ d : Alloc,
        (∑' s : (Fin M → Fin 3) × {legs : ∀ i, Fin (d.2.1.degree i + 2) → SelectedPlaneLeg //
          ∀ i k, (legs i k).1.2 = d.2.1.color i k},
          F (s.1, (packet9RouteBVacuumShapeFibreEquiv d.2.1 d.2.2 s.2).val)) =
        ∑' p : {p // root p = d}, tested p.val

-- Check the scalar consumer with the signed rows obtained from the allocation.
example (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (T : PlaneContract.State)
    (m : ℕ) (ε R : ℝ) (S : ℕ × ℕ → ℝ) (k₀ : ℕ+)
    (h : Packet9RouteBJointPreparedAllocation A b g c V hfin T m ε R S k₀)
    (j : ℕ) (a : Fin (m + 1) → EdgeSourceProfiles)
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (k : ℕ+) (hk : k₀ ≤ k) : True := by
  have hRows := (h.2.2.2.2.2.2 j).2.2.2 a ha k hk
  have _hSum := packet9RouteBReference_hasSum_of_testedFibres A b g c V hfin j m
    (packet9LatticeProfiles a k) 1 _ hRows.2.1 hRows.2.2.1 hRows.2.2.2.1 hRows.2.2.2.2
  trivial

-- Check the pointwise leaf hypothesis after the incoming jet sum is expanded.
example {W : CoefficientRgCompactLiquidWeightSet} {s : {x : ℝ // 0 < x}} {support b : ℝ}
    (B : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}
    (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ v, Fin (f v)) (root : Fin (r + 1))
    (word : ∀ v, Fin (f v) ≃ Fin (A.words v).length)
    (hword : ∀ v x, (A.words v).get (word v x) = slotEnum q t (pick.symm ⟨v, x⟩))
    (hret : ∀ a, (pick (.inr (.inr a))).1 = A.owner (Fin.natAdd (q + q) a))
    (slot : Fin m → Σ v, Fin (src v)) (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (α : Fin t → Fin 4) (u : Fin t → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (χ ψ : Fin q → Bool) (dirs : ∀ v, Fin (f v) → List (Fin 2))
    (U : ∀ v, VM (f v) (src v))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hm : ∀ e, χ (σ e) = ψ e)
    (hchir : ∀ e, χ (σ e) =
      decide (packet7C3Chirality (referenceLatticeOrientedFlavor (packet7C3SelectedChart B i)
        (w e)) = 1))
    (hneutral : ∀ v, ∑ l, referenceFlavorCharge
      (routedSlotLabels σ w α ((A.words v).get l)) = 0)
    (hfield : ∀ l, momentumNorm ((packet7C3SelectedChart B i).A (u l)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcharge : (∑ l, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u l) +
      ∑ l, η l = 0) : True := by
  let D := packet7C3SelectedChart B i
  let F := fun v (β : Fin (f v) → Fin 4) (p : Fin (f v) → ℝ × ℝ)
      (η' : Fin (src v) → ℝ × ℝ) =>
    receiverLeaf D (U v) (dirs v)
      (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (β l) • p l))
        (referenceWickCenterMomentum ∘ η'))
  have _hRouted := routeB_latticeRouted_mul_eq_of_leafSymbols B i g j A pick root word
    hword hret slot σ w α u η χ ψ dirs U hc hm hchir hneutral F hfield hcharge (by
      intro k v _ _
      exact congrArg (fun μ => receiverLeaf D (U v) (dirs v) μ)
        (routeB_planeLegMomentum_eq_slots pick slot σ w α u η _ v).symm)
  trivial

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
