-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceConservedReceiverAssembly
public import TiltedIsing.Impl.RG.RouteBReferenceOrderedConservedFourier
import TiltedIsing.Impl.RG.RouteBReferenceOrderedFieldReciprocal
import TiltedIsing.Impl.RG.RouteBReferenceProjectedChildFactorial
import all TiltedIsing.Impl.RG.RouteBReferenceFourierRootReserve
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
import TiltedIsing.Impl.Reference.W4FirstShellSupportHalf

/-! # The untrimmed outgoing Fourier read for the selected incoming induction -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The untrimmed ordered lattice field reads the raw plane successor at
conserved transfer and vanishes on the other reciprocal transfers. -/
theorem packet9RouteB_orderedFieldFourier_hasSum_receiver
    (A : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ) (band : ℝ)
    {f m : ℕ} (hf : 2 ≤ f) (he : Even f) (hm : m ≤ M)
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3)
    (B V : SelectedPlaneWords) :
    let D := physicalNativeShellChart A
    let G := sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j)
    let a₀ : Slots f m := .inl ⟨0, zero_lt_two.trans_le hf⟩
    let μ : Slots f m → Plane := Sum.elim
      (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
      (fun l => referenceWickCenterMomentum (η l))
    let Shapes := Σ β : ReceiverLegs f, SelectedPlaneShape (m := m) β
    let P : SelectedPlaneWords := fun t k β c =>
      ∑ π : Equiv.Perm (Fin t), ((π.sign : ℂ) / (t.factorial : ℂ)) •
        (B t k (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) c).map
          (fun x => x ∘ Sum.map π.symm id)
    ∀ {U : SourceWord → Raw},
    ‖nativeStepRatio D g j‖ ≤ 1/2 →
    PhysicalT2SourceCovariant D.shell.p U →
    (∀ l, momentumNorm (D.A (u l)) < 2 * infraredScale D.shell (j+1)) →
    (∑ l, referenceFlavorCharge (α l)) = 0 →
    (∀ l, ‖η l‖ ≤ band) →
    (∀ e n (a : Fin n → JetLeg) x, (∑ l, referenceFlavorCharge (a l).1) ≠ 0 → U e n a x = 0) →
    Packet9RouteBPreparedIncomingOnBand D j band M U P →
    ∀ {κ ρ Ci Cg Cp x : ℝ},
    0 ≤ κ → 0 < ρ → 0 ≤ Ci → 0 < Cg → 4*(Real.sqrt Cg / ρ) ≤ 1/4 → 2*(Ci/Cg)*x < 1 →
    (∀ {n : ℕ} (c : Fin n → Fin 3), Summable (correctionSectorRow U c κ ρ (infraredScale D.shell j))) →
    (∑' v, correctionSectorRow U (Fin.elim0 : Fin 0 → Fin 3) κ ρ (infraredScale D.shell j) v) < x →
    (∀ n t (legs : ReceiverLegs n) (c : Fin t → Fin 3),
      2 ≤ n → Even n → t ≤ m →
      ¬ PlaneFlavourNeutral D (Prod.fst ∘ legs) → B n t legs c = 0) →
    (∀ β : ReceiverLegs f,
      (∑' d : SelectedPlaneShape (m := m) β,
        (selectedPlaneOccurrenceRow d D g j B col a₀).variation Set.univ) ≠ ⊤) →
    (∀ (β : ReceiverLegs f) E, MeasurableSet E →
      HasSum (fun d : SelectedPlaneShape (m := m) β =>
        selectedPlaneOccurrenceRow d D g j B col a₀ E) (V f m β col E)) →
    (∀ (d : Shapes) (i : Fin (d.2.r+1)), IsFiniteMeasure (selectedPlaneVertexInput d.2 B col i).variation) →
    (∀ (d : Shapes) (H : histories d.2),
      Integrable (fun y : PlacedBlocks d.2.fields d.2.sources ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        selectedPlaneOccurrenceFactor d.2 *
          planeHistoryDensityAt D g j (selectedPlaneOccurrenceFamily d.2) d.2.pick
            (selectedPlaneBlackColour d.2) (selectedPlaneWhiteColour d.2)
            (fun i l => selectedPlaneDirections (d.2.legs i l)) H.1.val H.2.val
            (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d.2) d.2.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct (selectedPlaneVertexInput d.2 B col)).variation.prod
          (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))) →
    let I := (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+m-1)
    let Y (v : I) := v.2.val ∘ (nativeUVC3LatticeSlots f m hf).symm
    let e (v : I) := List.ofFn (fun l => (selectedPatchFourierCoord (Y v (.inr l)),col l))
    let a (v : I) (i : Fin f) := (α i,v.1 i)
    let test (v : I) := (jetSymbolPhase α u (Y v ∘ Sum.inl) * jetWordMultiplier α v.1 u) *
      ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (Y v (.inr l)))
    let total := (∑ l, infraredPhysicalMomenta D.shell.p α u l) + ∑ l, η l
    SourceMergerRowBounds (sourceRGRescaledPairing G (infraredScale D.shell j)) κ
      (infraredScale D.shell j) Ci Cg Cp →
    (∀ a b : JetLeg, Summable (fun x : Pt => ‖G.value (a,x) (b,0)‖)) →
    InfraredReciprocalMomentum total →
    HasSum (fun v : I => orderedField G U (e v) f (a v) (Y v ∘ Sum.inl) * test v)
      (if total = 0 then ((packet7C3SeedPhysicalFactor D f : ℂ) / (m.factorial : ℂ)) *
        receiverAction D V col (planeColourOfLabel D ∘ α) μ else 0) := by
  classical
  intro D G a₀ μ Shapes P U hz hCov hu hNeutral hη hRaw hIncoming
    κ ρ Ci Cg Cp x hκ hρ hCi hCg hGram hSmall hSectors hOrd hB hMass hSet hFinite hInt
    I Y e a test total hBounds hLine hRec
  have hz' : ‖nativeStepRatio D g j‖ < 1 := hz.trans_lt (by norm_num)
  by_cases hTotal : total = 0
  · rw [ite_eq_left hTotal]
    have hConserved : (∑ k, μ k) = 0 := by
      change (∑ k, Sum.elim
        (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
        (fun l => referenceWickCenterMomentum (η l)) k) = 0
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, ← referenceWickCenterMomentum_sum,
        ← referenceWickCenterMomentum_add]
      have h := hTotal
      change (∑ l, infraredPhysicalMomenta D.shell.p α u l) + ∑ l, η l = 0 at h
      rw [infraredPhysicalMomenta_sum_of_neutral _ α u hNeutral] at h
      rw [h, referenceWickCenterMomentum_zero]
    have hScale : infraredScale D.shell (j+1) ≤ infraredScale D.shell j := by
      rw [infraredScale_succ]
      exact div_le_self (div_pos D.shell.dStar.property (by positivity)).le (by norm_num)
    have hu' (l) := (hu l).trans_le (mul_le_mul_of_nonneg_left hScale (by norm_num : 0 ≤ (2 : ℝ)))
    have hBox := routeB_fourierCoordinate_le_of_adaptedBand D j u hu'
    have hSum := packet9RouteB_orderedFieldFourier_hasSum_conserved_degreeSum
      D (nativeStepRatio D g) j M band hz' P hCov hf he α u η col hm hu hNeutral hη hRaw hIncoming
      hκ hρ hCi hCg hGram hSmall (le_max_left ..) hSectors hOrd hBox hBounds hLine hTotal
    have hCancel := routeB_projectedChildFactorial_cancel D B col α μ
      (fun β => complexMeasure_isFiniteMeasure_variation (B f m β col))
    have hReceiver := routeB_conservedPlaneReceiver_eq_carry_add_datumSeries
      A g j (zero_lt_two.trans_le hf) he a₀ B V col α u η hz hConserved
      hB hMass hSet hFinite hInt
    rw [hReceiver, ← hCancel]
    exact hSum
  · rw [ite_eq_right hTotal]
    exact packet9RouteB_orderedFieldFourier_hasSum_zero_of_nonzeroReciprocal
      D (nativeStepRatio D g) j M band hz' P hCov hf he α u η col hNeutral hm hu hη hRaw hIncoming
      hκ hρ hCi hCg hGram hSmall hSectors hOrd hBounds hLine hRec hTotal

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
