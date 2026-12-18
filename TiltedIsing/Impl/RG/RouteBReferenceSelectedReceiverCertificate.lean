-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedLocalized
public import TiltedIsing.Impl.RG.RouteBReferencePlaneTestedActivity

/-! # The selected receiver's localized preparation and successor laws -/

public section

open MeasureTheory TiltedIsing.Impl.Height
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Integrability for every history of a shape with the given prepared words. -/
@[expose] def routeBReceiverHistoryIntegrable (D : AdaptedInfraredCutoffData) (g : ℝ)
    (j : ℕ) (V : SelectedPlaneWords) {f n : ℕ} {β : ReceiverLegs f}
    (d : SelectedPlaneShape (m := n) β) (col : Fin n → Fin 3) : Prop :=
    let G := selectedPlaneOccurrenceFamily d
    let Y := selectedPlaneVertexInput d V col
    ∀ H : histories d,
      Integrable (fun y : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j G d.pick
          (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
          (fun i l => selectedPlaneDirections (d.legs i l)) H.1.val H.2.val
          (nativePositionHistoryPlacement G d.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct Y).variation.prod (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))

/-- The native L4 successor keeps the setwise row at positive source order
and the prepared conserved action at zero source order. -/
@[expose] def RouteBReceiverSuccessor (D : AdaptedInfraredCutoffData) (g : ℝ) (M j : ℕ)
    (B U next : SelectedPlaneWords) : Prop :=
  let ok := @routeBReceiverHistoryIntegrable D g j
  ∃ W : SelectedPlaneWords,
    (∀ f n (hf : 2 ≤ f), Even f → n ≤ M → ∀ β col,
      IsFiniteMeasure (B f n β col).variation ∧ IsFiniteMeasure (U f n β col).variation ∧
      (∀ d : SelectedPlaneShape (m := n) β, ok B d col) ∧
      ((∑' d : SelectedPlaneShape (m := n) β,
        (selectedPlaneOccurrenceRow d D g j B col (.inl ⟨0,by omega⟩)).variation Set.univ) < ⊤) ∧
      (∀ E, MeasurableSet E → HasSum (fun d : SelectedPlaneShape (m := n) β =>
        selectedPlaneOccurrenceRow d D g j B col (.inl ⟨0,by omega⟩) E) (W f n β col E)) ∧
      (0 < n → next f n β col = W f n β col) ∧
      (∀ (p : Slots f n → Plane), (∑ a, p a) = 0 →
        HasSum (fun d : SelectedPlaneShape (m := n) β =>
          (1 + nativeStepRatio D g (j+1))⁻¹ ^ (f / 2) *
            ((∏ i, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
              (p (.inl i)) (selectedPlaneDirections (β i))) *
              (selectedPlaneOccurrenceFactor d * ((selectedPlaneOccurrenceFamily d).wickSign *
                ∑ σ, planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily d) d.pick 0
                  (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
                  (fun i l => selectedPlaneDirections (d.legs i l)) d.sourceSlots
                  (selectedPlaneVertexInput d B col) p σ))))
          (receiverLeaf D (prepared D g (j+1) W f n β col) (selectedPlaneDirections ∘ β) p -
            receiverLeaf D (selectedP180KineticSubtraction D g (j+1) f n β col)
              (selectedPlaneDirections ∘ β) p)) ∧
      (¬ PlaneFlavourNeutral D (Prod.fst ∘ β) → U f n β col = 0)) ∧
    let V := prepared D g (j+1) W
    ∀ f, 2 ≤ f → Even f → ∀ col : Fin 0 → Fin 3,
      (∀ β, IsFiniteMeasure (V f 0 β col).variation) ∧
      ∀ (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane), ∑ k, μ k = 0 →
        receiverAction D (prepared D g (j+1) next) col α μ = receiverAction D V col α μ

/-- The field alternation in the localized prepared receiver. -/
@[expose] noncomputable def routeBReceiverAlternated (B : SelectedPlaneWords) : SelectedPlaneWords :=
  fun f n β col =>
    ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
      (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
        (fun x => x ∘ Sum.map π.symm id)

/-- The L4 prices and tested history bounds on the incoming words. -/
@[expose] def RouteBReceiverLocalizedRowsAt (D : AdaptedInfraredCutoffData) (g κ ρ C : ℝ)
    (M j : ℕ) (B U ordinary next : SelectedPlaneWords) : Prop :=
  let ok := @routeBReceiverHistoryIntegrable D g j
  ‖nativeStepRatio D g j‖ ≤ 1/2 ∧
  (∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
    boundedSourceInputActivity M κ ρ 1 j B ⟨f,0,p⟩) ≤ ENNReal.ofReal (C*‖g‖) ∧
  (∀ n ≤ M, (∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
    boundedSourceInputActivity M κ ρ 1 j B ⟨f,n,p⟩) < ⊤) ∧
  (∀ {f n : ℕ} (β : ReceiverLegs f) (col : Fin n → Fin 3) (d : SelectedPlaneShape (m := n) β),
    n ≤ M → Nonempty (Slots f n) → ok U d col) ∧
  (∀ f, 2 ≤ f → Even f → ∀ β col, B f 0 β col = ordinary f 0 β col) ∧
  (∀ m, m+1 = M → ∀ (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+),
    let Shape := SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)
    let ν (s : (Fin (m+1) → Fin 3) × Shape) :=
      selectedPlaneOccurrenceRow s.2 D g j U s.1 (.inr 0)
    let test (s : (Fin (m+1) → Fin 3) × Shape) (x : Pos 0 (m+1)) (z : Plane) :=
      ∏ i, packet9TransportedSourceR (fun r _ => if r = s.1 i then 1 else 0) (a i) k true
        (z + physical D (x (.inr i)))
    (∀ s, Integrable (Function.uncurry (test s)) ((ν s).variation.prod volume)) ∧
    Summable (fun s => ‖routeBTestedPlaneOccurrence D g j U a k s‖)) ∧
  RouteBReceiverSuccessor D g M j B U next

/-- The L4 prices, integrable histories and successor on one receiver and
one ordinary comparison state. -/
@[expose] def RouteBReceiverLocalizedAt (D : AdaptedInfraredCutoffData) (g κ ρ C : ℝ)
    (M : ℕ) (T Uord : State) (j : ℕ) : Prop :=
  let B := prepared D g j (T j)
  RouteBReceiverLocalizedRowsAt D g κ ρ C M j B (routeBReceiverAlternated B) (Uord j) (T (j+1))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
