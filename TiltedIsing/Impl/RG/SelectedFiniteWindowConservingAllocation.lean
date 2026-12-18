-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAllocatedVertexRead
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferSupportAssembly

/-! # Fixed-transfer conserving coordinates of the mixed allocations -/

public section

open MeasureTheory
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The mixed allocation reads on the outgoing mask follow from the
signed sector sums on positive even conserving coordinates. The
amplitude restriction uses the same transfer in each original slot. -/
theorem finiteWindowGroupedMixedAllocation_hasSum_of_conservingSectorJets
    (w : Window) (g : ℝ) (j k : ℕ) (hj : j ≤ jointStop w) (U : SelectedPlaneWords)
    (col : Fin 2 → Fin 3) (q : Fin 2 → ℤ × ℤ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (A : Fin 2 → PilotEntry w → ℂ)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    let X (t : Fin 2 → ℂ) := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
      (logNormalized (packet9PilotAmplitudeHistory w g J
        (fun i e => t i * if e.2.1.val - e.1.val = q i then A i e else 0) j))
    (∀ (n : ℕ) (σ : Fin n → Fin 2), StrictMono σ → ∀ p : SelectedScalarInputWord,
      IsFiniteMeasure (U p.1.val n p.2 (col ∘ σ)).variation) →
    (∀ (n : ℕ) (σ : Fin n → Fin 2), StrictMono σ →
      ∀ u, u.Nonempty → Even u.card → (∀ l ∈ u, InPhiBlock l) →
      (∀ Z, b.coord u (Q Z) = b.coord u Z) →
      (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
        ∏ l, finiteWindowTransferCharacter T x (q (σ l))) →
      HasSum (fun p : SelectedScalarInputWord => b.coord u
        (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
          (q ∘ σ) (U p.1.val n p.2 (col ∘ σ))))
        (iteratedFDeriv ℂ n (fun t => b.coord u (Q (X t))) 0
          (fun l => Pi.single (σ l) 1))) →
    ∀ (i l h : Fin k) u, HasSum (fun p : SelectedScalarInputWord => b.coord u
      (Q (finiteWindowAllocatedTransferWord w U col q (![l,i] : Fin 2 → Fin k) h p)))
      (b.coord u (Q (finiteWindowGroupedMixedVertex k X i l h))) := by
  intro c T Q b X hFinite hRead
  apply finiteWindowGroupedMixedAllocation_hasSum_of_sectorJets w j k U col q X
  intro n σ hσ
  letI (p : SelectedScalarInputWord) : IsFiniteMeasure (U p.1.val n p.2 (col ∘ σ)).variation :=
    hFinite n σ hσ p
  exact finiteWindow_preparedTransferWord_hasSum_of_conserving w g J A q σ j hj hreg hModes
    (fun p : SelectedScalarInputWord => p.1.val) (fun p => p.1.property.1)
    (fun p => p.1.property.2) (fun p => Prod.fst ∘ p.2) (fun p => selectedPlaneDirections ∘ p.2)
    (fun p => U p.1.val n p.2 (col ∘ σ)) (hRead n σ hσ)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
