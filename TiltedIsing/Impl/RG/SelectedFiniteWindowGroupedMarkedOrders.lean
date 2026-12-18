-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedLogOrder
import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstSourceLogOrder

/-! # Marked logarithmic orders from grouped incoming word sums -/

public section

open MeasureTheory
open scoped BigOperators ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The row index at a fixed arity and source allocation. -/
abbrev FiniteWindowGroupedCutIndex (r : ℕ) :=
  Σ p : Fin (r+1) → SelectedScalarInputWord, FiniteWindowPositiveCut p

/-- The signed test of a retained cut on its ordered source transfers. -/
@[expose] noncomputable def finiteWindowGroupedCutRead {r m : ℕ}
    (w : Window) (g : ℝ) (j : ℕ) [Fact (0 < packet7InitialRadius w.D / 2*w.L)]
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (q : Fin m → ℤ × ℤ)
    (alloc : Fin m → Fin (r+1))
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L)))
    (a : FiniteWindowGroupedCutIndex r) : ℂ :=
  let K := finiteWindowGroupedCut a.1 a.2
  let d := K.directions (fun i => selectedPlaneDirections ∘ (a.1 i).2)
  (basis _).coord u (finiteWindowTransferWord w K.colors d q
    (finiteWindowGroupedCutMeasure w g j U col alloc a.1 a.2))

/-- The mass of the very same retained cut rows before Taylor localization. -/
@[expose] noncomputable def finiteWindowGroupedCutMass {r m : ℕ}
    (w : Window) (g : ℝ) (j : ℕ) [Fact (0 < packet7InitialRadius w.D / 2*w.L)]
    (κ ρ s R : ℝ) [Fact (0 < R*(packet7InitialRadius w.D / 2*w.L))]
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (alloc : Fin m → Fin (r+1)) : ℝ≥0∞ :=
  let K (a : FiniteWindowGroupedCutIndex r) := finiteWindowGroupedCut a.1 a.2
  nativeJetFamilyMass (fun a => (K a).degree) (packet7InitialRadius w.D / 2*w.L) κ ρ s R
    (fun a => (K a).directions (fun i => selectedPlaneDirections ∘ (a.1 i).2))
    (fun a => finiteWindowGroupedCutMeasure w g j U col alloc a.1 a.2)

private theorem hasSum_sigma_finite {A : Type*} [Fintype A] {I : A → Type*}
    (v : (Σ a, I a) → ℂ) (f : A → ℂ)
    (h : ∀ a, HasSum (fun i => v ⟨a,i⟩) (f a)) :
    HasSum v (∑ a, f a) :=
  (hasSum_fintype f).sigma_of_hasSum h
    ((summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr
      ⟨fun a => (h a).summable.norm, Summable.of_finite⟩).of_norm

/-- The raw one-mark logarithmic order is the signed sum over the marked
vertex and the positive retained cuts. Every term uses the same grouped
incoming table and the actual window covariance. -/
theorem finiteWindowGroupedFirstLogOrder_hasSum_of_incoming
    (w : Window) (g : ℝ) (j r : ℕ) (hj : j < jointStop w)
    [Fact (0 < packet7InitialRadius w.D / 2*w.L)]
    (κ ρ R : ℝ) [Fact (0 < R*(packet7InitialRadius w.D / 2*w.L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (q : Fin 1 → ℤ × ℤ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (a : Fin 2 → PilotEntry w → ℂ)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (s : Fin 2) (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let z := zAt w g j
    let P := packet7C3Parameters w.D
    let C := P.shellCovariance c w.L j z
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    let X (t : Fin 2 → ℂ) := gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j))
    let d := ∑ v, fderiv ℂ (fun t => b.coord v (X t)) 0 (Pi.single s 1) • b v
    let Y (i : Fin (r+1)) := Function.update (fun _ : Fin (r+1) => X 0) i d
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
      ∏ l, finiteWindowTransferCharacter T x (q l)) →
    (∀ V, b.coord u (Q V) = b.coord u V) →
    (∀ f n β χ, Even f → 0 < f → n ≤ 1 → IsFiniteMeasure (U f n β χ).variation) →
    (∀ i h v, HasSum (fun p => b.coord v
      (Q (finiteWindowAllocatedTransferWord w U col q (fun _ => i) h p)))
        (b.coord v (Q (Y i h)))) →
    (∀ i, finiteWindowGroupedCutMass (r := r) w g j κ ρ R R U col (fun _ => i) < ⊤) →
    HasSum (fun p : Σ _ : Fin (r+1), FiniteWindowGroupedCutIndex r =>
      finiteWindowGroupedCutRead w g j U col q (fun _ => p.1) u p.2)
      (fderiv ℂ (fun t => b.coord u (stepLogCoefficient C (substitute (X t)) (r+1)))
        0 (Pi.single s 1)) := by
  intro c T z P C Q b X d Y hNeutral hMask hV hRows hMass
  let eval (i : Fin (r+1)) :=
    ((r+1).factorial : ℂ)⁻¹ * b.coord u (phiEmbed (gaussianCovarianceJointCumulant
      (Matrix.diagonal C) (fun h => splitAlg (substitute (Y i h)))))
  rw [packet8_finiteWindowPreparedLogOrder_firstDerivative_allocations w g J a j (r+1)
    hj hreg (b.coord u) s]
  change HasSum _ (∑ i, eval i)
  exact hasSum_sigma_finite _ eval fun i =>
    finiteWindowGroupedLogOrder_hasSum_of_incoming w g j κ ρ R R hκ hρ hR
      U col q (fun _ => i) u hu hNeutral hV (Y i) (hRows i) hMask (hMass i)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
