-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedKineticEnvelope
public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeGroupedKinetic
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel

/-! # The same signed kinetic cut on the two prepared ordinary runs -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The transfer of an ordinary grouped cut is the paired read on that
cut, with its signed coefficient and retained directions unchanged. -/
theorem finiteWindowGroupedKineticTerm_eq_paired
    (w : Window) (z : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    (p : Σ r, FiniteWindowGroupedCutIndex r) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let K := finiteWindowGroupedCut p.2.1 p.2.2
    let d := K.directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
    let ν := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j w.L) U p.2
    finiteWindowGroupedKineticTerm w z j U p =
      nativeKineticTestTwo c w.L (nativeSuccessorPairedJetWord c w.L T a K.colors d ν) := by
  intro c T a K d ν
  change nativeKineticTestTwo c w.L (finiteWindowTransferWord w K.colors d Fin.elim0 ν) = _
  rw [show (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 from Subsingleton.elim _ _,
    finiteWindowTransferWord_zeroTransfer_eq_paired]

/-- The signed undivided plane read of the ordinary cut used by both
kinetic series. The ratio here is the incoming ratio. -/
@[expose] noncomputable def finiteWindowGroupedKineticPlaneRead
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    (p : Σ r, FiniteWindowGroupedCutIndex r) : ℂ :=
  let K := finiteWindowGroupedCut p.2.1 p.2.2
  let dirs (k : Fin (p.1+1)) := selectedPlaneDirections ∘ (p.2.1 k).2
  let ν := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.2
  ((packet7C3Parameters D).sqrtDisc : ℂ) * (Complex.I * nativePositionContactAmplitude
    (K.trim dirs (nativePositionSourceDegree_le 0)) nativePositionTrimGeometryP K.colors 1 ν
    (nativePositionKineticLabel true 1))

/-- The native stencil sums the same grouped kinetic terms as the
auxiliary stencil once its masked input and vacuum series are supplied.
The retained-cut envelope gives absolute summability directly. -/
theorem nativeOrdinary_kinetic_hasSum_of_groupedPrice
    (w : Window) (g : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    (hU : ∀ v : SelectedScalarInputWord, IsFiniteMeasure (U v.1.val 0 v.2 Fin.elim0).variation)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight
      (packet7C3Parameters w.D) packet7C3UVProfile (packet7InitialRadius w.D)
      packet7Gaussian g w.L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum w.D g w.L k ≠ 0)
    (hSize : (2 * Real.pi / packet7InitialRadius w.D) * 2^j ≤ w.L)
    (E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞) (hE : (∑' p, E p) ≠ ⊤) :
    let D := w.D
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let z := nativeStepRatio D g j
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let X := gmt20NativeShellInput P c w.L z (V j w.L)
    let Q := nativeReceivingLowModeProjection c w.L j
    let Y (q : SelectedScalarInputWord) := finiteWindowTransferWord w (Prod.fst ∘ q.2)
      (selectedPlaneDirections ∘ q.2) Fin.elim0 (U q.1.val 0 q.2 Fin.elim0)
    Summable (fun r => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g w.L j)
      (substitute X) r)‖) →
    (∀ u, HasSum (fun q => (basis _).coord u (Q (Y q))) ((basis _).coord u (Q X))) →
    (∀ p, ‖finiteWindowGroupedKineticTerm w z j U p‖ₑ ≤ E p) →
    HasSum (finiteWindowGroupedKineticTerm w z j U)
      (nativeKineticTestTwo c w.L (V (j+1) w.L)) := by
  intro D c P z V X Q Y hVac hRead hBound
  have hAbs : Summable (finiteWindowGroupedKineticTerm w z j U) :=
    Summable.of_enorm (ne_top_of_le_ne_top hE (ENNReal.tsum_le_tsum hBound))
  convert nativeOrdinary_kinetic_hasSum_of_groupedCuts w g j U hU hUV hIR hSize hVac ?_ ?_ using 1
  · exact funext (finiteWindowGroupedKineticTerm_eq_paired w z j U)
  · intro u
    haveI : Fact (0 < c/2*w.L) := ⟨mul_pos (packet7InitialRadius_half_pos D) w.pos⟩
    simpa only [Y, show (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 from Subsingleton.elim _ _,
      finiteWindowTransferWord_zeroTransfer_eq_paired] using hRead u
  · exact hAbs.congr (finiteWindowGroupedKineticTerm_eq_paired w z j U)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
