-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowHistoryModeBridge
public import TiltedIsing.Impl.RG.DressedReferenceParity
import all TiltedIsing.Impl.RG.FiniteWindowTwoVertexHistoryParity
import TiltedIsing.Impl.RG.FiniteWindowTelescopeAlgebra
import all TiltedIsing.Impl.Reference.SelectedOrdinarySuccessor
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedResummation
import all TiltedIsing.Impl.Reference.ReceivingContractions
import all TiltedIsing.Impl.Reference.ReceivingParity
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Exact preparation at the next finite-window shell -/

public section

open scoped SchwartzMap
open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The finite amplitude-labelled history is even for jointly varied
amplitudes, including the profiles with a transfer filter. -/
theorem packet8_finiteWindowAmplitudeHistory_even
    (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin m → PilotEntry w → ℂ) (j : ℕ) :
    Packet9ReferenceEven (packet9PilotAmplitudeHistory w g J a j) := by
  induction j with
  | zero =>
      classical
      unfold packet9PilotAmplitudeHistory packet9PilotUVModeWeight
      apply packet9HistoryRestrictModes_even
      apply packet9ReferenceWick_even
      apply packet9ReferenceExpTrunc_even
      apply packet9ReferenceSubstitute_even
      apply packet9HistoryEven_add (packet9HistoryUVVertex_even w.D g w.L w.M)
      unfold Packet9ReferenceEven
      simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun e _ =>
          congrArg (_ • ·) (packet9HistoryActualModeTerm_even w.D w.L w.M J i e.1 e.2.1 e.2.2)
  | succ j ih =>
      exact packet9ReferenceWick_even _ (packet9ReferenceExpTrunc_even
        (packet9ReferenceSubstitute_even
          (packet9ReferenceShellInput_even w.D w.L (zAt w g j)
            (packet9HistoryLogNormalized_even ih))))

/-- Summing the actual signed logarithmic orders reconstructs each
positive-field coordinate at the next preparation. The next kinetic
contact and the next divisor are both selected by the same window. -/
theorem packet8_finiteWindowAmplitudeSuccessor_coord_hasSum_of_vacuumLog
    (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin m → PilotEntry w → ℂ) (j : ℕ)
    (hv : scalarPart (packet9PilotAmplitudeHistory w g J a j) ≠ 0) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let V := packet9PilotAmplitudeHistory w g J a
    let y := zAt w g j
    let z := zAt w g (j+1)
    let K := localQuadratic c w.L (fun _ => 0) (fun ω =>
      (z * Complex.I * P.sqrtDisc, -z * ((ω : ℤ) : ℂ) * P.sqrtDisc))
    let A := stepLogCoefficient (P.shellCovariance c w.L j y)
      (substitute (gmt20NativeShellInput P c w.L y (logNormalized (V j))))
    Summable (fun n => ‖scalarPart (A n)‖) →
    scalarPart (V (j+1)) ≠ 0 ∧
      ∀ u : Finset (Fin (4*irDim c w.L)), u.Nonempty →
        HasSum (fun n => (1+z)⁻¹ ^ (u.card/2) *
          ((basis _).coord u (A (n+1)) - if n = 0 then (basis _).coord u K else 0))
          ((basis _).coord u (gmt20NativeShellInput P c w.L z (logNormalized (V (j+1))))) := by
  intro c P V y z K A hA
  let C := P.shellCovariance c w.L j y
  let X := substitute (gmt20NativeShellInput P c w.L y (logNormalized (V j)))
  have hX : scalarPart X = 0 := by
    rw [show X = substitute (gmt20NativeShellInput P c w.L y (logNormalized (V j))) from rfl,
      scalarPart_substitute]
    exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero P c w.L y _
      (scalarPart_logNormalized hv)
  have hEven : parityMap _ (splitAlg X) = splitAlg X := by
    have hV := packet8_finiteWindowAmplitudeHistory_even w g J a j
    have hLog := packet9HistoryLogNormalized_even hV
    unfold X gmt20NativeShellInput
    apply parityMap_split_substitute_rescaleEven
    rw [map_sub, show parityMap _ (logNormalized (V j)) = logNormalized (V j) from hLog,
      parityMap_localQuadratic]
  obtain ⟨hW,hCoord⟩ := stepLog_coord_hasSum_of_vacuumLog C hX hEven hA
  refine ⟨hW, fun u hu => ?_⟩
  have hSum : HasSum (fun n => (basis _).coord u (A (n+1)))
      ((basis _).coord u (logNormalized (V (j+1)))) := hCoord u hu
  have hK : HasSum (fun n : ℕ => if n = 0 then (basis _).coord u K else 0) ((basis _).coord u K) :=
    hasSum_ite_eq 0 _
  rw [gmt20NativeShellInput, coord_rescaleEven, map_sub]
  exact (hSum.sub hK).mul_left ((1+z)⁻¹ ^ (u.card/2))

section

attribute [local instance] resumFinite resumNormed resumAlgebra resumComplete

private theorem window_scalarStep_eq_exp_of_vacuumLog {n : ℕ}
    (C : Fin n → ℂ) (X : Alg n) (hX : scalarPart X = 0)
    (hEven : parityMap _ (splitAlg X) = splitAlg X)
    (hs : Summable (fun k => ‖scalarPart (stepLogCoefficient C X k)‖)) :
    scalarPart (partialWick C (expTrunc X)) =
      Complex.exp (∑' k, scalarPart (stepLogCoefficient C X k)) := by
  classical
  have hNorm := summable_norm_stepLogCoefficient_of_vacuumLog C hX hEven hs
  let targetAddGroup : IsTopologicalAddGroup (Alg n) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  let targetBoundedSMul : IsBoundedSMul ℂ (Alg n) :=
    IsBoundedSMul.of_norm_smul_le (resumAlgebra n).norm_smul_le
  let targetContinuousSMul : ContinuousSMul ℂ (Alg n) := IsBoundedSMul.continuousSMul
  have hCoord (u : Finset (Fin (4*n))) :
      Summable (fun k => ‖(basis n).coord u (stepLogCoefficient C X k)‖) := by
    let read := (basis n).coord u
    exact (hNorm.of_norm.hasSum.map read read.continuous_of_finiteDimensional).summable.norm
  rw [(partialWick_expTrunc_of_summable C hX hCoord).1]
  congr 1
  change (basis n).coord ∅ (stepLogSum C X) = _
  simp only [stepLogSum, map_sum, map_smul, coord_basis, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

end

/-- The regular-shell logarithm is the germ of the signed scalar order sum
centered at zero amplitude, given local absolute summability and continuity
of the sum. The statement allows projection onto a chosen source transfer. -/
theorem packet8_finiteWindowAmplitudeShell_eventuallyEq_of_vacuumLog
    (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : (Fin m → ℂ) → Fin m → PilotEntry w → ℂ) (ha : a 0 = 0)
    (j : ℕ) (hj : j < jointStop w) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let V t := packet9PilotAmplitudeHistory w g J (a t) j
    let z := zAt w g j
    let C := P.shellCovariance c w.L j z
    let U t := gmt20NativeShellInput P c w.L z (logNormalized (V t))
    let A t := stepLogCoefficient C (substitute (U t))
    let H t := ∑' n, scalarPart (A t n)
    (∀ᶠ t in 𝓝 0, scalarPart (V t) ≠ 0 ∧ Summable (fun n => ‖scalarPart (A t n)‖)) →
    ContinuousAt H 0 →
    (fun t => packet9PilotAmplitudeShell w g J j (a t)) =ᶠ[𝓝 0]
      fun t => H t - H 0 := by
  classical
  intro c P V z C U A H hMass hH
  have hExp (t) (hv : scalarPart (V t) ≠ 0) (hs : Summable (fun n => ‖scalarPart (A t n)‖)) :
      scalarPart (U t) = 0 ∧
        scalarPart (packet9PilotAmplitudeHistory w g J (a t) (j+1)) = Complex.exp (H t) := by
    have hU : scalarPart (U t) = 0 :=
      gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero P c w.L z _
        (scalarPart_logNormalized hv)
    have hEven : parityMap _ (splitAlg (substitute (U t))) = splitAlg (substitute (U t)) := by
      dsimp only [U]
      unfold gmt20NativeShellInput
      apply parityMap_split_substitute_rescaleEven
      rw [map_sub, show parityMap _ (logNormalized (V t)) = logNormalized (V t) from
        packet9HistoryLogNormalized_even (packet8_finiteWindowAmplitudeHistory_even w g J (a t) j),
        parityMap_localQuadratic]
    exact ⟨hU, window_scalarStep_eq_exp_of_vacuumLog C (substitute (U t))
      ((scalarPart_substitute (U t)).trans hU) hEven hs⟩
  have hBase := (hExp 0 (mem_of_mem_nhds hMass).1 (mem_of_mem_nhds hMass).2).2
  rw [ha] at hBase
  have hIm : ContinuousAt (fun t => (H t - H 0).im) 0 :=
    Complex.continuous_im.continuousAt.comp (hH.sub continuousAt_const)
  have hNear : ∀ᶠ t in 𝓝 0, (H t - H 0).im ∈ Set.Ioo (-Real.pi) Real.pi :=
    hIm.eventually (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
  filter_upwards [hMass, hNear] with t ht ht'
  obtain ⟨hU, hNext⟩ := hExp t ht.1 ht.2
  unfold packet9PilotAmplitudeShell
  rw [ite_eq_left hj, hNext, hBase, ← Complex.exp_sub, Complex.log_exp ht'.1 ht'.2.le]
  rw [show scalarPart (gmt20NativeShellInput P c w.L z (logNormalized (V t))) = 0 from hU, sub_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
