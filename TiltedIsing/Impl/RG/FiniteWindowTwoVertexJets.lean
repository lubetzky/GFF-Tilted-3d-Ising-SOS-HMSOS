-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowShellReadout
public import TiltedIsing.Impl.Reference.C3AbsorbedDensity
import Mathlib.Tactic

/-! # Same-history two-source jets before fermion closure

This is the finite-window reference statement for two ordered density entries. It keeps
the complete Grassmann-valued mixed jet through one absorbed Gaussian step and takes the connected
scalar only afterward. The designated bilinear closure is the second cumulant.
This is a conditional proof helper, not the source conclusion (§5.7.1 [`sec:sharp-source-flow`]).
-/

@[expose] public section

open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- The two-slot jet identity for the actual history. Both ordered entries are
retained, including repetitions. The algebra-valued assertion holds in every exterior coordinate;
the scalar assertion closes only after the one-block term, both first jets, and the full mixed jet
have all reached the absorbed integration. The regularity condition is the same finite-window
guard used by the telescope, not a source premise. -/
@[expose] def Packet9SameHistoryTwoVertexJetFormula_of_scalarRegularity (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (r : Fin 2 → PilotEntry w) (j : ℕ) (_hj : j ≤ jointStop w) : Prop :=
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let H := jointStop w
  let z := zAt w g j
  let A := entryHistory w g J r
  let U := fun t => if j < H then gmt20NativeShellInput P c w.L z
      (logNormalized (A t j)) else logNormalized (A t j)
  let C := if j < H then P.shellCovariance c w.L j z else low w H
  let Y := fun t => if j < H then A t (j + 1) else integrate C (U t)
  let b := basis (irDim c w.L)
  let u := fun s t => b.coord s (U t)
  let D := fun i : Fin 2 =>
    ∑ s, (fderiv ℂ (u s) 0 (Pi.single i 1)) • b s
  let M := ∑ s, gmt20MixedDerivative (u s) • b s
  let V := packet7C3IntegrateMarks C (U 0) (D 0, D 1, M)
  ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) H →
    (∀ s, gmt20MixedDerivative (fun t => b.coord s (Y t)) = b.coord s V.mixed) ∧
      gmt20MixedDerivative (entryShell w g J r j) =
        scalarPart V.mixedLog - (if j < H then scalarPart M else 0)

/- The cutoff guard bounds this same-history identity to the actual finite run. Beyond the joint
stop the row shell is zero, so an unbounded scale parameter would state an unrelated identity. -/

/-- Coordinate extraction from the two-slot jet definitions is exact: the first slot derivatives
and the mixed derivative remain the corresponding coefficients in the finite Grassmann basis. -/
theorem packet9TwoVertexJetData_coordinate {n : ℕ}
    (U : (Fin 2 → ℂ) → Alg n) :
    let b := basis n
    let u := fun s t => b.coord s (U t)
    let D := fun i : Fin 2 =>
      ∑ s, (fderiv ℂ (u s) 0 (Pi.single i 1)) • b s
    let M := ∑ s, gmt20MixedDerivative (u s) • b s
    (∀ i s, b.coord s (D i) = fderiv ℂ (u s) 0 (Pi.single i 1)) ∧
      (∀ s, b.coord s M = gmt20MixedDerivative (u s)) := by
  classical
  constructor
  · intro i s
    simp only [map_sum, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  · intro s
    simp only [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp

/-- The ordinary vacuum of the marked Gaussian step is nonzero on the regularity domain. Before
the joint stop it is the next vacuum of the same reference history; at the stop it is the terminal
vacuum. This supplies the denominator guard for the closure without adding it as an input. -/
theorem packet9TwoVertexIntegratedMarks_ordinary_ne_zero_of_regular (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (r : Fin 2 → PilotEntry w) (j : ℕ) (hj : j ≤ jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let H := jointStop w
    let z := zAt w g j
    let A := entryHistory w g J r
    let U := fun t => if j < H then gmt20NativeShellInput P c w.L z
        (logNormalized (A t j)) else logNormalized (A t j)
    let C := if j < H then P.shellCovariance c w.L j z else low w H
    let b := basis (irDim c w.L)
    let u := fun s t => b.coord s (U t)
    let D := fun i : Fin 2 =>
      ∑ s, (fderiv ℂ (u s) 0 (Pi.single i 1)) • b s
    let M := ∑ s, gmt20MixedDerivative (u s) • b s
    scalarPart (packet7C3IntegrateMarks C (U 0) (D 0, D 1, M)).ordinary ≠ 0 := by
  classical
  let F := packet9BareProfileFourier J (packet9InitialDensity w.D g)
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let H := jointStop w
  let z := zAt w g j
  let A := fun t : Fin 2 → ℂ => entryHistory w g J r t
  let U := fun t => if j < H then gmt20NativeShellInput P c w.L z
      (logNormalized (A t j)) else logNormalized (A t j)
  let C := if j < H then P.shellCovariance c w.L j z else low w H
  have hA (k : ℕ) : entryHistory w g J r 0 k = W w g F k 0 := by
    have hzero : (fun i : Fin 2 => fun e : PilotEntry w =>
        if e = r i then (0 : ℂ) else 0) = 0 := by
      funext i e
      simp
    have hentry := packet9PilotAmplitudeHistory_onehot_eq_entryHistory w g J r (fun _ => 0) k
    rw [hzero] at hentry
    have hall := packet9PilotAmplitudeHistory_allModes_eq_W w g J k
      (fun _ : Fin 2 => 0)
    have hzero' : (fun _ : Fin 2 => (0 : ℂ)) = (0 : Fin 2 → ℂ) := by
      funext i
      simp
    have hbase := hentry.symm.trans hall
    rw [hzero'] at hbase
    simpa [A, F] using hbase
  rcases hreg with ⟨_, _, _, _, hW, _, _, _, _, hterminal, _, _, _, _⟩
  change scalarPart (integrate C (U 0)) ≠ 0
  by_cases hlt : j < jointStop w
  · have hj' : j + 1 ≤ jointStop w := by omega
    have hstep : integrate (P.shellCovariance c w.L j z)
        (gmt20NativeShellInput P c w.L z (logNormalized (A 0 j))) = A 0 (j + 1) := by
      rfl
    simp only [U, C, H, if_pos hlt]
    rw [hstep]
    rw [show A 0 (j + 1) = W w g F (j + 1) 0 by simpa [A] using hA (j + 1)]
    exact hW (j + 1) hj'
  · have hEq : j = jointStop w := by omega
    subst j
    simp only [U, C, H, if_neg (by omega)]
    change scalarPart (integrate (low w H) (logNormalized (A 0 H))) ≠ 0
    rw [show A 0 H = W w g F H 0 by simpa [A] using hA H]
    exact hterminal

/-- For two independently labelled density slots, joint analyticity of the complete amplitude
history lets the mixed derivative pass through the finite mode sum. Each summand is the actual
two-entry shell, including its one-block subtraction; no exterior degree is projected away. -/
theorem packet9TwoVertexAmplitudeShell_modeSum_of_regular (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    gmt20MixedDerivative (fun t : Fin 2 → ℂ =>
      packet9PilotAmplitudeShell w g J j (fun i _ => t i)) =
      ∑ r : Fin 2 → PilotEntry w,
        gmt20MixedDerivative (fun t : Fin 2 → ℂ =>
          entryShell w g J r j t) := by
  exact packet9PilotAmplitudeShell_mixedDerivative_eq_entryShell_sum w g J j
    (packet9PilotAmplitudeShell_analyticAt_of_regular w g J hreg j)

/-- The integrated mixed two-slot coefficient closes by the second cumulant. The source-free
one-block term `M` remains inside the mixed expectation, while the product of the two first jets
is paired against the same ordinary weight before subtracting the disconnected product. -/
theorem packet9TwoVertexIntegratedMarks_p193_cumulant {n : ℕ}
    (C : Fin n → ℂ) (U D₀ D₁ M : Alg n)
    (hZ : scalarPart (partialWick C (expTrunc (substitute U))) ≠ 0) :
    let V := packet7C3IntegrateMarks C U (D₀, D₁, M)
    scalarPart V.mixedLog =
      scalarPart (partialWick C
        (expTrunc (substitute U) * (substitute M + substitute D₀ * substitute D₁))) /
          scalarPart (partialWick C (expTrunc (substitute U))) -
        (scalarPart (partialWick C (expTrunc (substitute U) * substitute D₀)) /
            scalarPart (partialWick C (expTrunc (substitute U)))) *
          (scalarPart (partialWick C (expTrunc (substitute U) * substitute D₁)) /
            scalarPart (partialWick C (expTrunc (substitute U)))) := by
  dsimp only
  have h := Packet7C3MarkedWeight.scalarPart_mixedLog
    (packet7C3IntegrateMarks C U (D₀, D₁, M)) hZ
  simpa [packet7C3IntegrateMarks] using h

/-- Separates the one-block second jet from the product of the two first jets, without
projecting away any exterior degree. This is the form used when the first jets are expanded into
the designated density bilinears. -/
theorem packet9TwoVertexIntegratedMarks_p193_oneBlock_and_bilinear {n : ℕ}
    (C : Fin n → ℂ) (U D₀ D₁ M : Alg n)
    (hZ : scalarPart (partialWick C (expTrunc (substitute U))) ≠ 0) :
    let V := packet7C3IntegrateMarks C U (D₀, D₁, M)
    scalarPart V.mixedLog =
      scalarPart (partialWick C
        (expTrunc (substitute U) * substitute M)) /
          scalarPart (partialWick C (expTrunc (substitute U))) +
        scalarPart (partialWick C
          (expTrunc (substitute U) * (substitute D₀ * substitute D₁))) /
          scalarPart (partialWick C (expTrunc (substitute U))) -
        (scalarPart (partialWick C
          (expTrunc (substitute U) * substitute D₀)) /
            scalarPart (partialWick C (expTrunc (substitute U)))) *
          (scalarPart (partialWick C
            (expTrunc (substitute U) * substitute D₁)) /
            scalarPart (partialWick C (expTrunc (substitute U)))) := by
  dsimp only
  rw [packet9TwoVertexIntegratedMarks_p193_cumulant C U D₀ D₁ M hZ]
  simp only [mul_add, map_add, add_div]

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow
