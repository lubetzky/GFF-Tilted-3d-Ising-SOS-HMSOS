-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.FiniteWindowHistory
public import TiltedIsing.Impl.RG.FourierActualContraction
import Mathlib.Tactic
@[expose] public section
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference.GMT20Parameters
open scoped SchwartzMap
namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow
noncomputable section
variable (w : Window) (g : ℝ) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
abbrev PilotMode (w : Window) := ↥(packet9Actual21ModeIndices w.L w.M)
abbrev PilotEntry (w : Window) := PilotMode w × PilotMode w × ℤˣ
def entryHistory (r : Fin m → PilotEntry w) (t : Fin m → ℂ) :
    ℕ → Alg (irDim (packet7InitialRadius w.D) w.L)
  | 0 =>
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let B := gmt20NativeUVRadius w.M
    let U := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) w.L w.M
    let X := ∑ i, (t i * (packet9InitialDensity w.D g (r i).2.2)⁻¹) •
      packet9Actual21ModeTerm w.D w.L w.M J i (r i).1 (r i).2.1 (r i).2.2
    gmt20NativeRestrictModes B c w.L (partialWick (gmt20NativeUVCovariance P
      packet7C3UVProfile c w.L w.M) (expTrunc (substitute (U + X))))
  | j+1 => step w w.L j (zAt w g j) (logNormalized (entryHistory r t j))
def entryShell (r : Fin m → PilotEntry w) (j : ℕ) (t : Fin m → ℂ) : ℂ :=
  let A := entryHistory w g J r
  let h := jointStop w
  if j < h then logRatio (fun u => A u (j+1)) t - scalarPart
    (gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D)
      w.L (zAt w g j) (logNormalized (A t j)))
  else if j = h then logRatio (fun u => integrate (low w h) (logNormalized (A u h))) t
  else 0
def EntryShellReadout (j : ℕ) : Prop :=
  let F := packet9BareProfileFourier J (packet9InitialDensity w.D g)
  ScalarHistoryRegularity w g F (jointStop w) ∧
    (∀ r : Fin m → PilotEntry w, AnalyticAt ℂ (entryShell w g J r j) 0) ∧
    comparisonShell w g F (jointStop w) j =
      ∑ r : Fin m → PilotEntry w, gmt20MixedDerivative (entryShell w g J r j)
theorem closedScalar_connected_zero {n : ℕ} (E : Alg n →ₗ[ℂ] ℂ) (X : Alg n) (b : ℂ) :
    E (X * (b • 1)) * E 1 - E X * E (b • 1) = 0 := by
  simp only [mul_smul_comm, mul_one, map_smul, smul_eq_mul]
  ring
def UniformPilotMass (D : AdaptedInfraredCutoffData)
    (γ : (v : Window) → ℕ → PilotEntry v → ℂ) : Prop :=
  ∃ W : ℝ, 0 ≤ W ∧ ∀ (L : ℝ) (hL : 0 < L) (M : ℕ) (j : ℕ),
    let v : Window := ⟨D, L, hL, M⟩
    8 ≤ packet9TorusSize D L 0 → j ≤ jointStop v →
      ∑ e : PilotEntry v, ‖γ v j e‖ * min 1
        (‖packet9Actual21ModeTransfer D L e.1 e.2.1‖ / infraredScale D.shell j) ≤ W
theorem eq_pilot_of_signed_rows (v : Window) (l : Packet9ScalarGroups 1 (ℤ × ℤ))
    (p : Packet9ScalarGroups 1 ReferenceSamplingPlane) (row γ : PilotEntry v → ℂ)
    (hr : ∀ e, row e = γ e * (packet9ScalarMarkedGroupsMultiplier l p
      (packet9Actual21ModeTransfer v.D v.L e.1 e.2.1) - packet9ScalarMarkedGroupsMultiplier l p 0)) :
    ∑ e, row e = packet9FourierPilotOpenLegPairing Finset.univ γ
      (fun e => packet9Actual21ModeTransfer v.D v.L e.1 e.2.1)
      (packet9ScalarMarkedGroupsMultiplier l p) :=
  Finset.sum_congr rfl (fun e _ => hr e)

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow
end
