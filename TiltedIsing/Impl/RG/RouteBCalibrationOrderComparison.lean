-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRestoredLogOrdersFromSelected

/-! # Tested positive logarithmic order totals for calibration -/

public section

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The comparison at a fixed depth for the ordered transported profiles.
The physical plane words and the reference trace are supplied by the caller's
certificates. The support guard is on the Fourier profiles of this same test. -/
@[expose] def RouteBCalibrationOrderComparisonAt
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {m : ℕ}
    (Y : SelectedPlaneWords) (T : State) (c : Fin 3 → Fin 2 → ℂ)
    (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+) (band : ℝ) : Prop :=
  let J := fun l ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a l) k ω
  let U := routeBReceiverAlternated (prepared D g j (T j))
  let anchor : Fin (m+1) := ⟨m, Nat.lt_succ_self m⟩
  let tested := routeBTestedPlaneOccurrence D g j U a k
  Packet9FourierSupportedIn band J →
    ∀ n, 0 < n → routeBMarkedTestedPlaneOrder D g anchor J j Y n =
      ∑' o : {o // o.2.r + 1 = n}, tested o.val

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
