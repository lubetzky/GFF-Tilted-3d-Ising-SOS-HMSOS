-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllOrderRun
public import TiltedIsing.Impl.RG.RouteBCalibrationAllOrderDifference
public import TiltedIsing.Impl.RG.RouteBProjectedDifferenceBudget

/-! # The all-order comparison budget for the projected calibration -/

public section

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

private theorem scaledReference
    (A : AdaptedInfraredCutoffData) (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (lam : ℂ) :
    (packet9RouteBReferenceAllOrderRun A band g c V hfin).routeBScale lam =
      (routeBRestoreInitialOrdinaryQuartic A g
        (routeBOrientedTaylorRun A band g c V hfin)).routeBScale lam := by
  let P := (routeBRestoreInitialOrdinaryQuartic A g
    (routeBOrientedTaylorRun A band g c V hfin)).routeBScale lam
  let I := routeBSourceEndpoint lam
    (packet9RouteBReferenceAllOrderTaylorRun A band g (-c) V hfin).initial
  let J := routeBSourceEndpoint lam
    (packet8RouteBReferencePhaseZeroTaylorRun A band g (-c) V hfin).initial
  have hInitial : I = J := by
    funext w n a x
    simp only [I, J, routeBSourceEndpoint]
    by_cases hw : w.2.length ≤ 1
    · simp only [ite_eq_left hw,
        packet9RouteBReferenceAllOrderTaylorRun_initial_eq A band g (-c) V hfin w hw]
    · simp only [ite_eq_right hw]
  change { P with initial := I } = { P with initial := J }
  rw [hInitial]

/-- The all-order admissions lift the H₅ difference budget to the runs. -/
theorem packet9RouteB_projectedAllOrderBudget_of_admissible
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin)
    {lam : ℂ} {Q₀ κ b ρ c₁ cΓ E Cz Cs δ : ℝ}
    (hb₀ : 0 ≤ b) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) :
    let A := movingNativeChart T.outer
    let Y₀ := (packet8NativeRunYPhysical T).withoutLocalMass
    let P₀ := packet9RouteBReferenceAllOrderRun A band g c V hfin
    let Y := Y₀.routeBAllOrderScale lam
    let P := P₀.routeBAllOrderScale lam
    P.Admissible κ b ρ E Cz Cs c₁ cΓ 1 δ 0 0 →
    Y.Admissible κ b ρ E Cz Cs c₁ cΓ 1 δ 0 0 →
    Packet8RouteBDifferenceAt
      ((routeBRestoreInitialOrdinaryQuartic A g
        (routeBOrientedTaylorRun A band g c V hfin)).routeBScale lam)
      (Y₀.routeBScale lam) c₁ cΓ ρ κ b Q₀ →
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ j,
      P.DifferenceBudget Y κ b ρ c₁ cΓ 1 0 Q (fun t => Q * decay (1 / 32) ^ t) j := by
  intro A Y₀ P₀ Y P hP hY hDiff
  apply packet9RouteB_allOrderDifferenceAt_of_admissible P₀ Y₀ hb₀ hδ hE h₁ hΓ hP hY
  simpa only [P₀, scaledReference A band g c V hfin lam] using hDiff

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
