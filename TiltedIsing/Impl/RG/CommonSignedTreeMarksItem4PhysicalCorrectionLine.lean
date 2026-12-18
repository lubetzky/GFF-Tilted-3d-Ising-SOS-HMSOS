-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4Centre
import Mathlib.Tactic

/-! # Realize one correction amplitude in the item-4 Banach coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The correction line moves only the old-unit covariance coordinates,
using one common complex amplitude and paying each relative activity. -/
@[expose] noncomputable def Item4EndpointCoordinates.physicalCovarianceLine
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (J : ℕ) (η : ℕ → ℝ) :
    ℂ →L[ℂ] Item4EndpointCoordinates p Q J :=
  ContinuousLinearMap.toSpanSingleton ℂ (0, (fun k => (η k.val : ℂ), 0))

/-- On the correction line, the endpoint and history stay fixed, and
every shell sees exactly the same amplitude in the old-unit pairing. -/
theorem Item4Pencil.action_physicalCovarianceLine_at_endpoint
    {D : KernelChart} {Q : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (x₀ : Item4EndpointCoordinates D.p Q J) (c : ℂ)
    (h₀ : x₀.2 = 0) (hη : ∀ k ≤ J, 0 < P.relativeActivity k) :
    let v := Item4EndpointCoordinates.physicalCovarianceLine D.p Q J P.relativeActivity
    let y : Item4Coordinates J := ((0, fun _ => c), 0)
    P.action (x₀ + v c) =
      D.item4Action (P.V.add (x₀.endpoint.smul (P.activity : ℂ))) (JetKernel.zero D.p)
        P.history P.covarianceDirection J y    := by
  intro v y
  let x := x₀ + v c
  let a := x.pencil P.activity P.relativeActivity P.ratio
  have hvc : v c = (0, (fun k => c * (P.relativeActivity k.val : ℂ), 0)) := by
    change c • ((0, (fun k : Fin (J + 1) => (P.relativeActivity k.val : ℂ), 0)) :
      Item4EndpointCoordinates D.p Q J) = _
    simp only [Prod.smul_mk, smul_zero, Pi.smul_def, smul_eq_mul]
  have hx : x = (x₀.1, (fun k => c * (P.relativeActivity k.val : ℂ), 0)) := by
    rw [show x = x₀ + v c from rfl, hvc]
    change (x₀.1 + 0, x₀.2 + (fun k => c * (P.relativeActivity k.val : ℂ), 0)) = _
    rw [add_zero]
    rw [h₀, zero_add]
  have hEnd : x.endpoint = x₀.endpoint := by
    rw [hx]
    rfl
  have ha : a.history = 0 := by
    funext k
    cases k with
    | zero =>
      simp [a, hx, Item4EndpointCoordinates.pencil, Item4Coordinates.history]
    | succ k =>
      simp [a, hx, Item4EndpointCoordinates.pencil, Item4Coordinates.history]
  have hy : y.history = 0 := by
    funext k
    cases k with
    | zero => rfl
    | succ k => simp [y, Item4Coordinates.history]
  have hCov : a.1.covariance = y.1.covariance := by
    funext k
    unfold PrimitivePencilCoordinates.covariance
    split_ifs with hk
    · change x.2.1 ⟨k, hk⟩ / (P.relativeActivity k : ℂ) = c
      rw [hx]
      exact mul_div_cancel_right₀ c (Complex.ofReal_ne_zero.mpr (hη k (Nat.le_of_lt_succ hk)).ne')
    · rfl
  have hV : P.V.add ((x.endpoint.smul (P.activity : ℂ)).smul a.1.1) =
      (P.V.add (x₀.endpoint.smul (P.activity : ℂ))).add ((JetKernel.zero D.p).smul y.1.1) := by
    rw [hEnd]
    apply JetKernel.ext_value
    funext n α u
    change P.V.value n α u + 1 * ((P.activity : ℂ) * x₀.endpoint.value n α u) =
      (P.V.value n α u + (P.activity : ℂ) * x₀.endpoint.value n α u) + 0 * 0
    rw [one_mul, zero_mul, add_zero]
  change D.item4Action P.V (x.endpoint.smul (P.activity : ℂ)) P.history P.covarianceDirection J a = _
  simp only [KernelChart.item4Action, ha, hy, add_zero, hCov, hV]

/-- The covariance correction with its endpoint at the pencil centre. -/
theorem Item4Pencil.action_physicalCovarianceLine
    {D : KernelChart} {Q : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (c : ℂ)
    (hη : ∀ k ≤ J, 0 < P.relativeActivity k) :
    let v := Item4EndpointCoordinates.physicalCovarianceLine D.p Q J P.relativeActivity
    let y : Item4Coordinates J := ((0, fun _ => c), 0)
    P.action (v c) = D.item4Action P.V (JetKernel.zero D.p) P.history P.covarianceDirection J y
 := by
  intro v y
  have h := P.action_physicalCovarianceLine_at_endpoint (0 : Item4EndpointCoordinates D.p Q J)
    c rfl hη
  have hEnd : P.V.add ((0 : Item4EndpointCoordinates D.p Q J).endpoint.smul (P.activity : ℂ)) = P.V := by
    apply JetKernel.ext_value
    funext n α u
    change P.V.value n α u + (P.activity : ℂ) *
      (wickJoinedReweight (JetKernel.zero D.p) (-Q.κ) Q.s).value n α u = P.V.value n α u
    simp only [wickJoinedReweight, JetKernel.zero, mul_zero, add_zero]
  simpa only [v, y, zero_add, hEnd] using h

end TiltedIsing.Impl.RG.Packet3
