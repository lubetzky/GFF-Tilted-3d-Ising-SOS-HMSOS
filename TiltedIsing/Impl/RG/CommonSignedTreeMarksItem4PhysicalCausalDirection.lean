-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4EndpointLinear
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalHistory
import Mathlib.Tactic

/-! # Endpoint variation in the contact pencil -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open ContinuousLinearMap

/-- Project a generated prefix or its tangent into the finite history
coordinates used by the item-4 pencil. The initial quartic is the beta
subtraction coordinate and the positive-shell entries are retained in full. -/
@[expose] noncomputable def item4PhysicalHistoryFromPrefix (J : ℕ) :
    Hist J →L[ℂ] Item4PhysicalHistory J :=
  (snd ℂ (Fin 2 → Fin 2 → ℂ) ℂ ∘L
    snd ℂ (Fin 2 → ℂ) ((Fin 2 → Fin 2 → ℂ) × ℂ) ∘L
    fst ℂ JetFlowLocalVector ℂ ∘L proj 0).prod
    (pi fun i : Fin J => proj i.succ)

/-- The positive-shell coordinates are the actual entries at the same
physical shell, for both the value and the triangular tangent. -/
theorem item4PhysicalHistoryFromPrefix_apply_pos {J : ℕ}
    (h : Hist J) (i : Fin J) :
    item4PhysicalHistory (item4PhysicalHistoryFromPrefix J h) (i.val + 1) = h i.succ := by
  simpa only [item4PhysicalHistory, Item4Coordinates.history, dite_eq_left i.isLt] using
    (show (item4PhysicalHistoryFromPrefix J h).2 i = h i.succ from rfl)

/-- The linear coordinate map preserves the initial quartic used for the
incoming beta subtraction. -/
theorem item4PhysicalHistoryFromPrefix_quartic_zero {J : ℕ} (h : Hist J) :
    (item4PhysicalHistory (item4PhysicalHistoryFromPrefix J h) 0).1.2.2 = (h 0).1.2.2 := rfl

/-- The independent endpoint direction and the physical history tangent
are inserted in separate slots of the same affine pencil. -/
@[expose] noncomputable def item4PhysicalJointDirection
    {p : Fin 2 → ℝ × ℝ} {Q : JetKernelTreeNormParameters} {J : ℕ}
    (K : JetKernelFiniteInputSpace p Q) (v : Item4PhysicalHistory J)
    (ε : ℝ) (η : ℕ → ℝ) : Item4EndpointCoordinates p Q J :=
  ((ε : ℂ)⁻¹ • K, (item4PhysicalPrefixDirection (p := p) (Q := Q) v ε η).2)

/-- An affine perturbation of the endpoint survives the chart scaling
with its physical coefficient, independently of the history motion. -/
theorem item4Physical_jointDirection_endpoint
    {p : Fin 2 → ℝ × ℝ} {Q : JetKernelTreeNormParameters} {J : ℕ}
    (y : Item4EndpointCoordinates p Q J) (K : JetKernelFiniteInputSpace p Q)
    (v : Item4PhysicalHistory J) (ε : ℝ) (η : ℕ → ℝ) (t : ℂ)
    (hε : 0 < ε) :
    let d := item4PhysicalJointDirection K v ε η
    let K₀ := Item4EndpointCoordinates.endpoint (p := p) (Qin := Q) (J := J) (K, 0)
    ((y + t • d).endpoint.smul (ε : ℂ)) = (y.endpoint.smul (ε : ℂ)).add (K₀.smul t) := by
  intro d K₀
  apply JetKernel.ext_value
  funext n a x
  let w : ℂ := ↑(Real.exp (-Q.κ * wickSpatialLength (wickSpatialSites Q.s x)) /
    jetPositionWeight (-Q.κ) Q.s x)
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  change (ε : ℂ) * (w * (y.1.val.value n a x + t * ((ε : ℂ)⁻¹ * K.val.value n a x))) =
    (ε : ℂ) * (w * y.1.val.value n a x) + t * (w * K.val.value n a x)
  field_simp

/-- The rebased pencil uses the direct endpoint direction at shell zero
and the history and covariance directions in their corresponding slots. -/
theorem Item4Pencil.action_physicalJointDirection
    {D : KernelChart} {Q : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (y : Item4EndpointCoordinates D.p Q J) (hy : y.2 = 0)
    (K : JetKernelFiniteInputSpace D.p Q) (v : Item4PhysicalHistory J) (t : ℂ)
    (hε : 0 < P.activity) (hη : ∀ k ≤ J, 0 < P.relativeActivity k) :
    let K₀ := Item4EndpointCoordinates.endpoint (p := D.p) (Qin := Q) (J := J) (K, 0)
    let d := item4PhysicalJointDirection K v P.activity P.relativeActivity
    let x := y + t • d
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let b : Item4Coordinates J := ((t, a.1.2), a.2)
    b.history = item4PhysicalHistory (t • v) ∧
      (∀ k ≤ J, b.1.covariance k = t) ∧
      P.action x =
        D.item4Action (P.V.add (y.endpoint.smul (P.activity : ℂ))) K₀
          P.history P.covarianceDirection J b := by
  intro K₀ d x a b
  let y' : Item4EndpointCoordinates D.p Q J := (y.1 + t • ((P.activity : ℂ)⁻¹ • K), y.2)
  let d₀ := item4PhysicalPrefixDirection (p := D.p) (Q := Q) v P.activity P.relativeActivity
  have hx : x = y' + t • d₀ := by
    apply Prod.ext
    · change y.1 + t • ((P.activity : ℂ)⁻¹ • K) = (y.1 + t • ((P.activity : ℂ)⁻¹ • K)) + t • 0
      simp
    · rfl
  have ha := item4Physical_prefixDirection_eq v P.activity P.relativeActivity P.ratio t
    hε hη y' hy
  have hb : b.history = a.history := by
    funext k
    cases k <;> rfl
  have hc : b.1.covariance = a.1.covariance := by
    funext k
    simp only [PrimitivePencilCoordinates.covariance]
    rfl
  have he := item4Physical_jointDirection_endpoint y K v P.activity P.relativeActivity t hε
  refine ⟨?_, ?_, ?_⟩
  · rw [hb]
    simpa only [a, hx] using ha.2.1
  · rw [hc]
    simpa only [a, hx] using ha.2.2
  · change D.item4Action P.V (x.endpoint.smul (P.activity : ℂ))
      P.history P.covarianceDirection J a = _
    have hK : P.V.add ((x.endpoint.smul (P.activity : ℂ)).smul a.1.1) =
        (P.V.add (y.endpoint.smul (P.activity : ℂ))).add (K₀.smul b.1.1) := by
      rw [show a.1.1 = 1 from rfl, show b.1.1 = t from rfl]
      rw [show x.endpoint.smul (P.activity : ℂ) = (y.endpoint.smul (P.activity : ℂ)).add (K₀.smul t) from he]
      apply JetKernel.ext_value
      funext n a x
      simp only [JetKernel.add, JetKernel.smul, one_mul, add_assoc]
    simp only [KernelChart.item4Action, hK, hb, hc]

end TiltedIsing.Impl.RG.Packet3
