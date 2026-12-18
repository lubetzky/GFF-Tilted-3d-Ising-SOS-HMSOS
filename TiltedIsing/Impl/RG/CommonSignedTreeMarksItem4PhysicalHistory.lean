-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4
import Mathlib.Tactic

/-! # Physical prefixes in the independent item-4 coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The physical prefix varies the zero-shell quartic subtraction and
all local components and incoming ratios at positive shells. -/
abbrev Item4PhysicalHistory (J : ℕ) :=
  ℂ × (Fin J → JetFlowLocalVector × ℂ)

/-- Interpret the finite physical history with initial ratio zero and
zero extension beyond the observation shell. -/
@[expose] def item4PhysicalHistory {J : ℕ} (x : Item4PhysicalHistory J) :
    ℕ → JetFlowLocalVector × ℂ :=
  Item4Coordinates.history ((0, 0), (x, 0))

/-- Scale one physical tangent to the independent coordinates. Its
covariance entries all use the common pencil amplitude. -/
@[expose] noncomputable def item4PhysicalPrefixDirection
    {p : Fin 2 → ℝ × ℝ} {Q : JetKernelTreeNormParameters} {J : ℕ}
    (v : Item4PhysicalHistory J) (ε : ℝ) (η : ℕ → ℝ) : Item4EndpointCoordinates p Q J :=
  (0, (fun k => (η k.val : ℂ), ((ε : ℂ)⁻¹ • v, 0)))

/-- Translating the physical history commutes with the finite embedding. -/
theorem item4PhysicalHistory_affine {J : ℕ} (x v : Item4PhysicalHistory J) (t : ℂ) :
    item4PhysicalHistory (x + t • v) =
      item4PhysicalHistory x + t • item4PhysicalHistory v := by
  funext k
  cases k with
  | zero => simp [item4PhysicalHistory, Item4Coordinates.history]
  | succ k =>
    by_cases hk : k < J <;> simp [item4PhysicalHistory, Item4Coordinates.history, hk]

/-- The coordinate direction reproduces the physical history
displacement and the common old-unit covariance amplitude. -/
theorem item4Physical_prefixDirection_eq
    {p : Fin 2 → ℝ × ℝ} {Q : JetKernelTreeNormParameters} {J : ℕ}
    (v : Item4PhysicalHistory J) (ε : ℝ) (η : ℕ → ℝ) (zRef t : ℂ)
    (hε : 0 < ε) (hη : ∀ k ≤ J, 0 < η k)
    (y : Item4EndpointCoordinates p Q J) (hy : y.2 = 0) :
    let x := y + t • item4PhysicalPrefixDirection (p := p) (Q := Q) v ε η
    let a := x.pencil ε η zRef
    x.endpoint = y.endpoint ∧
      a.history = item4PhysicalHistory (t • v) ∧
      ∀ k ≤ J, a.1.covariance k = t
    := by
  intro x a
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hx : x = (y.1, (fun k => t * (η k.val : ℂ), (t • ((ε : ℂ)⁻¹ • v), 0))) := by
    change y + t • item4PhysicalPrefixDirection v ε η = _
    rw [show y = (y.1, y.2) from rfl, hy]
    simp only [item4PhysicalPrefixDirection, Prod.smul_mk, smul_zero, Pi.smul_def, smul_eq_mul,
      Prod.mk_add_mk, zero_add, add_zero, mul_zero]
  refine ⟨by rw [hx]; rfl, ?_, ?_⟩
  · have hScale : (ε : ℂ) • (t • ((ε : ℂ)⁻¹ • v)) = t • v := by
      have he : (ε : ℂ) • ((ε : ℂ)⁻¹ • v) = v := by
        rw [smul_smul, mul_inv_cancel₀ hεc, one_smul]
      rw [smul_comm (ε : ℂ) t, he]
    have hHist : a.2 = (t • v, 0) := by
      change (x.pencil ε η zRef).2 = _
      rw [hx]
      change ((ε : ℂ) • (t • ((ε : ℂ)⁻¹ • v)), (1 + zRef) * 0) = _
      rw [hScale, mul_zero]
    funext k
    cases k with
    | zero =>
      simp only [Item4Coordinates.history, item4PhysicalHistory]
      rw [show a.2.1.1 = (t • v).1 from congrArg (fun p => p.1.1) hHist]
    | succ k =>
      simp only [Item4Coordinates.history, item4PhysicalHistory]
      rw [show a.2.1.2 = (t • v).2 from congrArg (fun p => p.1.2) hHist]
  · intro k hk
    simp only [PrimitivePencilCoordinates.covariance, dite_eq_left (Nat.lt_succ_of_le hk)]
    change x.2.1 ⟨k, Nat.lt_succ_of_le hk⟩ / (η k : ℂ) = t
    rw [hx]
    exact mul_div_cancel_right₀ t (Complex.ofReal_ne_zero.mpr (hη k hk).ne')

/-- Every prescribed local and ratio obeys the norm of the same physical
prefix, including the zero extension. -/
theorem item4PhysicalHistory_norm_le {J : ℕ} (x : Item4PhysicalHistory J) (k : ℕ) :
    ‖item4PhysicalHistory x k‖ ≤ ‖x‖ := by
  cases k with
  | zero =>
    change max (max ‖(0 : Fin 2 → ℂ)‖ (max ‖(0 : Fin 2 → Fin 2 → ℂ)‖ ‖x.1‖)) ‖(0 : ℂ)‖ ≤ ‖x‖
    simp only [norm_zero, max_eq_right (norm_nonneg x.1), max_eq_left (norm_nonneg x.1)]
    exact norm_fst_le x
  | succ k =>
    by_cases hk : k < J
    · simpa only [item4PhysicalHistory, Item4Coordinates.history, dite_eq_left hk] using
        (norm_le_pi_norm x.2 ⟨k, hk⟩).trans (norm_snd_le x)
    · simp only [item4PhysicalHistory, Item4Coordinates.history, dite_eq_right hk, norm_zero]
      exact norm_nonneg _

/-- The ratios of every shell restriction satisfy the physical prefix norm. -/
theorem item4Physical_ratioPrefix_norm_le {J : ℕ} (x : Item4PhysicalHistory J) (k : ℕ) :
    ‖fun i : Fin (k + 1) => (item4PhysicalHistory x i.val).2‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (norm_snd_le _).trans (item4PhysicalHistory_norm_le x i.val)

/-- Read the tangent action at the encoded endpoint without
moving the endpoint along the history direction. -/
theorem Item4Pencil.action_physicalPrefixDirection
    {D : KernelChart} {Q : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (y : Item4EndpointCoordinates D.p Q J) (hy : y.2 = 0)
    (v : Item4PhysicalHistory J) (t : ℂ) (hε : 0 < P.activity)
    (hη : ∀ k ≤ J, 0 < P.relativeActivity k) :
    let d := item4PhysicalPrefixDirection (p := D.p) (Q := Q) v P.activity P.relativeActivity
    let x := y + t • d
    P.action x =
      D.item4Action (P.V.add (y.endpoint.smul (P.activity : ℂ))) (JetKernel.zero D.p)
        P.history P.covarianceDirection J (x.pencil P.activity P.relativeActivity P.ratio) := by
  intro d x
  have h := (item4Physical_prefixDirection_eq v P.activity P.relativeActivity P.ratio t hε hη y hy).1
  let a := x.pencil P.activity P.relativeActivity P.ratio
  have he : P.V.add ((x.endpoint.smul (P.activity : ℂ)).smul a.1.1) =
      (P.V.add (y.endpoint.smul (P.activity : ℂ))).add ((JetKernel.zero D.p).smul a.1.1) := by
    rw [show x.endpoint = y.endpoint from h]
    apply JetKernel.ext_value
    funext n α z
    have ha : a.1.1 = 1 := rfl
    simp only [JetKernel.add, JetKernel.smul, JetKernel.zero, ha, one_mul, mul_zero, add_zero]
  change D.item4Action P.V (x.endpoint.smul (P.activity : ℂ)) P.history P.covarianceDirection J a = _
  simp only [KernelChart.item4Action, he, a]

end TiltedIsing.Impl.RG.Packet3
