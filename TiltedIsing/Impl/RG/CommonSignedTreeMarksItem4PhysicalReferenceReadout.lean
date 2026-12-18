-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalReference
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic

/-! # The reference scalar on the prescribed physical history carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric Weak51
open scoped Set.Notation

/-- Evaluate the packet reference scalar at the quartic and incoming ratio
components of the prescribed prefix used by the Taylor action. -/
@[expose] noncomputable def item4PhysicalReferenceReadout
    (A : AdaptedInfraredCutoffData) (J : ℕ) (x : Item4PhysicalHistory J) : ℂ :=
  physicalT2ReferenceScalar A J
    (fun i => (item4PhysicalHistory x i.val).1.2.2)
    (fun i => (item4PhysicalHistory x i.val).2)

/-- Coordinate bounds for the outgoing scalar on a prescribed prefix.
The quartic and ratio marks keep their `7/8` decay before substitution. -/
@[expose] def Item4PrescribedReferenceMarks (A : AdaptedInfraredCutoffData) {J : ℕ}
    (x : Item4PhysicalHistory J) (e Cq Cz : ℝ) : Prop :=
  let f (v : (Fin (J + 1) → ℂ) × (Fin (J + 1) → ℂ)) := physicalT2ReferenceScalar A J v.1 v.2
  let v : (Fin (J + 1) → ℂ) × (Fin (J + 1) → ℂ) :=
    (fun k => (item4PhysicalHistory x k.val).1.2.2, fun k => (item4PhysicalHistory x k.val).2)
  ∀ k : Fin (J + 1),
    ‖fderiv ℂ f v (Pi.single k 1, 0)‖ ≤ Cq * e * jetFlowDecay ^ (J - k.val) ∧
    ‖fderiv ℂ f v (0, Pi.single k 1)‖ ≤ Cz * e^2 * jetFlowDecay ^ (J - k.val)

/-- The feedback uses an earlier ratio, so the weighted geometric sum
includes the factor for a one-shell delay. -/
theorem physicalItem4_referenceFeedbackReserve (Cz : ℝ) (hCz : 0 < Cz) :
    let a := jetFlowDecay
    let b := (2 : ℝ) ^ (-(3 / 4 : ℝ))
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      (Cz * e ^ 2) * (1 - a / b)⁻¹ / b < 1 / 2 := by
  intro a b
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hab : a < b := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  let G := (1 - a / b)⁻¹
  have hG : 0 < G := inv_pos.mpr (sub_pos.mpr ((div_lt_one hb).mpr hab))
  let e₀ := min 1 (b / (4 * Cz * G))
  refine ⟨e₀, lt_min one_pos (div_pos hb (by positivity)), ?_⟩
  intro e he h
  have h₁ : e ≤ 1 := h.trans (min_le_left _ _)
  have h₂ := (le_div_iff₀ (show 0 < 4 * Cz * G by positivity)).mp
    (h.trans (min_le_right _ _))
  have hsq : e ^ 2 ≤ e := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr h₁)]
  change Cz * e ^ 2 * G / b < 1 / 2
  apply (div_lt_iff₀ hb).mpr
  calc
    Cz * e ^ 2 * G ≤ Cz * e * G := by gcongr
    _ = e * (4 * Cz * G) / 4 := by ring
    _ ≤ b / 4 := by linarith only [h₂]
    _ < 1 / 2 * b := by linarith only [hb]

/-- The outgoing reference scalar and both coordinate bounds on the same
prescribed-history ball. Its divisor is guarded by the quartic endpoint bound. -/
theorem physicalItem4_reference_readout_on_physicalBall
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S e₀ η K Cq Cz : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < η ∧ 0 < K ∧ 0 < Cq ∧ 0 < Cz ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (e : ℝ),
          0 < e → e ≤ e₀ → ∀ J,
            let A := movingNativeChart (P.O i y)
            let f := item4PhysicalReferenceReadout A J
            ∀ x ∈ ball (0 : Item4PhysicalHistory J) (min (4 * e) η),
              HasFDerivAt f (fderiv ℂ f x) x ∧ ‖f x‖ ≤ K * e^2 ∧ 1 + f x ≠ 0 ∧
              Item4PrescribedReferenceMarks A x e Cq Cz
    := by
  obtain ⟨S, e₀, η, K, Cq, Cz, hS, he₀, hη, hK, hCq, hCz, hRef⟩ :=
    physicalItem4_referenceMarks_on_member support hsupport
  refine ⟨S, e₀, η, K, Cq, Cz, hS, he₀, hη, hK, hCq, hCz, ?_⟩
  intro W s b P hs i y e he he' J A f x hx
  let L (x : Item4PhysicalHistory J) : (Fin (J + 1) → ℂ) × (Fin (J + 1) → ℂ) :=
    (fun k => (item4PhysicalHistory x k.val).1.2.2, fun k => (item4PhysicalHistory x k.val).2)
  have hCoord (l : Fin J) : Differentiable ℂ (fun x : Item4PhysicalHistory J => x.2 l) :=
    (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin J => JetFlowLocalVector × ℂ) l).comp
      differentiable_snd
  have hL : Differentiable ℂ L := by
    apply Differentiable.prodMk
    · apply differentiable_pi.mpr
      intro k
      refine Fin.cases ?_ (fun l => ?_) k
      · change Differentiable ℂ (fun x : Item4PhysicalHistory J => x.1)
        exact differentiable_fst
      · have hk : l.val < J := l.isLt
        simp only [item4PhysicalHistory, Item4Coordinates.history, Fin.val_succ, dite_eq_left hk]
        exact (hCoord l).fst.snd.snd
    · apply differentiable_pi.mpr
      intro k
      refine Fin.cases ?_ (fun l => ?_) k
      · change Differentiable ℂ (fun _ : Item4PhysicalHistory J => (0 : ℂ))
        exact differentiable_const _
      · have hk : l.val < J := l.isLt
        simp only [item4PhysicalHistory, Item4Coordinates.history, Fin.val_succ, dite_eq_left hk]
        exact (hCoord l).snd
  have hNorm : ‖(L x).1‖ ≤ ‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro k
    exact (norm_snd_le _).trans ((norm_snd_le _).trans ((norm_fst_le _).trans
      (item4PhysicalHistory_norm_le x k.val)))
  have hRatio := item4Physical_ratioPrefix_norm_le x J
  have hx' := mem_ball_zero_iff.mp hx
  have hLx : L x ∈ ball (0 : Fin (J + 1) → ℂ) (4 * e) ×ˢ ball (0 : Fin (J + 1) → ℂ) η :=
    ⟨mem_ball_zero_iff.mpr (hNorm.trans_lt (hx'.trans_le (min_le_left _ _))),
      mem_ball_zero_iff.mpr (hRatio.trans_lt (hx'.trans_le (min_le_right _ _)))⟩
  obtain ⟨hAna, hBound⟩ := hRef W s b P hs i y e he he' J
  have hF := (hAna (L x) hLx).differentiableAt.comp x hL.differentiableAt
  refine ⟨hF.hasFDerivAt, (hBound (L x) hLx).1, (hBound (L x) hLx).2.1, (hBound (L x) hLx).2.2⟩

end TiltedIsing.Impl.RG.Packet3
