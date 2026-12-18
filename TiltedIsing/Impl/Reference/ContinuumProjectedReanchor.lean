-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumPinnedPair
public import TiltedIsing.Impl.RG.ReferencePlanarTreeIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Tactic

/-! # Reanchoring a surviving source occurrence before subtraction -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Move the ordinary block translations by a common displacement.
The source root stays pinned. The pinned Haar measure is preserved
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem referencePlanar_pinnedPi_translateOffRoot {n : ℕ} (root : Fin n)
    (a : ℝ × ℝ) :
    MeasurePreserving (fun y : Fin n → ℝ × ℝ => fun k => y k - if k = root then 0 else a)
      (referencePlanar_pinnedPi root) (referencePlanar_pinnedPi root) := by
  classical
  have (k : Fin n) : SigmaFinite (if k = root then Measure.dirac (0 : ℝ × ℝ) else volume) := by
    split_ifs <;> infer_instance
  unfold referencePlanar_pinnedPi
  refine measurePreserving_pi (α := fun _ : Fin n => ℝ × ℝ) (β := fun _ : Fin n => ℝ × ℝ)
    _ _ (f := fun k y => y - if k = root then 0 else a) ?_
  intro k
  by_cases hk : k = root
  · simp only [hk, ite_true, sub_zero]
    exact MeasurePreserving.id _
  · simp only [hk, ite_false]
    exact measurePreserving_sub_right volume a

/-- Changing the origin of the pinned block and translating all the
other Haar variables gives the same signed coefficient in retained
relative positions. With one source leg surviving, taking `a` to be
its displacement puts that leg at the same relative position as in
the contact history (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem pinnedHistoryPushforward_reanchor {X : Type*} [MeasurableSpace X]
    {n : ℕ} {J : Fin n → Type*} {O : Type*} [Fintype O]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (root : Fin n)
    (v : X → ∀ i, J i → ℝ × ℝ) (hv : ∀ k h, Measurable (fun x => v x k h))
    (out : O → Σ i, J i) (anchor : O)
    (F : ((Σ i, J i) → ℝ × ℝ) → ℂ)
    (htrans : ∀ (x : (Σ i, J i) → ℝ × ℝ) (a : ℝ × ℝ),
      F (fun k => x k - a) = F x)
    (a : ℝ × ℝ) :
    let Y := Fin n → ℝ × ℝ
    let p (b : ℝ × ℝ) (y : X × Y) (k : Σ i, J i) :=
      v y.1 k.1 k.2 - (if k.1 = root then b else 0) + y.2 k.1
    let keep (b : ℝ × ℝ) (y : X × Y) (o : O) := p b y (out o) - p b y (out anchor)
    let D (b : ℝ × ℝ) (y : X × Y) := F (p b y)
    let m := referencePlanar_pinnedPi root
    Measurable (D a) → Measurable (D 0) →
    Integrable (D a) (μ.variation.prod m) → Integrable (D 0) (μ.variation.prod m) →
    pinnedHistoryPushforward μ m (D a) (keep a) =
      pinnedHistoryPushforward μ m (D 0) (keep 0) := by
  classical
  intro Y p keep D m hDa hD₀ hDia hDi₀
  let σ (y : Y) : Y := fun k => y k - if k = root then 0 else a
  let e : Y ≃ᵐ Y := MeasurableEquiv.addRight
    (fun k => -(if k = root then 0 else a : ℝ × ℝ))
  have he : (e : Y → Y) = σ := by
    funext y k
    rw [show (e : Y → Y) = fun y => y + (fun k => -(if k = root then 0 else a)) from
      MeasurableEquiv.coe_addRight _]
    change y k + -(if k = root then 0 else a) = y k - (if k = root then 0 else a)
    rw [sub_eq_add_neg]
  have hσ : MeasurePreserving σ m m := referencePlanar_pinnedPi_translateOffRoot root a
  have (k : Fin n) : SigmaFinite (if k = root then Measure.dirac (0 : ℝ × ℝ) else volume) := by
    split_ifs <;> infer_instance
  have : SigmaFinite m := by unfold m referencePlanar_pinnedPi; infer_instance
  have hpMeas (b : ℝ × ℝ) (k : Σ i, J i) : Measurable (fun y : X × Y => p b y k) :=
    (((hv k.1 k.2).comp measurable_fst).sub_const _).add
      ((measurable_pi_apply k.1).comp measurable_snd)
  have hkeep (b : ℝ × ℝ) : Measurable (keep b) :=
    Measurable.of_eval fun o => (hpMeas b (out o)).sub (hpMeas b (out anchor))
  have hp (x : X) (y : Y) : p a (x, σ y) = fun k => p 0 (x,y) k - a := by
    funext k
    by_cases hk : k.1 = root <;> simp [p, σ, hk] <;> abel
  have hD' (x : X) (y : Y) : D a (x, σ y) = D 0 (x,y) := by
    simp only [D, hp, htrans]
  have hk' (x : X) (y : Y) : keep a (x, σ y) = keep 0 (x,y) := by
    funext o
    unfold keep
    rw [hp]
    exact sub_sub_sub_cancel_right _ _ _
  have hpair (T : (O → ℝ × ℝ) → ℂ) (hT : Measurable T) (hBound : ∀ x, ‖T x‖ ≤ 1) :
      (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; pinnedHistoryPushforward μ m (D a) (keep a)]) =
        ∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; pinnedHistoryPushforward μ m (D 0) (keep 0)] := by
    rw [(pinnedHistoryPushforward_spec μ m _ hDa hDia _ (hkeep a)).2.2 T hT 1 hBound,
      (pinnedHistoryPushforward_spec μ m _ hD₀ hDi₀ _ (hkeep 0)).2.2 T hT 1 hBound]
    apply congrArg (fun G : X → ℂ => ∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; μ])
    funext x
    have hm : MeasurePreserving e m m := he.symm ▸ hσ
    rw [← hm.integral_comp' (fun y => T (keep a (x,y)) * D a (x,y))]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change T (keep a (x, e y)) * D a (x, e y) = T (keep 0 (x, y)) * D 0 (x, y)
      rw [he, hD', hk']
  have := (pinnedHistoryPushforward_spec μ m _ hDa hDia _ (hkeep a)).1
  have := (pinnedHistoryPushforward_spec μ m _ hD₀ hDi₀ _ (hkeep 0)).1
  ext E hE : 1
  let T : (O → ℝ × ℝ) → ℂ := E.indicator (fun _ => 1)
  have hT : Measurable T := measurable_const.indicator hE
  have hBound (x : O → ℝ × ℝ) : ‖T x‖ ≤ 1 := by
    by_cases hx : x ∈ E <;> simp [T, hx]
  have h := hpair T hT hBound
  simp only [T, VectorMeasure.integral_indicator_const _ hE] at h
  simpa only [ContinuousLinearMap.mul_apply', one_mul] using h

end TiltedIsing.Impl.Reference.Packet7R1
