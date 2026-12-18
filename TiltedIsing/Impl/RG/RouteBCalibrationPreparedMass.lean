-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceRowEnvelope
public import TiltedIsing.Impl.RG.RouteBProjectedPairSmearing

/-! # Absolute smearing at arbitrary positive source order -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 MeasureTheory
open scoped BigOperators ENNReal

/-- At the origin pin the prepared predecessor envelope controls the
absolute mass over the remaining source anchors and all field positions. -/
theorem packet9RouteB_origin_mass_of_preparedEnvelope
    {m : ℕ} (U : SourceWord → Raw) (c : Fin (m + 1) → Fin 3) {κ b s : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s) {L : ENNReal} (hL : L < ⊤)
    (hEnv : Env (fun u (r : Item5RelativeSourceSlot m) =>
      let v := r.atAnchor u
      r.weight κ b s s u * ‖U v.word v.degree v.legs v.positions‖ₑ) L)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    Summable (fun q : (Fin m → Pt) × (Fin (n + 2) → Pt) =>
      ‖U (List.ofFn (fun i => (((@Fin.cons m (fun _ => Pt)) (0 : Pt) q.1) i, c i))) (n + 2) a q.2‖) := by
  let e (v : Fin m → Pt) : Item5PinnedSources m 0 :=
    ⟨fun i => (((@Fin.cons m (fun _ => Pt)) (0 : Pt) v) i, c i), rfl⟩
  let f (q : (Fin m → Pt) × (Fin (n + 2) → Pt)) : Item5RelativeSourceSlot m := ⟨n, (q.2, e q.1), a⟩
  have hf : Function.Injective f := by
    intro q r h
    have hargs := (Sigma.mk.inj h).2.eq
    have hz : q.1 = r.1 := funext fun i =>
      congrArg (fun v => (v.1.2.val i.succ).1) hargs
    have hx := congrArg (fun v => v.1.1) hargs
    exact Prod.ext hz hx
  let C : ℝ := b ^ (n + 2) / (n + 2).factorial *
    s ^ (-engineeringDimension (n + 2) (m + 1)) * s ^ jetWordOrder a
  have hC : 0 < C := by dsimp [C]; positivity
  let row (r : Item5RelativeSourceSlot m) : ENNReal :=
    r.weight κ b s s 0 *
      ‖U (r.atAnchor 0).word (r.atAnchor 0).degree (r.atAnchor 0).legs (r.atAnchor 0).positions‖ₑ
  have hSum : Summable (fun r => (row r).toReal) :=
    ENNReal.summable_toReal ((hEnv.tsum_le 0).trans_lt hL).ne
  apply (summable_mul_left_iff hC.ne').mp
  refine (hSum.comp_injective hf).of_nonneg_of_le
    (fun q => mul_nonneg hC.le (norm_nonneg (U _ _ _ _))) ?_
  intro q
  have hShift : item5TranslateSourcePlacement (n + 2) m 0 0 (q.2, e q.1) =
      (q.2, e q.1) := by
    apply Prod.ext
    · funext j
      change q.2 j + (0 - 0) = q.2 j
      simp
    · apply Subtype.ext
      funext j
      change item5SourceAt (anchor ((e q.1).val j) + (0 - 0)) ((e q.1).val j).2 = _
      rw [sub_self, add_zero, item5SourceAt_reconstruct]
  have hw : 1 ≤ Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (Fin.append q.2 (anchor ∘ (e q.1).val)))) :=
    Real.one_le_exp (mul_nonneg hκ ((Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)))
  have hw₀ : 0 ≤ C * Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (Fin.append q.2 (anchor ∘ (e q.1).val)))) :=
    mul_nonneg hC.le (Real.exp_pos _).le
  simp only [Function.comp_apply, row, Item5RelativeSourceSlot.weight,
    Item5RelativeSourceSlot.atAnchor, f, hShift, e, ENNReal.toReal_mul, toReal_enorm]
  change C * _ ≤ (ENNReal.ofReal (C * Real.exp (κ * wickSpatialLength
    (wickSpatialSites s (Fin.append q.2 (anchor ∘ (e q.1).val)))))).toReal * _
  rw [ENNReal.toReal_ofReal hw₀]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hw) (norm_nonneg _)

/-- The first profile pays for the common source and field translation.
Every other source slot stays independently labelled in the relative sum. -/
theorem packet9RouteB_profile_positionMass_of_relative
    {p : Fin 2 → ℝ × ℝ} {U : SourceWord → Raw} (hCov : PhysicalT2SourceCovariant p U)
    {m n : ℕ} (c : Fin (m + 1) → Fin 3) (a : Fin n → JetLeg)
    (A : Fin (m + 1) → Pt → ℂ) (hA : Summable (fun x => ‖A 0 x‖))
    {M : Fin m → ℝ} (hM : ∀ i, 0 ≤ M i) (hBound : ∀ i x, ‖A i.succ x‖ ≤ M i)
    (hOrigin : Summable (fun q : (Fin m → Pt) × (Fin n → Pt) =>
      ‖U (List.ofFn (fun i => (((@Fin.cons m (fun _ => Pt)) (0 : Pt) q.1) i, c i))) n a q.2‖)) :
    Summable (fun q : (Fin (m + 1) → Pt) × (Fin n → Pt) =>
      ‖(∏ i, A i (q.1 i)) * U (List.ofFn (fun i => (q.1 i, c i))) n a q.2‖) := by
  let C := ∏ i, M i
  have hC : 0 ≤ C := Finset.prod_nonneg fun i _ => hM i
  let shift (u : Pt) : (Fin m → Pt) × (Fin n → Pt) :=
    (fun _ => u, fun _ => selectedPatchFourierCoord u)
  let row (q : (Fin m → Pt) × (Fin n → Pt)) :=
    ‖U (List.ofFn (fun i => (((@Fin.cons m (fun _ => Pt)) (0 : Pt) q.1) i, c i))) n a q.2‖
  have hJoint := packet8RouteB_joint_translated_majorant shift (fun u => ‖A 0 u‖ * C) row
    (fun _ => mul_nonneg (norm_nonneg _) hC) (fun _ => norm_nonneg _) (hA.mul_right C) hOrigin
  let pack (q : (Fin (m + 1) → Pt) × (Fin n → Pt)) :=
    (q.1 0, (fun i : Fin m => q.1 i.succ), q.2)
  have hpack : Function.Injective pack := by
    intro q r h
    refine Prod.ext (funext fun i => Fin.cases (congrArg Prod.fst h) (fun j => ?_) i)
      (congrArg (fun v => v.2.2) h)
    exact congrFun (congrArg (fun v => v.2.1) h) j
  refine (hJoint.comp_injective hpack).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro q
  let t := selectedPatchFourierCoord (q.1 0)
  have ht : selectedPatchFourierCoord t = q.1 0 := by
    ext <;> simp [t, selectedPatchFourierCoord]
  have hWord : (List.ofFn (fun i => (((@Fin.cons m (fun _ => Pt)) (0 : Pt) (fun j => q.1 j.succ - q.1 0)) i, c i))).map
      (physicalT2ShiftEdge t) = List.ofFn (fun i => (q.1 i, c i)) := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    induction i using Fin.cases with
    | zero => simp [physicalT2ShiftEdge, ht]
    | succ i => simp [physicalT2ShiftEdge, ht]
  have h := hCov.norm_translate t
    (List.ofFn (fun i => ((@Fin.cons m (fun _ => Pt) 0 (fun j => q.1 j.succ - q.1 0)) i, c i)))
    n a (fun i => q.2 i - t)
  rw [hWord] at h
  simp only [sub_add_cancel] at h
  change _ ≤ (‖A 0 (q.1 0)‖ * C) *
    ‖U (List.ofFn (fun i => (((@Fin.cons m (fun _ => Pt)) (0 : Pt) (fun j => q.1 j.succ - q.1 0)) i, c i)))
      n a (fun i => q.2 i - t)‖
  rw [norm_mul, norm_prod, Fin.prod_univ_succ, h]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hBound i _)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
end
