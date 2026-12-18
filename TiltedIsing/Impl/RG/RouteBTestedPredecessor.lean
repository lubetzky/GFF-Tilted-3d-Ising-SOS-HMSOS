-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBTestedCover
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceRowEnvelope

import Mathlib.Tactic

/-! # Testing absolute predecessor masses at the observation shell -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- Testing an absolute anchored predecessor in the Wick cover costs
one summed profile, the remaining supremum bounds, and the scalar
engineering power. The cover and the cutoff remain the same. -/
theorem packet9_testedCoverMass_le_of_pinMass {m : ℕ}
    (U : SourceWord → Raw) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ b s : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (p cap : ENNReal)
    (hPoint : ∀ i : Fin m, ∀ e, ‖A i.succ e‖ₑ ≤ p)
    (hPin : ∀ y, item5SourceAddressMassAtPin
      (fun v => ‖U v.word v.degree v.legs v.positions‖ₑ) κ b s s m y ≤ cap) :
    packet9TestedPositiveCoverMass U A κ b s ≤
      (∑' e, ‖A 0 e‖ₑ) * p ^ m * ENNReal.ofReal (s ^ (2 - (m + 1 : ℕ) : ℝ)) * cap := by
  let W (n : ℕ) (e : Fin (m + 1) → CoefficientRgEdge) (l : Fin n → JetLeg) (x : Fin n → Pt) :=
    ENNReal.ofReal (b ^ n / n.factorial * s ^ (-engineeringDimension n (m + 1)) *
      s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e))))) *
      ‖U (List.ofFn e) n l x‖ₑ
  let B (y : Pt) (q : ℕ) :=
    ∑' e : Item5PinnedSources m y, ∑' l : Fin (q + 2) → JetLeg, ∑' x : Fin (q + 2) → Pt,
      W (q + 2) e.val l x
  let K := p ^ m * ENNReal.ofReal (s ^ (2 - (m + 1 : ℕ) : ℝ))
  let E : (Fin (m + 1) → CoefficientRgEdge) ≃
      (Σ y : CoefficientRgEdge, {e : Fin (m + 1) → CoefficientRgEdge // e 0 = y}) :=
    { toFun := fun e => ⟨e 0, ⟨e, rfl⟩⟩
      invFun := fun e => e.2.val
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨y, e, rfl⟩; rfl }
  have hweight (n : ℕ) (e : Fin (m + 1) → CoefficientRgEdge)
      (l : Fin n → JetLeg) (x : Fin n → Pt) :
      ENNReal.ofReal (‖U (List.ofFn e) n l x‖ * (b ^ n / n.factorial) *
        s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e)))) *
        ∏ i, ‖A i (e i)‖) ≤ ‖A 0 (e 0)‖ₑ * K * W n e l x := by
    have hs' : s ^ ((n : ℝ) / 2) =
        s ^ (2 - (m + 1 : ℕ) : ℝ) * s ^ (-engineeringDimension n (m + 1)) := by
      rw [← Real.rpow_add hs]
      congr 1
      unfold engineeringDimension
      ring
    have hprod : (∏ i : Fin m, ‖A i.succ (e i.succ)‖ₑ) ≤ p ^ m := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        Finset.prod_le_prod (fun i (_ : i ∈ Finset.univ) => hPoint i (e i.succ))
    let d := s ^ (2 - (m + 1 : ℕ) : ℝ)
    let w := b ^ n / n.factorial * s ^ (-engineeringDimension n (m + 1)) *
      s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e))))
    let f := ‖U (List.ofFn e) n l x‖
    have hw : 0 ≤ w := by unfold w; positivity
    have hd : 0 ≤ d := by unfold d; positivity
    have hf : 0 ≤ f := norm_nonneg _
    rw [hs', Fin.prod_univ_succ, show
      f * (b ^ n / n.factorial) *
        (d * s ^ (-engineeringDimension n (m + 1))) * s ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e)))) *
        (‖A 0 (e 0)‖ * ∏ i : Fin m, ‖A i.succ (e i.succ)‖) =
      (‖A 0 (e 0)‖ * (d * (w * f))) * ∏ i : Fin m, ‖A i.succ (e i.succ)‖ by
        unfold w
        ring]
    rw [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (mul_nonneg hd (mul_nonneg hw hf))),
      ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul hd, ENNReal.ofReal_mul hw,
      ENNReal.ofReal_prod_of_nonneg (fun (i : Fin m) _ => norm_nonneg (A i.succ (e i.succ)))]
    simp only [f, ofReal_norm]
    exact (mul_le_mul_right hprod _).trans_eq (by unfold K W d w; ac_rfl)
  have hrow (q : ℕ) :
      (∑' e, ∑' l, ∑' x, ‖A 0 (e 0)‖ₑ * K * W (q + 2) e l x) ≤
        ∑' y, ‖A 0 y‖ₑ * K * B (anchor y) q := by
    rw [← E.symm.tsum_eq, ENNReal.tsum_sigma']
    refine ENNReal.tsum_le_tsum fun y => ?_
    have he (e : {e : Fin (m + 1) → CoefficientRgEdge // e 0 = y}) : e.val 0 = y := e.property
    simp only [E, Equiv.coe_fn_symm_mk, he, ENNReal.tsum_mul_left]
    apply mul_le_mul_right
    let incl (e : {e : Fin (m + 1) → CoefficientRgEdge // e 0 = y}) :
        Item5PinnedSources m (anchor y) := ⟨e.val, congrArg anchor e.property⟩
    exact ENNReal.tsum_comp_le_tsum_of_injective
      (show Function.Injective incl from fun e f h => Subtype.ext (congrArg (fun z : Item5PinnedSources m (anchor y) => z.val) h))
      (fun e => ∑' l, ∑' x, W (q + 2) e.val l x)
  calc
    _ ≤ ∑' q : ℕ, ∑' y, ‖A 0 y‖ₑ * K * B (anchor y) (2 * q) := by
      unfold packet9TestedPositiveCoverMass
      refine ENNReal.tsum_le_tsum fun q => le_trans ?_ (hrow (2 * q))
      rw [show 2 * (q + 1) = 2 * q + 2 by omega]
      exact ENNReal.tsum_le_tsum fun e => ENNReal.tsum_le_tsum fun l =>
        ENNReal.tsum_le_tsum fun x => hweight _ e l x
    _ = ∑' y, ‖A 0 y‖ₑ * K * ∑' q : ℕ, B (anchor y) (2 * q) := by
      rw [ENNReal.tsum_comm]
      simp only [ENNReal.tsum_mul_left]
    _ ≤ ∑' y, ‖A 0 y‖ₑ * K * cap := by
      refine ENNReal.tsum_le_tsum fun y => mul_le_mul_right
        ((ENNReal.tsum_comp_le_tsum_of_injective (show Function.Injective (fun q : ℕ => 2 * q)
            by intro i j h; dsimp at h; omega) (B (anchor y))).trans (hPin (anchor y))) _
    _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]; unfold K; ac_rfl

/-- Reduce the spatial rates of the tested remainder while keeping the
same signed occurrences and cutoff. In the subword induction the
reserve can therefore decrease as the source order increases. -/
theorem packet9RemainderCutoff_testedCoverMass_mono_rates
    {D : KernelChart} {m : ℕ} (F : Item5Cutoff) (keep : List (Option ℕ) → Prop)
    (C : Item5RemainderSlot → Item5AddressFamily) (A : Fin m → CoefficientRgEdge → ℂ)
    {κ κ' τ τ' b s : ℝ} (hκ : κ ≤ κ') (hτ : τ ≤ τ') (hb : 0 ≤ b) (hs : 0 ≤ s) :
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ keep C) A κ b s ≤
      packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ' keep C) A κ' b s := by
  have hcut (v : Item5RemainderSlot) :
      (C v).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep) ≤
        (C v).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ' keep) := by
    unfold Item5AddressFamily.cutoffMass
    refine Finset.sum_le_sum fun i _ => mul_le_mul_right ?_ _
    unfold Item5AddressFamily.allSegmentsWeight
    split_ifs
    · apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hτ (add_nonneg
        (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
    · rfl
  unfold packet9TestedPositiveCoverMass
  refine ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun e =>
    ENNReal.tsum_le_tsum fun l => ENNReal.tsum_le_tsum fun x => ?_
  let v : Item5RemainderSlot := ⟨List.ofFn e, 2 * (q + 1), l, x⟩
  have hnorm :
      ‖packet9RemainderCutoffKernel D F τ keep C v.word v.degree v.legs v.positions‖ ≤
        ‖packet9RemainderCutoffKernel D F τ' keep C v.word v.degree v.legs v.positions‖ := by
    apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
    rw [ofReal_norm, ofReal_norm, packet9RemainderCutoffKernel_enorm, packet9RemainderCutoffKernel_enorm]
    exact hcut v
  apply ENNReal.ofReal_le_ofReal
  have hcover : 0 ≤ wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e))) :=
    (Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ hcover)
  dsimp only [v] at hnorm
  gcongr

end TiltedIsing.Impl.RG.Weak51
end
