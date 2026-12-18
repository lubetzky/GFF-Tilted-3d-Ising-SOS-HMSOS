-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBTestedCover
public import TiltedIsing.Impl.RG.RouteBTestedCarry

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceRowEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveAddressParity
import Mathlib.Tactic

/-! # Convert the relative trim sum to the tested incoming units -/

public section

open TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The relative-address norm used in the carry differs from the
fully tested incoming norm by exactly one source-order scale power.
The coefficient and test are evaluated at the same absolute slot. -/
theorem packet9_testedCoverMass_eq_relativeCutoff
    {G : KernelChart} {m : ℕ} (F : Item5Cutoff) (τ : ℝ)
    (keep : List (Option ℕ) → Prop) (U : Item5RemainderSlot → Item5AddressFamily)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (test : SourceWord → ENNReal)
    {κ b s : ℝ} (hs : 0 < s) (hb : 0 ≤ b)
    (hTest : ∀ e : Fin (m + 1) → CoefficientRgEdge, test (List.ofFn e) = ∏ i, ‖A i (e i)‖ₑ)
    (hOdd : ∀ (e : Fin (m + 1) → CoefficientRgEdge) n (l : Fin n → JetLeg) (x : Fin n → Pt),
      ¬ Even n → (U ⟨List.ofFn e, n, l, x⟩).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight G τ keep) = 0) :
    (∑' (u : Pt) (r : Item5RelativeSourceSlot m), test (r.atAnchor u).word *
      (r.weight κ b s s u * (U (r.atAnchor u)).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight G τ keep))) =
      ENNReal.ofReal (s ^ ((m + 1 : ℕ) - 2 : ℝ)) *
        packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ keep U) A κ b s := by
  let K := ENNReal.ofReal (s ^ ((m + 1 : ℕ) - 2 : ℝ))
  let W := Item5AddressFamily.allSegmentsWeight G τ keep
  let M (v : Item5RemainderSlot) := test v.word * (U v).cutoffMass F W
  let V := packet9RemainderCutoffKernel G F τ keep U
  let row (n : ℕ) (e : Fin (m + 1) → CoefficientRgEdge) (l : Fin n → JetLeg) (x : Fin n → Pt) :=
    ENNReal.ofReal (‖V (List.ofFn e) n l x‖ * (b ^ n / n.factorial) *
      s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e)))) *
      ∏ i, ‖A i (e i)‖)
  let f n := ∑' (e : Fin (m + 1) → CoefficientRgEdge)
    (l : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt), row (n + 2) e l x
  have hrow (n : ℕ) (e : Fin (m + 1) → CoefficientRgEdge) (l : Fin n → JetLeg) (x : Fin n → Pt) :
      ENNReal.ofReal (b ^ n / n.factorial * s ^ (-engineeringDimension n (m + 1)) *
        s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e))))) *
        M ⟨List.ofFn e, n, l, x⟩ = K * row n e l x := by
    have he : -engineeringDimension n (m + 1) = ((m + 1 : ℕ) - 2 : ℝ) + (n : ℝ) / 2 := by
      unfold engineeringDimension
      ring
    let p := b ^ n / n.factorial * s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e))))
    let a := ∏ i, ‖A i (e i)‖
    let c := ‖V (List.ofFn e) n l x‖
    let d := s ^ ((m + 1 : ℕ) - 2 : ℝ)
    have hp : 0 ≤ p := by unfold p; positivity
    have hc : 0 ≤ c := norm_nonneg _
    have hd : 0 ≤ d := by unfold d; positivity
    have hV : ENNReal.ofReal c = (U ⟨List.ofFn e, n, l, x⟩).cutoffMass F W := by
      rw [ofReal_norm]
      exact packet9RemainderCutoffKernel_enorm G F τ keep U ⟨List.ofFn e, n, l, x⟩
    have hA : ENNReal.ofReal a = test (List.ofFn e) := by
      rw [hTest, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
      exact Finset.prod_congr rfl fun i _ => ofReal_norm _
    have hprice : b ^ n / n.factorial * s ^ (-engineeringDimension n (m + 1)) *
        s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e)))) =
        d * p := by
      rw [he, Real.rpow_add hs]
      unfold d p
      ring
    rw [hprice, ENNReal.ofReal_mul hd]
    unfold M
    rw [← hA, ← hV]
    change _ = ENNReal.ofReal d * ENNReal.ofReal (c * (b ^ n / n.factorial) *
      s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e)))) * a)
    rw [show c * (b ^ n / n.factorial) * s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e)))) * a =
        (c * p) * a by unfold p; ring,
      ENNReal.ofReal_mul (mul_nonneg hc hp), ENNReal.ofReal_mul hc]
    ac_rfl
  have hzero n (hn : ¬ Even n) : f n = 0 := by
    have hzeroRow (e : Fin (m + 1) → CoefficientRgEdge) l x : row (n + 2) e l x = 0 := by
      have hn' : ¬ Even (n + 2) := by
        rintro ⟨k, hk⟩
        exact hn ⟨k - 1, by omega⟩
      have hV : ‖V (List.ofFn e) (n + 2) l x‖ₑ = 0 :=
        (packet9RemainderCutoffKernel_enorm G F τ keep U ⟨List.ofFn e, n + 2, l, x⟩).trans
          (hOdd e (n + 2) l x hn')
      simp only [row, enorm_eq_zero.mp hV, norm_zero, zero_mul, ENNReal.ofReal_zero]
    simp only [f, hzeroRow, tsum_zero]
  have hparity : (∑' n, f n) = ∑' q : ℕ, f (2 * q) := by
    apply tsum_eq_tsum_of_ne_zero_bij (fun q : Function.support (fun q : ℕ => f (2 * q)) => 2 * q.val)
    · intro a b hab
      apply Subtype.ext
      change 2 * a.val = 2 * b.val at hab
      omega
    · intro n hn
      obtain ⟨q, hq⟩ : Even n := by
        by_contra hne
        exact hn (hzero n hne)
      have he : 2 * q = n := by omega
      exact ⟨⟨q, by simpa only [Function.mem_support, he] using hn⟩, he⟩
    · intro q
      rfl
  let ePin : (Fin (m + 1) → CoefficientRgEdge) ≃ (Σ y : Pt, Item5PinnedSources m y) :=
    { toFun := fun e => ⟨anchor (e 0), ⟨e, rfl⟩⟩
      invFun := fun e => e.2.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _, rfl⟩ => rfl }
  calc
    _ = ∑' u : Pt, item5SourceAddressMassAtPin M κ b s s m u := by
      simp only [item5SourceAddressMassAtPin_eq_tsum_relative, M, W, mul_left_comm]
    _ = K * ∑' n, f n := by
      unfold item5SourceAddressMassAtPin
      simp only [hrow, ENNReal.tsum_mul_left]
      apply congrArg (K * ·)
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun n => ?_
      rw [← ENNReal.tsum_sigma' (f := fun e : Σ y : Pt, Item5PinnedSources m y =>
        ∑' l, ∑' x, row (n + 2) e.2.val l x)]
      exact ePin.symm.tsum_eq (fun e => ∑' l, ∑' x, row (n + 2) e l x)
    _ = _ := by
      rw [hparity]
      apply congrArg (K * ·)
      refine tsum_congr fun q => ?_
      unfold f
      rw [show 2 * q + 2 = 2 * (q + 1) by omega]

/-- At every positive depth, the actual normalized carry and trim
contract in the fully tested joined cover. This includes the marked
carry of a single chronological switch and the singleton source. -/
theorem packet9_testedTrimCarryCover_le
    {G : KernelChart} {m : ℕ} (X Y : Item5PrimitivePrefix G) (hX : SourceLaw X.initial)
    (hY : SourceLaw Y.initial) (j : ℕ) (F : Item5Cutoff) (τ : ℝ)
    (keep : List (Option ℕ) → Prop) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (marked : Bool) {z : ℂ} {κ b ell : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (hell : 0 < ell) (hell' : ell ≤ 1 / 192) (hz : ‖z‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ell))) :
    let B := if marked then X.addressRemainderChange Y (j + 1) else X.addressRemainder (j + 1)
    let N := item5NormalizedCarry B z
    let T := fun v : Item5RemainderSlot => v.trimFamily G (j + 1) N
    let s := infraredScale G.shell (j + 1)
    let t := infraredScale G.shell (j + 2)
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ keep T) A κ b t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(3 / 4 : ℝ))) *
        packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ keep B) A κ b s := by
  classical
  intro B N T s t
  let test (e : SourceWord) := if h : e.length = m + 1 then
    ∏ i : Fin (m + 1), ‖A i (e.get (Fin.cast h.symm i))‖ₑ else 0
  let w := Item5AddressFamily.allSegmentsWeight G τ keep
  have hTest (e : Fin (m + 1) → CoefficientRgEdge) : test (List.ofFn e) = ∏ i, ‖A i (e i)‖ₑ := by
    simp only [test, List.length_ofFn, dite_true, List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self]
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos G.shell.dStar.property (by positivity)
  have hN (e : CoefficientRgEdge) (es : List CoefficientRgEdge) n l x (hn : ¬ Even n) :
      (N ⟨e :: es, n, l, x⟩).cutoffMass F w = 0 := by
    unfold N item5NormalizedCarry
    rw [Item5AddressFamily.cutoffMass_scale]
    cases marked with
    | false => rw [show (B ⟨e :: es, n, l, x⟩).cutoffMass F w = 0 from
        X.addressRemainder_positive_cutoffMass_eq_zero_of_odd hX (j + 1) e es n l x hn F w, mul_zero]
    | true => rw [show (B ⟨e :: es, n, l, x⟩).cutoffMass F w = 0 from
        X.addressRemainderChange_positive_cutoffMass_eq_zero_of_odd Y hX hY (j + 1) e es n l x hn F w,
        mul_zero]
  have hT (e : CoefficientRgEdge) (es : List CoefficientRgEdge) n l x (hn : ¬ Even n) :
      (T ⟨e :: es, n, l, x⟩).cutoffMass F w = 0 := by
    unfold T
    rw [Item5RemainderSlot.trimFamily_odd_source_mass G (j + 1) N F e es n l x hn w]
    exact hN e es n l x hn
  have htrim := packet9_testedTrimCutoff_le_of_normalizedPredecessors X Y hX hY j m
    F w test marked z hκ hb ht
  change (∑' (u : Pt) (r : Item5RelativeSourceSlot m), test (r.atAnchor u).word *
    (r.weight κ b t t u * (T (r.atAnchor u)).cutoffMass F w)) ≤
    ∑' (u : Pt) (r : Item5RelativeSourceSlot m), test (r.atAnchor u).word *
      (r.weight κ b t t u * (N (r.atAnchor u)).cutoffMass F w) at htrim
  rw [packet9_testedCoverMass_eq_relativeCutoff F τ keep T A test ht hb.le hTest (by
      intro e n l x hn; rw [List.ofFn_succ]; exact hT _ _ n l x hn),
    packet9_testedCoverMass_eq_relativeCutoff F τ keep N A test ht hb.le hTest (by
      intro e n l x hn; rw [List.ofFn_succ]; exact hN _ _ n l x hn)] at htrim
  let K := ENNReal.ofReal (t ^ ((m + 1 : ℕ) - 2 : ℝ))
  have hK : K ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht _)).ne'
  refine le_trans (b := packet9TestedPositiveCoverMass
    (packet9RemainderCutoffKernel G F τ keep N) A κ b t) ?_ ?_
  · change K * _ ≤ K * _ at htrim
    simpa only [← mul_assoc K⁻¹, ENNReal.inv_mul_cancel hK ENNReal.ofReal_ne_top, one_mul] using
      (mul_le_mul_right htrim K⁻¹)
  · have heq : packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ keep N) A κ b t =
        packet9TestedPositiveCoverMass (fun e => sourceRGRawNormalize (1 + z)
          (packet9RemainderCutoffKernel G F τ keep B e)) A κ b t := by
      unfold packet9TestedPositiveCoverMass
      refine tsum_congr fun q => tsum_congr fun e => tsum_congr fun l => tsum_congr fun x => ?_
      let v : Item5RemainderSlot := ⟨List.ofFn e, 2 * (q + 1), l, x⟩
      have hnorm : ‖packet9RemainderCutoffKernel G F τ keep N v.word v.degree v.legs v.positions‖ =
          ‖sourceRGRawNormalize (1 + z) (packet9RemainderCutoffKernel G F τ keep B v.word)
            v.degree v.legs v.positions‖ := by
        apply le_antisymm <;> apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp <;>
          simp only [ofReal_norm, sourceRGRawNormalize, enorm_mul, packet9RemainderCutoffKernel_enorm,
            N, item5NormalizedCarry, Item5AddressFamily.cutoffMass_scale, le_refl]
      dsimp only [v] at hnorm
      rw [hnorm]
    rw [heq, show t = s / 2 from infraredScale_succ G.shell (j + 1)]
    exact packet9TestedPositiveCoverMass_normalizedCarry_le _ A hκ hb.le hs hell hell' hz

end TiltedIsing.Impl.RG.Weak51
end
