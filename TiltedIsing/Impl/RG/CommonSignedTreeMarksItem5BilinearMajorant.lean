-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ExhaustionEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimBilinearUnits

import Mathlib.Tactic

/-! # Summable bilinear coefficients on the common exhaustion -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The singleton, degree-two sector at zero jets costs at least its
degree weight. Extract a summable bound on the moving bilinear at a
fixed physical edge from a translation-uniform weighted envelope. The
bound is shared by all cutoffs. -/
theorem item5_bilinear_norm_majorant_of_env
    (K : Item5Cutoff → SourceWord → Raw) (e : CoefficientRgEdge) (a : Fin 2 → Fin 4)
    (κ b s t : ℝ) (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t)
    {cap : ENNReal} (hcap : cap < ⊤)
    (henv : Env (fun u (r : Item5RelativeSourceSlot 0) => ⨆ F : Item5Cutoff,
      r.weight κ b s t u * ‖K F (r.atAnchor u).word (r.atAnchor u).degree (r.atAnchor u).legs
        (r.atAnchor u).positions‖ₑ) cap) :
    ∃ M : (Fin 2 → Pt) → ℝ, Summable M ∧ (∀ x, 0 ≤ M x) ∧
      ∀ F x, ‖bilinear e (K F [e]) a (fun _ => JetMultiIndex.zero) x‖ ≤ M x := by
  let u := anchor e
  let e₀ : Item5PinnedSources 0 0 := ⟨fun _ => item5SourceAt 0 e.2, item5SourceAt_anchor _ _⟩
  let l : Fin 2 → JetLeg := fun i => (a i, JetMultiIndex.zero)
  let r (x : Fin 2 → Pt) := Item5RelativeSourceSlot.bilinear e₀ l x
  have hinj : Function.Injective r := by
    intro x y h
    have hh : ((x, e₀), l) = ((y, e₀), l) := (Sigma.mk.inj_iff.mp h).2.eq
    exact congrArg (Prod.fst ∘ Prod.fst) hh
  have hslot (x : Fin 2 → Pt) :
      (r x).atAnchor u = ⟨[e], 2, l, fun i => x i + u⟩ := by
    rw [Item5RelativeSourceSlot.atAnchor_eq_translate_zero, Item5RelativeSourceSlot.atAnchor_zero]
    simp only [r, e₀, l, u, Item5RelativeSourceSlot.bilinear, Item5RelativeSourceSlot.posWord,
      List.ofFn_zero, Item5RemainderSlot.translateSources, List.map_cons, List.map_nil,
      item5SourceAt_anchor, zero_add, show (item5SourceAt 0 e.2).2 = e.2 from rfl,
      item5SourceAt_reconstruct]
  let c := b ^ 2 / 2
  have hc : 0 < c := by positivity
  have hw (x : Fin 2 → Pt) : ENNReal.ofReal c ≤ (r x).weight κ b s t u := by
    rw [Item5RelativeSourceSlot.weight_eq_zeroAnchor,
      Item5RelativeSourceSlot.weight_bilinear_zero e₀ l x κ b s t hb ht]
    have hjet : jetWordOrder l = 0 := by simp [l, jetWordOrder, JetMultiIndex.order, JetMultiIndex.zero]
    rw [hjet, pow_zero, one_mul]
    have he : 1 ≤ Real.exp (κ * wickSpatialLength
        (wickSpatialSites s (Fin.append x (fun _ : Fin 1 => 0)))) :=
      Real.one_le_exp (mul_nonneg hκ ((Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)))
    exact (mul_one (ENNReal.ofReal c)).symm.trans_le
      (mul_le_mul_right (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal he) _)
  obtain ⟨B, hB, hsum⟩ := henv
  have hfinite (i : Item5RelativeSourceSlot 0) : B i ≠ ⊤ :=
    ((ENNReal.le_tsum i).trans_lt (hsum.trans_lt hcap)).ne
  have hs : Summable (fun i => (B i).toReal) := ENNReal.summable_toReal (hsum.trans_lt hcap).ne
  refine ⟨fun x => (B (r x)).toReal / c, (hs.comp_injective hinj).div_const c,
    fun x => div_nonneg ENNReal.toReal_nonneg hc.le, ?_⟩
  intro F x
  have h := (le_iSup (fun G : Item5Cutoff =>
    (r x).weight κ b s t u * ‖K G ((r x).atAnchor u).word ((r x).atAnchor u).degree ((r x).atAnchor u).legs
      ((r x).atAnchor u).positions‖ₑ) F).trans (hB u (r x))
  rw [hslot] at h
  have hcoeff :
      ENNReal.ofReal c * ‖bilinear e (K F [e]) a (fun _ => JetMultiIndex.zero) x‖ₑ ≤ B (r x) :=
    (mul_le_mul_left (hw x) _).trans h
  have hre := ENNReal.toReal_mono (hfinite (r x)) hcoeff
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, toReal_enorm, mul_comm c] at hre
  exact (le_div_iff₀ hc).mpr hre

namespace Item5PrimitivePrefix

/-- On the actual moving prefix, the same finite-cap occurrence envelopes
give one absolute majorant for the pinned singleton remainder at zero jets. -/
theorem centeredRemainder_bilinear_norm_majorant_of_occurrenceEnvelopes {D : KernelChart}
    (B : Item5PrimitivePrefix D) (j : ℕ)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (T : Item5RelativeOccurrenceTransport (B.addressRemainder j))
    (e : CoefficientRgEdge) (a : Fin 2 → Fin 4)
    (κ b s t : ℝ) (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t) {τ : ℝ} (hτ : 0 ≤ τ)
    {cap : ENNReal} (hcap : cap < ⊤)
    (henv : ∀ F, Env (item5RelativeOccurrenceRow (B.addressRemainder j) (T 0) F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t) cap) :
    ∃ M : (Fin 2 → Pt) → ℝ, Summable M ∧ (∀ x, 0 ≤ M x) ∧
      ∀ (F : Item5Cutoff) x,
        ‖bilinear e ((B.centeredPrefix F.1 j).source (e, [])) a
          (fun _ => JetMultiIndex.zero) x‖ ≤ M x := by
  exact item5_bilinear_norm_majorant_of_env
    (fun F => (B.centeredPrefix F.1 j).remainder) e a κ b s t hκ hb ht hcap
    (B.relativeRemainder_env_exhaustion_of_occurrences j 0 hValid T κ b s t hτ henv)

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
