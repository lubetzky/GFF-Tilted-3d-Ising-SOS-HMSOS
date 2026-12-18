-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryHistory
public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceInitialMemory
import Mathlib.Tactic

/-! # A small representative of the ordinary input to the marked step -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- Anchored absolute summability of the two rows suffices to add their
Fourier symbols. A uniform weighted norm of the original representative
is unnecessary for this comparison (§5.4.1 [`sec:infrared-scales`]). -/
theorem JetKernel.symbol_add_of_anchoredRows
    {p : Fin 2 → ℝ × ℝ} (K L : JetKernel p)
    (hK : ∀ n a, Summable (fun x : RGAnchoredPositionTuple n =>
      ‖K.value (n + 1) a x.val‖))
    (hL : ∀ n a, Summable (fun x : RGAnchoredPositionTuple n =>
      ‖L.value (n + 1) a x.val‖))
    (n : ℕ) (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ) :
    (K.add L).symbol n α q = K.symbol n α q + L.symbol n α q := by
  have hs (J : JetKernel p) (hJ : ∀ a, Summable (fun x : RGAnchoredPositionTuple n =>
      ‖J.value (n + 1) a x.val‖)) (m : Fin (n + 1) → JetMultiIndex) :
      Summable (fun x : RGAnchoredPositionTuple n =>
        J.value (n + 1) (fun i => (α i, m i)) x.val *
          Complex.exp (Complex.I * ((∑ i, jetLabelSign (α i) *
            momentumPairing (q i) (rgIntegerDisplacement (x.val i))) : ℂ))) := by
    apply Summable.of_norm
    simpa [norm_mul, Complex.norm_exp] using hJ (fun i => (α i, m i))
  simp only [JetKernel.symbol, JetKernel.add, add_mul,
    (hs K (hK n) _).tsum_add (hs L (hL n) _), Finset.sum_add_distrib]

/-- Add the actual prescribed local part to a small representative of
the actual ordinary remainder class. The marked tree then has an ordinary
input of order (d_\beta), with the same slow-field symbols as the physical
input. Only the unweighted original rows need to be summable
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem CoefficientRgMatchedBulkFlowOutput.sourceOrdinaryRepresentative_of_remainderRootSize
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow C r : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow}
    (hf : O.FlowIsCausal) (h : O.UniformBounds C r) (hr : 0 < r)
    {κ ρ B : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hB : 0 ≤ B)
    (j : ℕ) :
    let s := infraredScale D.shell j
    let R := @JetKernel.trim (jetF54SamplingKernel D) _
      (coefficientRgSampledIntegratedKernel D O.normalizedShells O.prescribedHistory
        O.initialInteraction j) D.shell j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    (∀ n a, Summable (fun x : RGAnchoredPositionTuple n => ‖R.value (n + 1) a x.val‖)) →
    SourceRGAction.rootSize (D := D) (j := j) κ ρ (Quotient.mk (sourceRGActionSetoid D j) R) ≤
      ENNReal.ofReal (B * O.dBeta) →
    ∃ W : JetKernel D.shell.p,
      (sourceRGActionSetoid D j).r W V ∧ W.FiniteAt κ ρ s ∧
      (W.normAt κ ρ s).toReal ≤ ((6 * ρ ^ 2 + ρ ^ 4) * (2 * C) + (B + 1)) * O.dBeta := by
  intro s R V hR hsize
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hCd : 0 ≤ C * O.dBeta := (abs_nonneg _).trans h.2.2.1
  have hd := O.dBeta_pos
  have hgap : ENNReal.ofReal (B * O.dBeta) <
      ENNReal.ofReal ((B + 1) * O.dBeta) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by
      nlinarith [hd])
  obtain ⟨U, hU⟩ := iInf_lt_iff.mp (hsize.trans_lt hgap)
  have hUf : U.val.FiniteAt κ ρ s := hU.trans ENNReal.ofReal_lt_top
  let L := JetKernel.localize D.shell.p s (O.prescribedHistory.localCoefficients j)
  have hL : L.normAt κ ρ s ≤ ENNReal.ofReal ((6 * ρ ^ 2 + ρ ^ 4) * (2 * (C * O.dBeta))) :=
    O.sourceLocalKernel_normAt_le_of_uniformBounds hf h hr κ ρ j
  have hLf : L.FiniteAt κ ρ s := hL.trans_lt ENNReal.ofReal_lt_top
  have hrows (K : JetKernel D.shell.p) (hK : K.FiniteAt κ ρ s) (n : ℕ)
      (a : Fin (n + 1) → JetLeg) :
      Summable (fun x : RGAnchoredPositionTuple n => ‖K.value (n + 1) a x.val‖) := by
    cases n with
    | zero =>
      have hz (x : RGAnchoredPositionTuple 0) : K.value 1 a x.val = 0 :=
        K.support 1 a (by norm_num) x.val
      simp [hz]
    | succ n =>
      exact hK.pinned_summable hκ hρ hs n a
  refine ⟨L.add U.val, ?_, hLf.add hUf hs.le, ?_⟩
  · intro n a q hp
    change (L.add U.val).symbol n a q = (sourceRGSampledSourceFreeInput D
      O.normalizedShells O.prescribedHistory O.initialInteraction j).symbol n a q
    rw [sourceRGSampledSourceFreeInput_eq_add_trim]
    change (L.add U.val).symbol n a q = (L.add R).symbol n a q
    rw [L.symbol_add_of_anchoredRows U.val (hrows L hLf) (hrows U.val hUf),
      L.symbol_add_of_anchoredRows R (hrows L hLf) hR]
    exact congrArg (L.symbol n a q + ·) (Quotient.exact U.property n a q hp)
  · have hsum := (L.add_normAt_le U.val κ ρ s hs.le).trans (add_le_add hL hU.le)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum).trans_eq (by
      rw [ENNReal.toReal_ofReal (by positivity)]
      ring)

end TiltedIsing.Impl.RG
