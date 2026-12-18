-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedColorTransport
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingSums
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import Mathlib.Tactic

/-! # Signed summation at a common positive shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- Sum the original carry, unary and branching terms on one common
shell. Each datum is compared at the same retained word before its
signed sum, and the shell controls supply both normal summability
bounds (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem foldedTaylorIntegration_transport_of_childSymbols
    (D : AdaptedInfraredCutoffData) (cut : {x : ℝ // 0 < x})
    (hcut : cut.val ≤ (physicalNativeShellChart D).shell.dStar.val)
    (E : InfraredShellData) (w₀ z : ℕ → ℝ)
    (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, |z k| ≤ 1 / 96)
    (K : JetKernel chartCellFermi)
    {κ b s c₁ cΓ x κ' b' s' c₁' cΓ' x' : ℝ}
    (S : JetKernelTreeShellControl (printedFixedRatioFoldedLine E w₀ z j 1) κ s c₁ cΓ)
    (hκ : 0 < κ) (hb : 0 < b) (hκ' : 0 < κ') (hb' : 0 < b')
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hreserve' : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ' / b') ≤ 1)
    (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1) (hK : K.normAt κ b s ≤ ENNReal.ofReal x)
    (hExact : K.ExactMomentumSupport (chartCellSamplingRadius E j)) (hKN : K.ReferenceFlavorNeutral)
    (hx' : 0 ≤ x') (hsmall' : c₁' / cΓ' * x' ≤ 1) :
    let D' := criticalResizeCutoff (physicalNativeShellChart D) cut hcut
    let g (k : ℕ) := printedFixedRatioFoldedLine E w₀ z k 1
    let g' (k : ℕ) := sourceRGShellPairing D' (criticalComplexShells D' (fun k => (z k : ℂ)) true k)
    ∀ U : JetKernel D'.shell.p,
      JetKernelTreeShellControl (g' j) κ' s' c₁' cΓ' →
      U.normAt κ' b' s' ≤ ENNReal.ofReal x' →
      U.ExactMomentumSupport (jetEnlargedSamplingRadius D' j) → U.ReferenceFlavorNeutral →
      FoldedTaylorChildTransport D' E j K U →
      FoldedTaylorChildTransport D' E j ((jetKernelCanonicalIntegration g).integration j K)
        ((jetKernelCanonicalIntegration g').integration j U) := by
  intro D' g g' U S' hU hExact' hUN hSymbols n α q hq hzero hα
  cases n with
  | zero =>
    have hz' {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (q : Fin 1 → Momentum) : K.symbol 0 α q = 0 :=
      K.symbol_eq_zero_of_not_supported 0 α q (fun h => by have := h.1; omega)
    rw [hz', hz', mul_zero]
  | succ n =>
    have hdatum {r : ℕ} (d : JetKernelOneStepColorDatum r) :=
      foldedTaylorColorContraction_transport_of_childSymbols D cut hcut E w₀ z hz hj hguard
        d (fun _ => K) S hκ hb (fun _ => hK.trans_lt ENNReal.ofReal_lt_top)
        (fun _ => hExact) (fun _ => hKN) hκ' hb' (fun _ => U) S'
        (fun _ => hU.trans_lt ENNReal.ofReal_lt_top) (fun _ => hExact') (fun _ => hUN)
        (fun _ => hSymbols) (n + 1) α q hq hzero hα
    exact jetCanonicalIntegration_symbol_transport_of_shellControl_and_data g g' j K U
      hκ.le hb hκ'.le hb' S S' hreserve hreserve' hx hsmall hK hx' hsmall' hU n α q
      (foldedCellToPhysicalMomentum D' ∘ q) (foldedTaylorSymbolFactor D' α q)
      (hSymbols (n + 1) α q hq hzero hα) (fun i => hdatum i.datum) (fun _ i => hdatum i)

end TiltedIsing.Impl.Reference.GMT17Printed
