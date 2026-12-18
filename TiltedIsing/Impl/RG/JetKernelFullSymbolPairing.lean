-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFirstJetFourier
public import TiltedIsing.Impl.RG.JetKernelSymbolClasses
import Mathlib.Tactic

/-!
# Summing all jet labels in the anchor Fourier pairing

 The first lattice Fourier series is that of
one actual summable low function. Its differentiated series are not
independently chosen tests. Summing the derivative words gives precisely
the full symbol, with every signed derivative multiplier retained.
This is a spectral slice identity, not the full low-form biconditional.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The complete derivative-word sum in the first-leg Fourier pairing
is the full symbol times the undifferentiated first Fourier series.
The anchor momentum k is the signed quasi-momentum of that first leg. -/
theorem JetKernel.firstFourier_jetSum_eq_symbol
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) {R : ℝ}
    (n : ℕ) (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℂ)
    (φ : JetLowFunction R (α 0)) (hR : 0 < R) (hRπ : R < Real.pi)
    (hφ : Summable (fun x : ℤ × ℤ => ‖φ.latticeValue x‖))
    (hk : ‖jetSignedCoordinates (α 0) (q 0)‖ ≤ Real.pi) :
    (∑ m : Fin (n + 1) → JetMultiIndex,
      jetLatticeFourier (φ.jet (m 0)).latticeValue
          (jetSignedCoordinates (α 0) (q 0)) *
        (∑' x : RGAnchoredPositionTuple n,
          K.value (n + 1) (fun i => (α i, m i)) x.val *
            Complex.exp (Complex.I * ((∑ i, jetLabelSign (α i) *
              momentumPairing ((q i).re, (q i).im)
                (rgIntegerDisplacement (x.val i))) : ℂ))) *
        (∏ i : Fin n, jetLegMultiplier (α i.succ) (m i.succ)
          ((q i.succ).re, (q i.succ).im))) =
      jetLatticeFourier φ.latticeValue (jetSignedCoordinates (α 0) (q 0)) *
        K.symbol n α (fun i => ((q i).re, (q i).im)) := by
  simp_rw [φ.jet_latticeFourier hR hRπ hφ _ _ hk,
    jetDerivativePolynomial_signed]
  rw [symbol, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [jetWordMultiplier, Fin.prod_univ_succ]
  ring

/-- The complete jet-summed Fourier slice is invariant under replacing
a kernel by an equal physical symbol. This uses all derivative labels of
the same first field, rather than sectorwise equality of raw coefficients. -/
theorem JetKernel.SymbolEquivalent.firstFourier_jetSum_eq
    {p : Fin 2 → ℝ × ℝ} {R : ℝ} {K L : JetKernel p}
    (h : K.SymbolEquivalent R L)
    (n : ℕ) (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℂ)
    (hq : JetPhysicalCarrier p R α (fun i => ((q i).re, (q i).im)))
    (φ : JetLowFunction R (α 0)) (hR : 0 < R) (hRπ : R < Real.pi)
    (hφ : Summable (fun x : ℤ × ℤ => ‖φ.latticeValue x‖))
    (hk : ‖jetSignedCoordinates (α 0) (q 0)‖ ≤ Real.pi) :
    (∑ m : Fin (n + 1) → JetMultiIndex,
      jetLatticeFourier (φ.jet (m 0)).latticeValue
          (jetSignedCoordinates (α 0) (q 0)) *
        (∑' x : RGAnchoredPositionTuple n,
          K.value (n + 1) (fun i => (α i, m i)) x.val *
            Complex.exp (Complex.I * ((∑ i, jetLabelSign (α i) *
              momentumPairing ((q i).re, (q i).im)
                (rgIntegerDisplacement (x.val i))) : ℂ))) *
        (∏ i : Fin n, jetLegMultiplier (α i.succ) (m i.succ)
          ((q i.succ).re, (q i.succ).im))) =
    (∑ m : Fin (n + 1) → JetMultiIndex,
      jetLatticeFourier (φ.jet (m 0)).latticeValue
          (jetSignedCoordinates (α 0) (q 0)) *
        (∑' x : RGAnchoredPositionTuple n,
          L.value (n + 1) (fun i => (α i, m i)) x.val *
            Complex.exp (Complex.I * ((∑ i, jetLabelSign (α i) *
              momentumPairing ((q i).re, (q i).im)
                (rgIntegerDisplacement (x.val i))) : ℂ))) *
        (∏ i : Fin n, jetLegMultiplier (α i.succ) (m i.succ)
          ((q i.succ).re, (q i.succ).im))) := by
  rw [K.firstFourier_jetSum_eq_symbol n α q φ hR hRπ hφ hk,
    L.firstFourier_jetSum_eq_symbol n α q φ hR hRπ hφ hk, h n α _ hq]

end TiltedIsing.Impl.RG
