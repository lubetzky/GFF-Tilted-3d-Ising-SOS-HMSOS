-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSymbolClasses
public import TiltedIsing.Impl.RG.JetKernelLowEquivalence
public import TiltedIsing.Impl.RG.JetKernelCanonicalFlow
import Mathlib.Tactic

/-!
# Linear operations and beta on physical classes

 These statements
concern the actual form/symbol relations, without defining either
relation by the other. The nonlinear shell congruence additionally
requires the spectral (G3) realization of contracted slots.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Scalar multiplication acts on the full symbol by the same scalar. -/
theorem JetKernel.symbol_smul {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (c : ℂ) (n : ℕ) (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ) :
    (K.smul c).symbol n α q = c * K.symbol n α q := by
  simp only [symbol, smul, mul_assoc, tsum_mul_left, ← Finset.mul_sum]

/-- Normalization acts on each degree symbol by its engineering factor. -/
theorem JetKernel.symbol_normalize {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (ζ : ℂ) (n : ℕ) (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ) :
    (K.normalize ζ).symbol n α q = ζ⁻¹ ^ ((n + 1) / 2) * K.symbol n α q := by
  simp only [symbol, normalize, mul_assoc, tsum_mul_left, ← Finset.mul_sum]

/-- Scalar multiplication respects form equivalence on all low families. -/
theorem JetKernel.LowEquivalent.smul {p : Fin 2 → ℝ × ℝ} {R : ℝ}
    {K L : JetKernel p} (h : K.LowEquivalent R L) (c : ℂ) :
    (K.smul c).LowEquivalent R (L.smul c) := by
  intro n φ hφ
  rw [K.lowForm_smul, L.lowForm_smul, h n φ hφ]

/-- Addition respects low-form classes on the finite norm carrier. -/
theorem JetKernel.LowEquivalent.add_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {R κ ρ s : ℝ} {K K' L L' : JetKernel p}
    (hK : K.LowEquivalent R K') (hL : L.LowEquivalent R L')
    (hKF : K.FiniteAt κ ρ s) (hK'F : K'.FiniteAt κ ρ s)
    (hLF : L.FiniteAt κ ρ s) (hL'F : L'.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    (K.add L).LowEquivalent R (K'.add L') := by
  intro n φ hφ
  rw [hKF.lowForm_add hLF hκ hρ hs n φ hφ,
    hK'F.lowForm_add hL'F hκ hρ hs n φ hφ, hK n φ hφ, hL n φ hφ]

/-- Scalar multiplication respects the physical symbol relation. -/
theorem JetKernel.SymbolEquivalent.smul {p : Fin 2 → ℝ × ℝ} {R : ℝ}
    {K L : JetKernel p} (h : K.SymbolEquivalent R L) (c : ℂ) :
    (K.smul c).SymbolEquivalent R (L.smul c) := by
  intro n α q hq
  rw [K.symbol_smul, L.symbol_smul, h n α q hq]

/-- Field normalization respects physical symbol classes, with no
choice of representative and no change in the radius. -/
theorem JetKernel.SymbolEquivalent.normalize {p : Fin 2 → ℝ × ℝ} {R : ℝ}
    {K L : JetKernel p} (h : K.SymbolEquivalent R L) (ζ : ℂ) :
    (K.normalize ζ).SymbolEquivalent R (L.normalize ζ) := by
  intro n α q hq
  rw [K.symbol_normalize, L.symbol_normalize, h n α q hq]

/-- The actual flow beta is invariant whenever its contracted kernel
is replaced by a representative with the same physical symbol.
The conclusion uses the existing beta definition, including subtraction
of the propagated input, through its compiled signed cancellation law. -/
theorem JetKernelIntegration.flowBeta_eq_of_symbolEquivalent
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (h : ℕ)
    (K : JetKernel p) (R : ℝ) (hR : 0 < R)
    (hK : (G.betaKernel h (H.normalization h) (G.flowInput D H V₀ h)).SymbolEquivalent R K) :
    G.flowBeta D H V₀ h = K.localReadout (infraredScale D (h + 1)) := by
  rw [G.flowBeta_eq]
  exact hK.localReadout_eq hR _

end TiltedIsing.Impl.RG
