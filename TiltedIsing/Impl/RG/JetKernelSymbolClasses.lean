-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLocalReadout
public import TiltedIsing.Impl.RG.RenormalizedTreePhysicalKernels
import Mathlib.Tactic

/-!
# Local readout on physical symbol classes

§5.4.1 [`sec:infrared-scales`]. This module proves that the source's
local readout is a function of the symbol restricted to the physical
carrier. It does not identify symbol equivalence with low-form equivalence,
nor assert that arbitrary shell pairing data preserve it.
-/

public section
open Classical Filter
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG

/-- Physical quasi-momenta for a jet kernel: every slot is low and
the full signed physical momentum is reciprocal. This is the carrier
without requiring an initial interaction to name it. -/
@[expose] def JetPhysicalCarrier (p : Fin 2 → ℝ × ℝ) (R : ℝ)
    {n : ℕ} (α : Fin n → Fin 4) (q : Fin n → ℝ × ℝ) : Prop :=
  (∀ i, momentumNorm (q i) ≤ R) ∧
    InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p α q i)

/-- Equality of the actual symbols restricted to their physical carriers.
This definition does not replace the form-based relation `LowEquivalent`. -/
@[expose] def JetKernel.SymbolEquivalent {p : Fin 2 → ℝ × ℝ}
    (R : ℝ) (K L : JetKernel p) : Prop :=
  ∀ n (α : Fin (n + 1) → Fin 4) q, JetPhysicalCarrier p R α q →
    K.symbol n α q = L.symbol n α q

/-- Same-flavor diagonal quadratic momenta conserve physical momentum. -/
theorem jetPhysicalCarrier_quadratic {p : Fin 2 → ℝ × ℝ} {R : ℝ}
    (w : Fin 2) (q : ℝ × ℝ) (hq : momentumNorm q ≤ R) :
    JetPhysicalCarrier p R (jetQuadraticLabels w) (fun _ => q) := by
  refine ⟨fun _ => hq, 0, 0, ?_⟩
  fin_cases w <;>
    simp [infraredPhysicalMomenta, infraredSignedMomentum, jetQuadraticLabels,
      jetBlackLabel, jetWhiteLabel, infraredLabelFlavor, Fin.sum_univ_two] <;> rfl

/-- The local quartic origin is on the physical carrier. -/
theorem jetPhysicalCarrier_quartic_zero (p : Fin 2 → ℝ × ℝ) (R : ℝ) (hR : 0 ≤ R) :
    JetPhysicalCarrier p R (id : Fin 4 → Fin 4) 0 := by
  constructor
  · intro i
    simpa [momentumNorm] using hR
  · refine ⟨0, 0, ?_⟩
    simp [infraredPhysicalMomenta, infraredSignedMomentum, infraredLabelFlavor,
      Fin.sum_univ_succ]
    rfl

/-- The two coordinate lines lie in the low ball for small real t. -/
theorem jetMomentumBasis_norm (a : Fin 2) (t : ℝ) :
    momentumNorm (t • jetMomentumBasis a) = |t| := by
  fin_cases a <;> simp [jetMomentumBasis, momentumNorm, Real.sqrt_sq_eq_abs]

/-- The local part is a class function of the source's physical symbols.
No differentiability premise is needed: equal germs have equal derivatives,
including the total derivative convention used by the existing readout.

`R>0` is a genuine infrared neighborhood; `h` states
equality on the full physical carrier, not equality of chosen jets.
The conclusion identifies all two masses, four slopes and the quartic. -/
theorem JetKernel.SymbolEquivalent.localReadout_eq
    {p : Fin 2 → ℝ × ℝ} {R : ℝ} {K L : JetKernel p}
    (h : K.SymbolEquivalent R L) (hR : 0 < R) (s : ℝ) :
    K.localReadout s = L.localReadout s := by
  have h0 (w : Fin 2) : K.symbol 1 (jetQuadraticLabels w) 0 =
      L.symbol 1 (jetQuadraticLabels w) 0 :=
    h 1 _ _ (jetPhysicalCarrier_quadratic w 0 (by simpa [momentumNorm] using hR.le))
  have h1 (w : Fin 2) (a : Fin 2) :
      (fun t : ℝ => K.symbol 1 (jetQuadraticLabels w) (fun _ => t • jetMomentumBasis a))
        =ᶠ[𝓝 0]
      (fun t : ℝ => L.symbol 1 (jetQuadraticLabels w) (fun _ => t • jetMomentumBasis a)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR] with t ht
    apply h 1 _ _
    apply jetPhysicalCarrier_quadratic
    rw [jetMomentumBasis_norm]
    exact (show |t| < R by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht).le
  have h4 := h 3 id 0 (jetPhysicalCarrier_quartic_zero p R hR.le)
  unfold JetKernel.localReadout
  congr 1
  · funext w
    rw [h0]
  · funext w a
    exact (h1 w a).deriv_eq

/-- Equal physical symbol classes give the same localized kernel. -/
theorem JetKernel.SymbolEquivalent.localize_readout_eq
    {p : Fin 2 → ℝ × ℝ} {R : ℝ} {K L : JetKernel p}
    (h : K.SymbolEquivalent R L) (hR : 0 < R) (s : ℝ) :
    JetKernel.localize p s (K.localReadout s) = JetKernel.localize p s (L.localReadout s) := by
  rw [h.localReadout_eq hR s]

end TiltedIsing.Impl.RG
