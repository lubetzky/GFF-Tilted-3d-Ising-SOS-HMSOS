-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelClassOperations
public import TiltedIsing.Impl.RG.JetKernelLocalNorm
public import TiltedIsing.Impl.RG.JetKernelReadoutVanishing
public import TiltedIsing.Impl.RG.JetKernelTrimAdd
public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
import Mathlib.Tactic

/-!
# The source local part of the actual canonical input

The prescribed local
coefficients are recovered by the actual symbol-jet readout of V_h.
The irrelevant part contributes zero, including to the momentum slopes.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

section
variable [JetSamplingKernel]

/-- Finite norm justifies adding the actual Fourier symbols. -/
theorem JetKernel.FiniteAt.symbol_add
    {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ) :
    (K.add L).symbol (n + 1) α q = K.symbol (n + 1) α q + L.symbol (n + 1) α q := by
  have hh (J : JetKernel p) (hJ : J.FiniteAt κ ρ s) (m : Fin (n + 2) → JetMultiIndex) :
      Summable (fun x : RGAnchoredPositionTuple (n + 1) =>
        J.value (n + 2) (fun i => (α i, m i)) x.val *
          Complex.exp (Complex.I * ((∑ i, jetLabelSign (α i) *
            momentumPairing (q i) (rgIntegerDisplacement (x.val i))) : ℂ))) := by
    apply Summable.of_norm
    simpa [norm_mul, Complex.norm_exp] using
      hJ.pinned_summable hκ hρ hs n (fun i => (α i, m i))
  simp only [symbol, add, add_mul, (hh K hK _).tsum_add (hh L hL _),
    Finset.sum_add_distrib]

/-- Coordinatewise addition of the source's seven local coefficients. -/
@[expose] def JetLocalCoefficients.add (l m : JetLocalCoefficients) : JetLocalCoefficients :=
  ⟨fun w => l.nu w + m.nu w, fun w a => l.slope w a + m.slope w a,
    l.quartic + m.quartic⟩

/-- The actual symbol-jet readout is linear on its finite norm domain. -/
theorem JetKernel.FiniteAt.localReadout_add
    {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s) (t : ℝ) :
    (K.add L).localReadout t = (K.localReadout t).add (L.localReadout t) := by
  have hsym := hK.symbol_add hL hκ.le hρ hs
  unfold JetKernel.localReadout JetLocalCoefficients.add
  congr 1
  · funext w
    rw [hsym 0, add_div]
  · funext w a
    have hfun : (fun u : ℝ => (K.add L).symbol 1 (jetQuadraticLabels w)
        (fun _ => u • jetMomentumBasis a)) =
        (fun u : ℝ => K.symbol 1 (jetQuadraticLabels w) (fun _ => u • jetMomentumBasis a) +
          L.symbol 1 (jetQuadraticLabels w) (fun _ => u • jetMomentumBasis a)) := by
      funext u
      exact hsym 0 _ _
    rw [hfun]
    exact deriv_add (hK.symbolLine_differentiableAt_zero hκ hρ hs 0 _ _)
      (hL.symbolLine_differentiableAt_zero hκ hρ hs 0 _ _)
  · exact hsym 2 id 0

/-- A local endpoint plus a finite irrelevant kernel has exactly the
prescribed local part. The slopes are differentiated convergent symbols,
so this is stronger than reading coefficients off a selected representative. -/
theorem JetKernel.localReadout_localize_add_irrelevant
    {p : Fin 2 → ℝ × ℝ} {I : JetKernel p} {κ ρ s : ℝ}
    (hI : I.IsIrrelevant) (hIF : I.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s) (l : JetLocalCoefficients) :
    ((JetKernel.localize p s l).add I).localReadout s = l := by
  rw [(JetKernel.localize_finiteAt p κ ρ s l).localReadout_add hIF hκ hρ hs,
    JetKernel.localReadout_localize p s hs.ne' l,
    hI.localReadout_eq_zero hIF hκ hρ hs s]
  cases l
  simp [JetLocalCoefficients.add]

/-- At every finite scale of the canonical flow, L_h(V_h) equals the
prescribed history exactly. The norm theorem supplies `hfinite`; the
irrelevant support used here is already unconditional for the recursion. -/
theorem JetKernelIntegration.flowInput_localReadout_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (h : ℕ) (κ ρ : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hfinite : (G.irrelevantFlow D H V₀ h).FiniteAt κ ρ (infraredScale D h)) :
    (G.flowInput D H V₀ h).localReadout (infraredScale D h) = H.localCoefficients h :=
  JetKernel.localReadout_localize_add_irrelevant (G.irrelevantFlow_isIrrelevant D H V₀ h)
    hfinite hκ hρ (div_pos D.dStar.property (by positivity)) _

/-- Subtracting the actual source local part of a canonical flow input
recovers its irrelevant kernel exactly, before passing to any class. -/
theorem JetKernelIntegration.flowInput_sub_localReadout_eq_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (h : ℕ) (κ ρ : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hfinite : (G.irrelevantFlow D H V₀ h).FiniteAt κ ρ (infraredScale D h)) :
    (G.flowInput D H V₀ h).add
      ((JetKernel.localize p (infraredScale D h)
        ((G.flowInput D H V₀ h).localReadout (infraredScale D h))).smul (-1)) =
      G.irrelevantFlow D H V₀ h := by
  rw [G.flowInput_localReadout_of_finiteAt D H V₀ h κ ρ hκ hρ hfinite]
  apply JetKernel.ext_value
  funext n a x
  change _ + _ + (-1) * _ = _
  ring

/-- On canonical flow inputs, Taylor trimming agrees with subtraction
of the actual source local part as an equality of kernels. This is the
local-plus-irrelevant case, not the general output case. -/
theorem JetKernelIntegration.flowInput_trim_subtraction_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (h k : ℕ) (κ ρ : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hfinite : (G.irrelevantFlow D H V₀ h).FiniteAt κ ρ (infraredScale D h))
    (hd : JetSamplingKernel.Valid D k) :
    (G.flowInput D H V₀ h).trim D k =
      (G.flowInput D H V₀ h).add
        ((JetKernel.localize p (infraredScale D h)
          ((G.flowInput D H V₀ h).localReadout (infraredScale D h))).smul (-1)) := by
  rw [G.flowInput_sub_localReadout_eq_of_finiteAt D H V₀ h κ ρ hκ hρ hfinite]
  change ((JetKernel.localize p (infraredScale D h) (H.localCoefficients h)).add
    (G.irrelevantFlow D H V₀ h)).trim D k = _
  rw [JetKernel.trim_add_of_finiteAt (JetKernel.localize_finiteAt _ _ _ _ _) hfinite
    hκ hρ (div_pos D.dStar.property (by positivity)) D k hd,
    JetKernel.trim_localize, (G.irrelevantFlow_isIrrelevant D H V₀ h).trim_eq]
  apply JetKernel.ext_value
  funext n a x
  exact zero_add _

/-- The flow bounds supply the finite-norm prerequisite for the source local
part at every controlled flow scale, including the last output scale. -/
theorem JetFlowTheorem1StatementWithSampling.flowInput_localReadout
    {p : Fin 2 → ℝ × ℝ} {C : JetFlowConstants}
    {g : ℕ → JetKernelOneStepPairingData p} {D : InfraredShellData}
    {H : JetKernelPrescribedHistory} {V₀ : JetKernel p} {j : ℕ} {ε δ : ℝ}
    (ht : JetFlowTheorem1StatementWithSampling C g D H V₀ j ε δ) (h : ℕ) (hh : h ≤ j + 1) :
    ((jetKernelCanonicalIntegration g).flowInput D H V₀ h).localReadout
      (infraredScale D h) = H.localCoefficients h := by
  apply JetKernelIntegration.flowInput_localReadout_of_finiteAt _ D H V₀ h C.κ C.ρ
    C.κ_pos (lt_of_lt_of_le (by norm_num) C.rho_ge_one)
  exact lt_of_le_of_lt (ht.1 h hh) ENNReal.ofReal_lt_top

end
/-- The source readout identity on the original circular recursion. -/
theorem JetFlowTheorem1Statement.flowInput_localReadout
    {p : Fin 2 → ℝ × ℝ} {C : JetFlowConstants}
    {g : ℕ → JetKernelOneStepPairingData p} {D : InfraredShellData}
    {H : JetKernelPrescribedHistory} {V₀ : JetKernel p} {j : ℕ} {ε δ : ℝ}
    (ht : JetFlowTheorem1Statement C g D H V₀ j ε δ) (h : ℕ) (hh : h ≤ j + 1) :
    ((jetKernelCanonicalIntegration g).flowInput D H V₀ h).localReadout
      (infraredScale D h) = H.localCoefficients h :=
  JetFlowTheorem1StatementWithSampling.flowInput_localReadout
    (show JetFlowTheorem1StatementWithSampling C g D H V₀ j ε δ from ht) h hh

end TiltedIsing.Impl.RG
