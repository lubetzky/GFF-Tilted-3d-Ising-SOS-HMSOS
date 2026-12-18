-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChart
import TiltedIsing.Impl.RG.JetKernelTrimAssembly
import Mathlib.Tactic

/-! # The prescribed local correction in the vacuum comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The periodized chart respects addition of finite-norm planar kernels
at common spatial and field weights. -/
theorem witnessLastMode_periodizedChart_add {p : Fin 2 → ℝ × ℝ}
    (K L : JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
    (hτ : ∀ n a j γ, ‖τ n a j γ‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hKL : (K.add L).FiniteAt κ ρ s) :
    (K.add L).periodizedChart Γ τ hτ κ ρ s hκ hρ hs hKL =
      K.periodizedChart Γ τ hτ κ ρ s hκ hρ hs hK +
        L.periodizedChart Γ τ hτ κ ρ s hκ hρ hs hL := by
  apply lp.ext
  funext i
  obtain ⟨n, a, x⟩ := i
  let W : ℂ := finiteVolumeJetChartWeight Γ κ ρ s ⟨n, a, x⟩
  change W * (K.add L).periodizedRelativeRow Γ (n + 1) a (τ n a) x =
    W * K.periodizedRelativeRow Γ (n + 1) a (τ n a) x +
      W * L.periodizedRelativeRow Γ (n + 1) a (τ n a) x
  rw [← mul_add]
  apply congrArg (W * ·)
  have hKrow := (K.periodizedRelativeRow_summable Γ n a (τ n a) (hτ n a) x hκ hρ hs hK).of_norm
  have hLrow := (L.periodizedRelativeRow_summable Γ n a (τ n a) (hτ n a) x hκ hρ hs hL).of_norm
  simpa only [JetKernel.periodizedRelativeRow, finiteVolumeRelativePeriodization, JetKernel.add,
    mul_add] using hKrow.tsum_add hLrow

/-- At a fixed shell, subtracting the chart of the exact planar
source-free input from the incoming grid chart cancels the shared
periodized local correction. Thus the prefix estimate for the
integrated chart also controls the incoming vacuum error
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_sourceFreeInput_chartError
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p) (j : ℕ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
    (hτ : ∀ n a i γ, ‖τ n a i γ‖ = 1)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (U : FiniteVolumeJetChart Γ) :
    let s := infraredScale D.shell j
    ∀ hs : 0 < s,
    let integrated := sourceRGIntegratedKernel D shells H V₀ j
    let localCorrection := (JetKernel.localize D.shell.p s (H.localCoefficients j)).add
      ((JetKernel.localize D.shell.p s (integrated.localReadout s)).smul (-1))
    ∀ (hIntegrated : integrated.FiniteAt κ ρ s)
      (hCorrection : localCorrection.FiniteAt κ ρ s)
      (hFull : (sourceRGLiteralSourceFreeInput D shells H V₀ j).FiniteAt κ ρ s),
      let chart := fun (K : JetKernel D.shell.p) (h : K.FiniteAt κ ρ s) =>
        K.periodizedChart Γ τ hτ κ ρ s hκ hρ hs h
      U + chart localCorrection hCorrection -
          chart (sourceRGLiteralSourceFreeInput D shells H V₀ j) hFull =
        U - chart integrated hIntegrated := by
  intro s hs integrated localCorrection hi hc hf chart
  have hInput : sourceRGLiteralSourceFreeInput D shells H V₀ j = integrated.add localCorrection := by
    apply JetKernel.ext_value
    funext n a x
    simp only [sourceRGLiteralSourceFreeInput, sourceRGRemainder, localCorrection, s, integrated,
      JetKernel.add, JetKernel.smul]
    abel
  have hsum : (integrated.add localCorrection).FiniteAt κ ρ s := hInput ▸ hf
  have hchart : chart (sourceRGLiteralSourceFreeInput D shells H V₀ j) hf =
      chart integrated hi + chart localCorrection hc := by
    calc
      _ = chart (integrated.add localCorrection) hsum := by
        have h : (⟨sourceRGLiteralSourceFreeInput D shells H V₀ j, hf⟩ :
            {K : JetKernel D.shell.p // K.FiniteAt κ ρ s}) =
            ⟨integrated.add localCorrection, hsum⟩ := Subtype.ext hInput
        exact congrArg (fun K => chart K.val K.property) h
      _ = _ := witnessLastMode_periodizedChart_add integrated localCorrection Γ τ hτ
        κ ρ s hκ hρ hs hi hc hsum
  rw [hchart]
  abel

end TiltedIsing.Impl.Transfer
