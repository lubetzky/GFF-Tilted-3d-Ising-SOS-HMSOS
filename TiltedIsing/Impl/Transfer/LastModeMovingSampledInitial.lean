-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSampledShift
public import TiltedIsing.Impl.RG.JetKernelFlow
public import TiltedIsing.Impl.RG.CriticalFlowCausalOuterChart
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridHistory
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumBulkCorrection
import Mathlib.Tactic

/-! # Replacing the compensated ultraviolet chart at the bare annulus -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Match the compensated initial torus chart to the sampled planar
`flowInput` at the bare annulus. Restore the bare local readout and
carry the sampling shift into the initial torus representative. This
preserves both its exponent on the outer cutoff and the original
ultraviolet comparison error (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledInitialChart_of_outerComparison
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData)
    (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.shell.p)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (hball : ∀ q, momentumNorm (D.A q) ≤ 2 * infraredScale D.shell 0 →
      momentumNorm q ≤ W.radius)
    (hR : W.radius ≤ jetEnlargedSamplingRadius D 0)
    {κ ρ s : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    {U V : JetKernel W.fermiPoint}
    (h : U.LowEquivalent W.radius V) (hU : U.FiniteAt κ ρ s) (hV : V.FiniteAt κ ρ s)
    (hraw : (sourceRGRemainder (infraredScale D.shell 0) U).FiniteAt κ ρ s)
    (htrim : letI : JetSamplingKernel := jetF54SamplingKernel D
      (V.trim D.shell 0).FiniteAt κ ρ s)
    (G : JetKernelIntegration W.fermiPoint) (H : JetKernelPrescribedHistory)
    (hlocal : H.localCoefficients 0 = U.localReadout (infraredScale (criticalHalfCutoff D).shell 0))
    (X : FiniteVolumeJetChart Γ) (hX : WitnessGridChartBalanced X) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let phase (a : Fin 4) : AddChar Γ ℂ :=
      ((if a.val % 2 = 0 then (τ (infraredLabelFlavor a))⁻¹ else
        τ (infraredLabelFlavor a))).compAddMonoidHom Γ.subtype
    let hphase (n : ℕ) (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) (γ : Γ) :
        ‖phase (a i.succ).1 γ‖ = 1 := by
      dsimp only [phase, AddChar.compAddMonoidHom_apply]
      split_ifs
      · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
      · exact hτ _ _
    let read := finiteVolumeBBFGridChartPolynomial Γ W.fermiPoint τ grid κ ρ s
    let jscale := infraredScale D.shell 0
    let loc := JetKernel.localize W.fermiPoint jscale (U.localReadout jscale)
    let hloc : loc.FiniteAt κ ρ s :=
      (JetKernel.localize_isOnsite _ _ _).finiteAt_of_degree_bound 4
        (JetKernel.localize_value_eq_zero_of_four_lt _ _ _) κ ρ s
    let bare := G.flowInput D.shell (criticalOuterHistory H) V 0
    ∀ hbare : bare.FiniteAt κ ρ s,
    let sampled := bare.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
      hphase κ ρ s hκ.le hρ hs hbare
    let raw := U.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
      hphase κ ρ s hκ.le hρ hs hU
    let Y := X + (sampled - raw)
    let active := finiteVolumeAdaptedActiveModes D 0
      (fun i => finiteVolumeBBFGridMomentum Γ τ (grid i))
    let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    WitnessGridChartBalanced Y ∧ E (read Y) = E (read X) ∧
      ‖Y - sampled‖ = ‖X - raw‖ := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  intro phase hphase read s₀ loc hloc bare hbare sampled raw Y active E
  have he : loc.add (V.trim D.shell 0) = bare := by
    dsimp only [loc, s₀, bare, JetKernelIntegration.flowInput,
      JetKernelIntegration.irrelevantFlow]
    have hout := criticalOuterHistory_localize D H 0
    rw [← hp, hlocal, criticalHalfCutoff_scale, infraredScale_succ] at hout
    rw [hout]
    have hscale : (infraredScale D.shell 0 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos D.shell.dStar.property (by positivity)).ne'
    unfold JetKernel.localize
    simp only [JetKernel.localReadout, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hmul (x : ℂ) : (infraredScale D.shell 0 : ℂ) *
        (x / (infraredScale D.shell 0 : ℂ)) =
        ((infraredScale D.shell 0 : ℂ) / 2) * (x / ((infraredScale D.shell 0 : ℂ) / 2)) := by
      field_simp
    simp only [hmul]
  have hsampled : sampled =
      loc.periodizedChart Γ (fun _ a i => phase (a i.succ).1) hphase κ ρ s hκ.le hρ hs hloc +
        (V.trim D.shell 0).periodizedChart Γ (fun _ a i => phase (a i.succ).1)
          hphase κ ρ s hκ.le hρ hs htrim := by
    let chart (K : {K : JetKernel W.fermiPoint // K.FiniteAt κ ρ s}) :=
      K.val.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
        hphase κ ρ s hκ.le hρ hs K.property
    calc
      sampled = chart ⟨loc.add (V.trim D.shell 0), he.symm ▸ hbare⟩ := by
        change chart ⟨bare, hbare⟩ = _
        exact congrArg chart (Subtype.ext he.symm)
      _ = _ := witnessLastMode_periodizedChart_add loc (V.trim D.shell 0) Γ
        (fun _ a i => phase (a i.succ).1) hphase κ ρ s hκ.le hρ hs hloc htrim (he.symm ▸ hbare)
  have hshift : WitnessGridChartBalanced (sampled - raw) ∧ E (read (sampled - raw)) = 0 := by
    rw [hsampled]
    exact lastMode_sampledTrim_shift_on_cutoff Γ D 0 W hp τ hτ grid hball hR hκ hρ hs
      h hU hV hraw htrim
  refine ⟨hX.add hshift.1, ?_, ?_⟩
  · change E (read (X + (sampled - raw))) = E (read X)
    rw [show read (X + (sampled - raw)) = read X + read (sampled - raw) from
      finiteVolumeBBFGridChartPolynomial_add Γ W.fermiPoint τ grid κ ρ s _ _,
      map_add, hshift.2, add_zero]
  · congr 1
    dsimp only [Y]
    abel

end TiltedIsing.Impl.Transfer
