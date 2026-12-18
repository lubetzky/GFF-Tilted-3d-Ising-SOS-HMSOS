-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingF54MatchedFlow
public import TiltedIsing.Impl.Transfer.LastModeMovingSampledInitial
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOuterReserve
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # Initialize the matched history with the compensated UV chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The three compensated ultraviolet errors initialize the bare chart
of the matched recursion. The representative shift preserves the
actual active-grid polynomial. A single size threshold works before
choosing the matched dispersion, character and quotient coordinates
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_f54Initial_of_compensatedOuterError
    (C : JetFlowConstants) (B₁ B₂ B₃ a₁ a₂ a₃ H sMin η δ rate : ℝ)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hH : 0 < H) (hsMin : 0 < sMin) (hη : 0 < η) (hδ : 0 < δ)
    (hrate : 0 < rate) (hr₁ : rate < a₁) (hr₂ : rate < a₂) (hr₃ : rate / Real.sqrt H < a₃) :
    ∃ N₀ : ℕ, ∀ {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ),
      let D := M.infrared
      let s := infraredScale D.shell 0
      let V := M.bulk.initialInteraction
      let g := M.bulk.normalizedShells
      let A := M.bulk.prescribedHistory
      let κ := C.κ / 2
      let hκ := half_pos C.κ_pos
      let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
      let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      sMin ≤ s →
      ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.shell.p),
      (∀ q, momentumNorm (D.A q) ≤ 2 * s → momentumNorm q ≤ W.radius) →
      W.radius ≤ jetEnlargedSamplingRadius D 0 →
      A.localCoefficients 0 = V.localReadout s →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ v z, ‖τ v z‖ = 1)
        {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ),
      let phase (a : Fin 4) :=
        ((if a.val % 2 = 0 then (τ (infraredLabelFlavor a))⁻¹
          else τ (infraredLabelFlavor a))).compAddMonoidHom Γ.subtype
      let hphase (n : ℕ) (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) (γ : Γ) :
          ‖phase (a i.succ).1 γ‖ = 1 := by
        dsimp only [phase, AddChar.compAddMonoidHom_apply]
        split_ifs
        · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
        · exact hτ _ _
      letI := jetF54SamplingKernel D
      let G := sourceRGIntegration D g
      let bare := G.flowInput D.shell A V 0
      ∀ (J : ℕ) (ε : ℝ),
      JetFlowTheorem1StatementWithSampling C (fun j => sourceRGShellPairing D (g j))
        D.shell A V J ε δ →
      ∀ (hV : V.FiniteAt κ C.ρ s) (N : ℕ), N₀ ≤ N →
      let raw := V.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
        hphase κ C.ρ s hκ.le hρ hs hV
      ∀ (X : FiniteVolumeJetChart Γ), WitnessGridChartBalanced X →
      ENNReal.ofReal ‖X - raw‖ ≤ ENNReal.ofReal ((s ^ 2)⁻¹ *
        (B₁ * Real.exp (-a₁ * Real.sqrt ((N : ℝ) / H)) +
          B₂ * Real.exp (-a₂ * Real.sqrt ((N : ℝ) / H)) + B₃ * Real.exp (-a₃ * (N : ℝ)))) →
      ∃ hbare : bare.FiniteAt κ C.ρ s,
        let bulk := bare.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
          hphase κ C.ρ s hκ.le hρ hs hbare
        let Y := X + (bulk - raw)
        let active := finiteVolumeAdaptedActiveModes D 0
          (fun i => finiteVolumeBBFGridMomentum Γ τ (grid i))
        let read := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active) ∘
          finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ C.ρ s
        WitnessGridChartBalanced Y ∧ read Y = read X ∧
          ‖Y - bulk‖ ≤ η * δ * Real.exp (-rate * Real.sqrt ((N : ℝ) / H)) := by
  obtain ⟨N₀, hN₀⟩ := lastMode_compensatedOuter_inputRadius_of_threeRates
    B₁ B₂ B₃ a₁ a₂ a₃ H sMin η δ rate hB₁ hB₂ hB₃ hH hsMin hη hδ hrate hr₁ hr₂ hr₃
  refine ⟨N₀, ?_⟩
  intro β w Dk M D s V g A κ hκ hρ hs hMin W hp hball hrad hlocal Γ finΓ τ hτ d grid
    phase hphase G bare J ε hflow hV N hN raw X hX herr
  letI := jetF54SamplingKernel D
  have hκC : κ ≤ C.κ := half_le_self C.κ_pos.le
  have htrim : (V.trim D.shell 0).FiniteAt κ C.ρ s :=
    ((V.trim D.shell 0).normAt_le_of_spatialWeight_le hs.le hκC).trans_lt
      ((hflow.1 0 (Nat.zero_le _)).trans_lt ENNReal.ofReal_lt_top)
  have hbare : bare.FiniteAt κ C.ρ s :=
    (JetKernel.localize_finiteAt _ _ _ _ _).add htrim hs.le
  have hraw : (sourceRGRemainder s V).FiniteAt κ C.ρ s :=
    hV.add ((JetKernel.localize_finiteAt _ _ _ _ _).smul (-1)) hs.le
  let A' : JetKernelPrescribedHistory :=
    ⟨fun j => { A.localCoefficients j with nu := fun v => 2 * (A.localCoefficients j).nu v },
      A.normalization⟩
  have hlocalUnits (l : JetLocalCoefficients) :
      { l with nu := fun v => (2 * l.nu v) / 2 } = l := by
    have hn : (fun v => (2 * l.nu v) / 2) = l.nu := by
      funext v
      ring
    rw [hn]
  have hA : criticalOuterHistory A' = A := by
    obtain ⟨L, z⟩ := A
    change JetKernelPrescribedHistory.mk
      (fun j => { L j with nu := fun v => (2 * (L j).nu v) / 2 }) z = _
    exact congrArg (fun f => JetKernelPrescribedHistory.mk f z) (funext fun j => hlocalUnits (L j))
  have hh : A'.localCoefficients 0 =
      V.localReadout (infraredScale (criticalHalfCutoff D).shell 0) := by
    rw [criticalHalfCutoff_scale, infraredScale_succ]
    have hsz : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hnu (x : ℂ) : 2 * (x / (s : ℂ)) = x / ((s / 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_ofNat]
      field_simp
    change { A.localCoefficients 0 with nu := fun v => 2 * (A.localCoefficients 0).nu v } =
      V.localReadout (s / 2)
    rw [hlocal]
    simp only [JetKernel.localReadout, hnu]
  have he : ‖X - raw‖ ≤ η * δ * Real.exp (-rate * Real.sqrt ((N : ℝ) / H)) :=
    (hN₀ M hMin Γ (fun _ a i => phase (a i.succ).1) hphase κ C.ρ
      hκ.le hρ hs hV N hN X herr ((V.normAt κ C.ρ s).toReal / δ)
      (by rw [div_mul_cancel₀ _ hδ.ne'])).1
  let W' : RenormalizedQuasiparticleInteraction :=
    { lattice := W.lattice
      balanced := W.balanced
      fermiPoint := D.shell.p
      radius := W.radius
      radius_pos := W.radius_pos
      separated := by simpa only [← hp] using W.separated }
  have hbare' : (G.flowInput D.shell (criticalOuterHistory A') V 0).FiniteAt κ C.ρ s := by
    simpa only [hA] using hbare
  have h := lastMode_sampledInitialChart_of_outerComparison Γ D W' rfl τ hτ grid hball hrad
    hκ hρ hs (JetKernel.LowEquivalent.refl W'.radius V) hV hV hraw htrim G A' hh X hX hbare'
  refine ⟨hbare, ?_⟩
  simpa only [hA, Function.comp_apply] using And.intro h.1 (And.intro h.2.1
    (h.2.2.trans_le he))

end TiltedIsing.Impl.Transfer
