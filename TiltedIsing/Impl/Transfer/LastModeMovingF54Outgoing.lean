-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingF54MatchedFlow
public import TiltedIsing.Impl.Transfer.LastModeMovingF54Winding
public import TiltedIsing.Impl.Transfer.LastModeMovingSampledShellReadout
import Mathlib.Tactic

/-! # The matched winding bound and the outgoing chart readout -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- Compare one physical sampled shell with the normalized output of the
matched flow. The trim and its restored local jet give the same outgoing
readout on the active grid. The winding estimate and the shift use a single
raw output and a single finite quotient input (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
-/
theorem lastMode_f54Outgoing_of_matchedInput
    (F : DressedDispersionSourceExactZeroFamily)
    (H B : ℝ) (hH : 0 < H) (hB : 0 < B) (C : JetFlowConstants)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C) :
    ∃ K rate : ℝ, 0 < K ∧ 0 < rate ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi → LastModeF54ShellBudgetAt M H B C →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → H ^ 2 / 4 ≤ (T.scale : ℝ) →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖θ z‖ = 1) →
      ∀ k : ℕ,
      let D := M.infrared
      let Z := M.bulk.referenceNormalization
      let z j := if j = 0 then 0 else Z j / Z (j - 1) - 1
      let shell := criticalCausalShells (criticalHalfCutoff D)
        (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) z Z false
      let g := M.bulk.normalizedShells
      let A := M.bulk.prescribedHistory
      let s := infraredScale D.shell k
      let t := infraredScale D.shell (k + 1)
      g = shell →
      A.normalization k = (Z (k + 1) : ℂ) / (Z k : ℂ) →
      B ≤ (T.scale : ℝ) * s →
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let κ := C.κ / 2
      let hκ := half_pos C.κ_pos
      let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      let ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
      let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
      let χ (l : JetLeg) := if l.1.val % 2 = 0 then
        (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
      let phase (n : ℕ) (b : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
        (χ (b j.succ)).compAddMonoidHom Γ.subtype
      ∀ (hτ : ∀ v x, ‖τ v x‖ = 1) (hphase : ∀ n b j γ, ‖phase n b j γ‖ = 1),
      ∀ {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
        (W : RenormalizedQuasiparticleInteraction) (ε R : ℝ), 0 ≤ R →
      letI := jetF54SamplingKernel D
      let G := sourceRGIntegration D g
      let V := M.bulk.initialInteraction
      let U := G.flowInput D.shell A V k
      let next := G.flowOutput D.shell A V k
      let I := G.irrelevantFlow D.shell A V (k + 1)
      JetFlowTheorem1StatementWithSampling C (fun j => sourceRGShellPairing D (g j))
        D.shell A V k ε δ →
      U.normAt C.κ C.ρ s ≤ ENNReal.ofReal R → (C.c₁ / C.cΓ) * R ≤ 1 →
      ∃ (hU : U.FiniteAt κ C.ρ s) (hnext : next.FiniteAt κ C.ρ t)
        (hI : I.FiniteAt κ C.ρ t),
        let incoming := U.periodizedChart Γ phase hphase κ C.ρ s hκ.le hρ hs hU
        let raw := next.periodizedChart Γ phase hphase κ C.ρ t hκ.le hρ ht hnext
        let loc := JetKernel.localize D.shell.p t (next.localReadout t)
        let shift := loc.periodizedChart Γ phase hphase κ C.ρ t hκ.le hρ ht
            (JetKernel.localize_finiteAt _ _ _ _ _) +
          I.periodizedChart Γ phase hphase κ C.ρ t hκ.le hρ ht hI - raw
        let active := finiteVolumeAdaptedActiveModes D (k + 1)
          (fun i => finiteVolumeBBFGridMomentum Γ τ (grid i))
        let o := ∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g k) κ C.ρ s C.cΓ hρ hs
          (A.normalization k) incoming r
        ‖witnessGridChartAlternating Γ τ hτ κ C.ρ t hρ ht o - raw‖ ≤
          K * R * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * t)) ∧
        WitnessGridChartBalanced shift ∧
        ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
          (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ C.ρ t shift) = 0 := by
  obtain ⟨K, rate, hK, hrate, hwind⟩ := lastMode_movingF54Shell_winding_of_inputBound F H B hH hB C hcalc
  refine ⟨K, rate, hK, hrate, ?_⟩
  intro a β δ w Dk M hP hcut hbudget T hshape hlarge θ hθ k D Z z shell g A s t hg hζ hstop
    Γ τ κ hκ hs ht hρ χ phase hτ hphase d grid W ε R hR G V U next I hflow hU hRsmall
  letI := jetF54SamplingKernel D
  have ht' : t = s / 2 := infraredScale_succ D.shell k
  have hnext_eq : next = (sourceRGGaussianStep D shell k U).normalize ((Z (k + 1) : ℂ) / Z k) := by
    change (sourceRGGaussianStep D g k U).normalize (A.normalization k) = _
    rw [hg, hζ]
  obtain ⟨hU', hnext', herror⟩ :=
    hwind a M hP hcut hbudget T hshape hlarge θ hθ k hstop hτ hphase U R hR hU hRsmall
  have hnext : next.FiniteAt κ C.ρ t := by
    rw [hnext_eq, ht']
    exact hnext'
  obtain ⟨hI, hshift⟩ := lastMode_sampledFlow_shift_on_outgoingGrid_of_theoremOne Γ D C k k le_rfl
    W τ hτ grid g A V ε δ κ C.ρ hκ hρ (half_le_self C.κ_pos.le) le_rfl hflow hnext
  refine ⟨hU', hnext, hI, ?_, hshift⟩
  let incoming := U.periodizedChart Γ phase hphase κ C.ρ s hκ.le hρ hs hU'
  let o := ∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g k) κ C.ρ s C.cΓ hρ hs
    (A.normalization k) incoming r
  change ‖witnessGridChartAlternating Γ τ hτ κ C.ρ t hρ ht o -
      next.periodizedChart Γ phase hphase κ C.ρ t hκ.le hρ ht hnext‖ ≤ _
  have he (x : ℝ) (hx : x = s / 2) (hxf : next.FiniteAt κ C.ρ x) :
      ‖witnessGridChartAlternating Γ τ hτ κ C.ρ x hρ (hx ▸ half_pos hs) o -
          next.periodizedChart Γ phase hphase κ C.ρ x hκ.le hρ (hx ▸ half_pos hs) hxf‖ ≤
        K * R * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * x)) := by
    subst x
    have hchart {L L' : JetKernel D.shell.p} (h : L = L')
        (hL : L.FiniteAt κ C.ρ (s / 2)) (hL' : L'.FiniteAt κ C.ρ (s / 2)) :
        L.periodizedChart Γ phase hphase κ C.ρ (s / 2) hκ.le hρ (half_pos hs) hL =
          L'.periodizedChart Γ phase hphase κ C.ρ (s / 2) hκ.le hρ (half_pos hs) hL' := by
      subst L'
      rfl
    rw [hchart hnext_eq hxf hnext']
    dsimp only [o]
    rw [hg, hζ]
    exact herror grid
  exact he t ht' hnext

end TiltedIsing.Impl.Transfer
