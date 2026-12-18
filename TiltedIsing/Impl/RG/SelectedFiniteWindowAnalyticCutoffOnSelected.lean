-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalShellCutoff
public import TiltedIsing.Impl.RG.FiniteWindowTelescopeStep
public import TiltedIsing.Impl.RG.FiniteWindowStagedChecklist
import TiltedIsing.Impl.RG.FiniteWindowFixedPrefixUVJets
import TiltedIsing.Impl.RG.SignedShellScalarAnalytic
import TiltedIsing.Impl.RG.FiniteWindowFixedPrefixSignedOnSelected
import TiltedIsing.Impl.RG.SelectedFiniteWindowUVValueFromPhysicalBall
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary

/-! # Analytic cutoff on the selected physical windows -/

public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open Packet7R1 GMT20Parameters TwoBlock
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The physical telescope supplies the finite-cutoff analytic germ
for the mixed derivative limit on the actual signed prefix. -/
theorem packet9PhysicalShell_analytic_cutoff_of_telescope
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L) (j : ℕ)
    {R : ℝ≥0} (hBall : ∀ {L' : ℝ}, 0 < L' → 1 ≤ (packet7InitialRadius D / 2) * L' →
      ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ),
        Packet9UVPhysicalRescaledBallAt D L' w p R)
    (hSide : 1 ≤ (packet7InitialRadius D / 2) * L) (hg : ‖(g : ℂ)‖₊ < R)
    {m : ℕ} {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)}
    (hJ : Packet9FourierSupportedIn r J)
    (z : ℕ → ℂ) (hRatio : ∀ k ≤ j, ‖z k‖ ≤ 1/2)
    (hz : ∀ k ≤ j, Tendsto (fun N => zAt (⟨D,L,hL,N⟩ : Window) g k) atTop (𝓝 (z k))) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
    (∀ k ≤ j, scalarPart (integrate (P.shellCovariance c L k (z k))
      (gmt20NativeShellInput P c L (z k)
        (gmt20SignedPotential P packet7C3UVProfile c packet7Gaussian g z F k L 0))) ≠ 0) →
    (∀ᶠ N : ℕ in atTop, j < jointStop (w N) ∧ Packet9TelescopeRegularity (w N) g F (jointStop (w N))) →
    AnalyticAt ℂ (gmt20SignedShellScalar P packet7C3UVProfile c packet7Gaussian g z F j L) 0 ∧
    (∀ᶠ N : ℕ in atTop, AnalyticAt ℂ (shell (w N) g F j) 0) ∧
    Tendsto (fun N => gmt20MixedDerivative (shell (w N) g F j)) atTop
      (𝓝 (gmt20MixedDerivative (gmt20SignedShellScalar P packet7C3UVProfile c packet7Gaussian g z F j L))) := by
  intro c P F w hVac hReg
  have hUV := (packet9UV_supportedBallFacts D hL hJ (fun {n} w p => hBall hL hSide w p)
    (packet9InitialDensity D g) (g : ℂ) hg).2.1
  refine ⟨gmt20SignedShellScalar_analyticAt_of_uvCoords_and_vacua P packet7C3UVProfile c packet7Gaussian
    (g : ℂ) z F L j hUV hVac,?_,?_⟩
  · filter_upwards [hReg] with N hN
    exact packet9_shell_analytic_of_vacuum (w N) g F j
      (fun k hk => hN.2.vacuum k (hk.trans (Nat.succ_le_of_lt hN.1)))
  · exact packet9ShellReadout_tendsto_of_physicalBall_and_signedPrefix D g L hL j hBall hSide hg hJ z hRatio hz hVac

/-- The cutoff-free prefix vacua come from the same ordinary cap and UV
limit as the moving ratios. This gives the analytic cutoff passage
for each tested physical shell. -/
theorem packet9_selectedAnalyticCutoff_of_cap_and_telescope
    {Ws : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember Ws support s b) :
    ∃ t₀ > (0 : ℝ), ∀ (i : Ws.weights × DressedSourceParameter s.val b) (g : ℝ)
      {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ)
      (Z : ℕ → ℝ → ℂ) (H κ t : ℝ) {R : ℝ≥0} {r : ℝ},
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Q := packet7C3Parameters D
      let F := packet9BareProfileFourier J (packet9InitialDensity D g)
      let value L := gmt20SignedShellScalar Q packet7C3UVProfile c packet7Gaussian
        (g : ℂ) (fun k => Z k L) F j L
      20 * Real.sqrt stagedWordConst ≤ H → 0 ≤ κ → t ≤ t₀ →
      (∀ {L : ℝ}, 0 < L → 1 ≤ (c/2)*L →
        ∀ {n : ℕ} (ω : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ),
          Packet9UVPhysicalRescaledBallAt D L ω p R) →
      ‖(g : ℂ)‖₊ < R → Packet9FourierSupportedIn r J →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
        StagedStepGuards ⟨D,L,hL,M⟩ g) →
      Packet9StagedOrdinaryCap D g J H κ t →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
        let w : Window := ⟨D,L,hL,M⟩
        Packet9TelescopeRegularity w g F (jointStop w)) →
      (∀ k, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun M : ℕ => zAt ⟨D,L,hL,M⟩ g k) atTop (𝓝 (Z k L))) →
      ∀ᶠ L : ℝ in atTop, AnalyticAt ℂ (value L) 0 ∧ ∀ hL : 0 < L,
        (∀ᶠ M : ℕ in atTop, AnalyticAt ℂ (shell ⟨D,L,hL,M⟩ g F j) 0) ∧
        Tendsto (fun M : ℕ => gmt20MixedDerivative (shell ⟨D,L,hL,M⟩ g F j))
          atTop (𝓝 (gmt20MixedDerivative (value L))) := by
  obtain ⟨t₀,ht₀,HSigned⟩ := packet9FixedPrefix_signedGuards_on_selected_of_uvValue_and_ordinaryCap P
  refine ⟨t₀,ht₀,?_⟩
  intro i g m J j Z H κ t R r D c Q F value hH hκ ht hBall hg hJ hGuards hCap hTel hCut
  have hCut' : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ k < j+1,
      Tendsto (fun M : ℕ => zAt ⟨D,L,hL,M⟩ g k) atTop (𝓝 (Z k L)) := by
    have HCut := (eventually_all_finset (Finset.range (j+1))).mpr (fun k _ => hCut k)
    exact HCut.mono fun L hL hp k hk => hL k (Finset.mem_range.mpr hk) hp
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ (c/2)*L :=
    ((tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr tendsto_id).eventually_ge_atTop 1
  have hVac : Packet9JointStopVacua D g J :=
    hTel.mono fun _ hL hpos => (hL hpos).mono fun _ hM => hM.vacuum
  have hSigned := HSigned i g J (j+1) Z H κ t hH hκ ht hGuards hCap hVac (by
    filter_upwards [hCut',hSide] with L hCutL hSideL hL
    have hUV := (selectedFiniteWindow_uvValue_tendsto_of_physicalBall D g L hL
      (hBall hL hSideL Fin.elim0 Fin.elim0) hg F).2
    exact ⟨fun S => (tendsto_pi_nhds.mp hUV) S,hCutL hL⟩)
  filter_upwards [hSigned,hCut',hSide,hTel,eventually_gt_atTop (0 : ℝ),
    packet8_fixedShell_eventually_lt_jointStop D j] with L hSL hZ hSideL hTL hL hStop
  have h := packet9PhysicalShell_analytic_cutoff_of_telescope D g L hL j
    hBall hSideL hg hJ (fun k => Z k L) (fun k hk => (hSL k (Nat.lt_succ_of_le hk)).1)
    (fun k hk => hZ hL k (Nat.lt_succ_of_le hk)) (fun k hk => (hSL k (Nat.lt_succ_of_le hk)).2)
    (by filter_upwards [hTL hL] with M hM; exact ⟨hStop hL M,hM⟩)
  exact ⟨h.1,fun _ => h.2⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
