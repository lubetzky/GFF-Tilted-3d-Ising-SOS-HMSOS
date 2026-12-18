-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioLastPreparation
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioCutoffCap
import TiltedIsing.Impl.RG.FiniteWindowStagedInitialRegularity
import all TiltedIsing.Impl.RG.FiniteWindowFixedPrefixUVSubjets

/-! # Marked seed prices after fixed-period removal of the UV cutoff -/

public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock
open scoped Topology SchwartzMap ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The finite-seed marked estimates pass to the signed UV potential
at the limit of the preparation ratios on that period. -/
theorem packet9SignedShell_seedJetPrices_of_cutoff
    (D : AdaptedInfraredCutoffData) {σ : ℝ≥0}
    (hBall : ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
      ∀ {k : ℕ} (w : Fin k → ℤˣ) (p : Fin k → ℤ × ℤ),
        Packet9UVPhysicalRescaledBallAt D L w p σ)
    (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ (packet7InitialRadius D / 2) * L)
    {m : ℕ} {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)}
    (hJ : Packet9FourierSupportedIn r J) (g H : ℝ) (hg : ‖(g : ℂ)‖₊ < σ)
    (z : ℂ) (hz : ‖z‖ ≤ 1/2) (B : ℕ → ℝ) :
    let w (M : ℕ) : Window := ⟨D,L,hL,M⟩
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let V (a : Fin m → ℂ) := gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L a
    let X (a : Fin m → ℂ) : PreparedCoords (w 0) := fun S =>
      (basis _).coord S (gmt20NativeShellInput P c L z (V a))
    Tendsto (fun M => zAt (w M) g 0) atTop (𝓝 z) →
    (∀ᶠ M : ℕ in atTop, 0 < jointStop (w M) ∧
      ∀ k, 0 < k → ∀ a : Fin k → Fin m,
        packet9PreparedJetMass (w M) g F (stagedSeminormOf (w M) H) 0 a ≤ B k) →
    (∀ p : OrderedFinpartition m, ∀ a : Fin p.length,
      let Y := iteratedFDeriv ℂ (p.partSize a) X 0 (fun i => Pi.single (p.emb a i) 1)
      Y ∈ PreparedTame (w 0) ∧ stagedSeminormOf (w 0) H 0 Y ≤ max 0 (B (p.partSize a))) := by
  intro w P c F V X hζ hCut p a
  let n := p.partSize a
  let v (i : Fin n) : Fin m → ℂ := Pi.single (p.emb a i) 1
  have hn : 0 < n := p.partSize_pos a
  have hFacts := packet9UV_supportedBallFacts D hL hJ (hBall hL hSide)
    (packet9InitialDensity D g) (g : ℂ) hg
  obtain ⟨⟨U,hU,hOpen,hNZ⟩, hPotential, -⟩ := hFacts
  have hNZ' : ∀ᶠ M : ℕ in atTop, ∀ t ∈ U,
      scalarPart (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
        (g : ℂ) F L (M : ℤ) t) ≠ 0 :=
    (tendsto_natCast_atTop_atTop (R := ℤ)).eventually hNZ
  have hV : AnalyticAt ℂ (fun (t : Fin m → ℂ) S => (basis _).coord S (V t)) 0 :=
    analyticAt_pi_iff.mpr hPotential
  have hField : 1 + z ≠ 0 := by
    intro he
    have h := norm_sub_le (1 + z) z
    rw [add_sub_cancel_right, norm_one, he, norm_zero, zero_add] at h
    linarith
  have hInv := (tendsto_const_nhds.add hζ).inv₀ hField
  have hJet := packet9_finiteWindow_fixedPeriodUVJets_tendsto_of_fourierSupported D hBall hL hSide
    hJ g hg p a
  apply packet9FixedPrefix_marked_price_of_cutoff_limit D L hL H (max 0 (B n))
    (le_max_left _ _) 0 (fun M => iteratedFDeriv ℂ n (packet9PreparedShellCoordinates (w M) g F 0) 0 v)
  · apply tendsto_pi_nhds.mpr
    intro S
    rw [packet9SignedShell_prepared_jet_coord (w 0) z hn v V S hV.contDiffAt]
    have h := (hInv.pow (S.card / 2)).mul ((tendsto_pi_nhds.mp hJet) S)
    refine h.congr' ?_
    filter_upwards [hNZ', hCut] with M hNZM hCutM
    let VM (t : Fin m → ℂ) := logNormalized (W (w M) g F 0 t)
    have hDiff : ContDiffAt ℂ n (fun (t : Fin m → ℂ) S => (basis _).coord S (VM t)) 0 := by
      apply AnalyticAt.contDiffAt
      apply analyticAt_pi_iff.mpr
      intro S
      have hWeight := gmt20SignedUVWeight_algCoordsAnalytic P packet7C3UVProfile c
        packet7Gaussian (g : ℂ) F L (M : ℤ)
      have hLog := packet9FixedPrefixCoordsLogNormalized hWeight (hNZM 0 hU)
      simpa only [VM, W, w, c, P, F] using hLog S
    have he := packet9SignedShell_prepared_jet_coord (w M) (zAt (w M) g 0) hn v VM S hDiff
    rw [show packet9PreparedShellCoordinates (w M) g F 0 = (fun t S =>
      (basis _).coord S (gmt20NativeShellInput P c L (zAt (w M) g 0) (VM t))) from by
        funext t S
        simp only [packet9PreparedShellCoordinates, if_pos hCutM.1]
        rfl]
    exact he.symm
  · filter_upwards [hNZ', hCut] with M hNZM hCutM
    have hvac : scalarPart (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian
        (g : ℂ) L M) ≠ 0 := by
      simpa only [gmt20SignedUVWeight_zero] using hNZM 0 hU
    refine ⟨(packet9PreparedStageZero_regular_of_uvVacuum (w M) g J hCutM.1 hvac).2 n v, ?_⟩
    exact (hCutM.2 n hn (p.emb a)).trans (le_max_right _ _)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
