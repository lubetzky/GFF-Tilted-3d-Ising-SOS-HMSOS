-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceCutoff
public import TiltedIsing.Impl.RG.UVSupportedProfilePeriod
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioLastPreparation
import TiltedIsing.Impl.RG.FiniteWindowFixedPrefixUVSubjets
import TiltedIsing.Impl.RG.SelectedFiniteWindowUVValueFromPhysicalBall
import TiltedIsing.Impl.RG.SignedShellScalarAnalytic
import TiltedIsing.Impl.RG.FiniteWindowMarkedPeriodTestBounds

/-! # The fixed-period signed read on the transported ratio ball -/

public section

open Filter MeasureTheory Metric TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The transported ball supplies every vacuum guard for the UV limit of
the actual signed mixed read, since the cutoff-limit ratios eventually lie
in that ball. This passage is taken at each fixed period on that tail. -/
theorem packet9MarkedCutoffFree_read_tendsto_of_ratioBall
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (Z : ℕ → ℝ → ℂ)
    {r δ B : ℝ} {σ : ℝ≥0} (hJ : Packet9FourierSupportedIn r J) (hg : ‖(g : ℂ)‖₊ < σ)
    (hPhysical : ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
      ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ), Packet9UVPhysicalRescaledBallAt D L w p σ)
    (hBall : Packet9SignedShellUniformRatioBall D g J j δ B)
    (hZ : ∀ k ≤ j, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k)))
    (hCut : ∀ k ≤ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      Tendsto (fun N => zAt (⟨D,L,hL,N⟩ : Window) g k) atTop (𝓝 (Z k L))) :
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      AnalyticAt ℂ (packet9MarkedCutoffFreeShell D g Z J j L) 0 ∧
      Tendsto (fun N => gmt20MixedDerivative
        (shell ⟨D,L,hL,N⟩ g (packet9BareProfileFourier J (packet9InitialDensity D g)) j))
        atTop (𝓝 (gmt20MixedDerivative (packet9MarkedCutoffFreeShell D g Z J j L))) := by
  let c := packet7InitialRadius D
  let Q := packet7C3Parameters D
  let F := packet9BareProfileFourier J (packet9InitialDensity D g)
  let z₀ (k : Fin (j+1)) := nativeStepRatio D (g : ℂ) k
  let z (L : ℝ) (k : Fin (j+1)) := Z k L
  let extend (v : Fin (j+1) → ℂ) (k : ℕ) := v ⟨min k j, by omega⟩
  obtain ⟨hδ, hGuard⟩ := hBall
  have hz : Tendsto z atTop (𝓝 z₀) :=
    tendsto_pi_nhds.mpr fun k => hZ k (Nat.le_of_lt_succ k.isLt)
  have hCutAll := Filter.eventually_all.2
    (fun k : Fin (j+1) => hCut k (Nat.le_of_lt_succ k.isLt))
  have hSide := ((tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr
    tendsto_id).eventually_ge_atTop 1
  filter_upwards [hGuard, hz.eventually_mem (ball_mem_nhds _ hδ), hCutAll, hSide]
    with L hGuardL hzL hCutL hSideL hL
  obtain ⟨hUV, hBallL⟩ := hGuardL
  obtain ⟨hRatio, hVac, _⟩ := hBallL (z L) hzL
  have he (k : ℕ) (hk : k ≤ j) : extend (z L) k = Z k L := congrArg (fun k => Z k L) (min_eq_left hk)
  have hVac' (k : ℕ) (hk : k ≤ j) : scalarPart (integrate (Q.shellCovariance c L k (Z k L))
      (gmt20NativeShellInput Q c L (Z k L)
        (gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g
          (fun k => Z k L) F k L 0))) ≠ 0 := by
    have h := hVac k hk
    change scalarPart (integrate (Q.shellCovariance c L k (extend (z L) k))
      (gmt20NativeShellInput Q c L (extend (z L) k)
        (gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g
          (extend (z L)) F k L 0))) ≠ 0 at h
    rwa [he k hk, gmt20SignedPotential_congr_ratios_before Q c (g : ℂ) F k L 0
      (fun l hl => he l (hl.le.trans hk))] at h
  have hUVv := selectedFiniteWindow_uvValue_tendsto_of_physicalBall D g L hL
    (hPhysical hL hSideL Fin.elim0 Fin.elim0) hg F
  refine ⟨gmt20SignedShellScalar_analyticAt_of_uvCoords_and_vacua Q packet7C3UVProfile
    c packet7Gaussian g (fun k => Z k L) F L j (analyticAt_pi_iff.mp hUV) hVac', ?_⟩
  exact shell_tendsto_of_uvJets_and_signedVacua D g L hL j F (fun k => Z k L)
    (fun k hk => hRatio ⟨k, Nat.lt_succ_of_le hk⟩) hVac'
    (fun k hk => hCutL ⟨k, Nat.lt_succ_of_le hk⟩ hL) hUVv.1 hUV hUVv.2
    (packet9_finiteWindow_fixedPeriodUVJets_tendsto_of_fourierSupported D hPhysical hL hSideL hJ g hg)

/-- A priced signed finite-window occurrence read passes to the analytic
cutoff-free shell on the period tail where the moving ratios lie in the
transported ball. The fixed-period read uses the original product test. -/
theorem packet9MarkedCutoffFree_read_hasSum_of_ratioBall
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (Z : ℕ → ℝ → ℂ)
    {r δ B : ℝ} {σ : ℝ≥0} (hJ : Packet9FourierSupportedIn r J) (hg : ‖(g : ℂ)‖₊ < σ)
    (hPhysical : ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
      ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ), Packet9UVPhysicalRescaledBallAt D L w p σ)
    (hBall : Packet9SignedShellUniformRatioBall D g J j δ B)
    (hZ : ∀ k ≤ j, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k)))
    (hCut : ∀ k ≤ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      Tendsto (fun N => zAt (⟨D,L,hL,N⟩ : Window) g k) atTop (𝓝 (Z k L)))
    (U : (Fin m → Bool) → ℝ → ℕ → SelectedPlaneWords)
    (V : (Fin m → Bool) → ℝ → SelectedPlaneWords)
    (e : Packet9MarkedOccurrence m → ℝ≥0∞) (he : (∑' o, e o) ≠ ⊤) :
    let limit (L : ℝ) (o : Packet9MarkedOccurrence m) :=
      packet9MarkedPeriodOccurrence D anchor j (Z j) L (V o.1 L) o
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
      let row (N : ℕ) (o : Packet9MarkedOccurrence m) :=
        packet9MarkedPeriodOccurrence D anchor j (fun _ => zAt (w N) g j) L (U o.1 L N) o
      (∀ o, (limit L o).variation Set.univ ≤ e o) ∧
      (∀ᶠ N in atTop, ∀ o, (row N o).variation Set.univ ≤ e o) ∧
      (∀ o, Tendsto (fun N => VectorMeasure.etvDist (row N o) (limit L o)) atTop (𝓝 0)) ∧
      ∀ᶠ N in atTop, HasSum (fun o => ∫ᵛ x, packet9MarkedOccurrenceTest D anchor J L o x
        ∂[ContinuousLinearMap.mul ℝ ℂ; row N o])
        (gmt20MixedDerivative (shell (w N) g (packet9BareProfileFourier J (packet9InitialDensity D g)) j))) →
    ∀ᶠ L : ℝ in atTop, AnalyticAt ℂ (packet9MarkedCutoffFreeShell D g Z J j L) 0 ∧
      HasSum (fun o => ∫ᵛ x, packet9MarkedOccurrenceTest D anchor J L o x
        ∂[ContinuousLinearMap.mul ℝ ℂ; limit L o])
        (gmt20MixedDerivative (packet9MarkedCutoffFreeShell D g Z J j L)) := by
  intro limit hRows
  obtain ⟨C, hC, hTest⟩ := packet9MarkedPeriodTest_eventually_bounded_measurable D anchor J hJ
  have hRead := packet9MarkedCutoffFree_read_tendsto_of_ratioBall D g J j Z hJ hg hPhysical hBall hZ hCut
  filter_upwards [hRows, hTest, hRead, eventually_gt_atTop (0 : ℝ)] with L hRowsL hTestL hReadL hL
  obtain ⟨hLimit, hPrice, hDiff, hFinite⟩ := hRowsL hL
  exact ⟨(hReadL hL).1,
    packet9MarkedCutoffFree_read_hasSum_of_windowOccurrences D g Z anchor J j L hL
      (fun χ => U χ L) (fun χ => V χ L) e he C hC hTestL hLimit hPrice hDiff hFinite (hReadL hL).2⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
