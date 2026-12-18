-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowJointShellAnalytic
public import TiltedIsing.Impl.RG.UVPhysicalPeriodBall
public import TiltedIsing.Impl.RG.ReferenceTerminalTailSmall
public import TiltedIsing.Impl.RG.ReferenceTerminalTailClause
import TiltedIsing.Impl.RG.UVScalarSliceDerivative

/-! # The zero-amplitude UV input of the signed shell limit -/

public section

open Filter
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Grassmann TwoBlock

/-- The anchored tests on the native ball are admissible inputs for the
fixed-period UV coordinate and ordered-subjet limits. -/
theorem packet8CoupledProfiles_fourierSupported_of_wardTest
    {r : ℝ} {ψ : ℝ × ℝ → ℝ} {J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)}
    (h : Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂) (a b : Bool) :
    Packet9FourierSupportedIn r (packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂) := by
  have hPair : (J₁, J₂) ∈ packet9FourierSupportedPairs r :=
    packet8TestPairs_subset_fourierSupportedPairs r ⟨ψ, h⟩
  exact packet9FourierSupportedIn_labelled hPair a b

/-- The zero-source slice of the physical ball gives the vacuum guard
and the actual constant coordinate jet of the finite-window UV germ. -/
theorem selectedFiniteWindow_uvValue_tendsto_of_physicalBall
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L) {R : ℝ≥0}
    (hBall : Packet9UVPhysicalRescaledBallAt D L
      (Fin.elim0 : Fin 0 → ℤˣ) (Fin.elim0 : Fin 0 → ℤ × ℤ) R)
    (hg : ‖(g : ℂ)‖₊ < R)
    {m : ℕ} (F : Fourier m) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let w (M : ℕ) : Window := ⟨D,L,hL,M⟩
    let uM M t : UVCoords c L := fun S => (basis _).coord S (logNormalized (W (w M) g F 0 t))
    let u t : UVCoords c L := fun S => (basis _).coord S
      (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L t)
    (∀ᶠ M in atTop, scalarPart (W (w M) g F 0 0) ≠ 0) ∧
    Tendsto (fun M => uM M 0) atTop (𝓝 (u 0)) := by
  classical
  intro c P w uM u
  obtain ⟨δ, _, B, hVac, hSeries⟩ := hBall
  let E := ℂ × (Fin 0 → ℂ)
  let x : E := (g, 0)
  let J : Fourier 0 := fun i => packet8UVPlaneWave L (Fin.elim0 i) (packet8UVTransfer D L (Fin.elim0 i))
  let V (N : ℤ) (y : E) :=
    gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian y.1 J L N ((δ : ℂ) • y.2)
  let V₀ (N : ℤ) :=
    gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g F L N 0
  have hx : ‖x‖₊ < R := by
    change ‖((g : ℂ), (0 : Fin 0 → ℂ))‖₊ < R
    rwa [Prod.nnnorm_def, nnnorm_zero, max_eq_left zero_le]
  have hx' : x ∈ Metric.eball 0 (R : ℝ≥0∞) := by
    apply mem_eball_zero_iff.mpr
    simpa only [enorm_eq_nnnorm, ENNReal.coe_lt_coe] using hx
  have hV (N : ℤ) : V N x = V₀ N := by
    change gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g J L N
      ((δ : ℂ) • (0 : Fin 0 → ℂ)) = V₀ N
    simp only [smul_zero, V₀, gmt20SignedUVWeight_zero]
  have hVac' : ∀ᶠ N : ℤ in atTop, scalarPart (V₀ N) ≠ 0 :=
    hVac.mono fun N hN => (hV N) ▸ hN x hx'
  have hNat := (tendsto_natCast_atTop_atTop : Tendsto (fun M : ℕ => (M : ℤ)) atTop atTop)
  refine ⟨hNat.eventually hVac', tendsto_pi_nhds.mpr fun S => ?_⟩
  have hCoord : u 0 S = limUnder atTop (fun N : ℤ => (basis _).coord S (logNormalized (V₀ N))) := by
    change (basis _).coord S (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L 0) = _
    unfold gmt20SignedUVPotential
    rw [map_sum, Finset.sum_eq_single S]
    · simp [Module.Basis.coord_apply, V₀]
    · intro Q _ hQ
      simp [Module.Basis.coord_apply, Ne.symm hQ]
    · simp
  rw [hCoord]
  have hs : Tendsto (fun N : ℤ => (basis _).coord S (logNormalized (V₀ N))) atTop
      (𝓝 (limUnder atTop (fun N : ℤ => (basis _).coord S (logNormalized (V₀ N))))) := by
    by_cases hS : S = ∅
    · subst S
      have hzero : Tendsto (fun N : ℤ => (basis _).coord ∅ (logNormalized (V₀ N))) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (hVac'.mono fun N hN => (scalarPart_logNormalized hN).symm)
      rw [hzero.limUnder_eq]
      exact hzero
    · obtain ⟨hSum, qN, q, hBound, hLim, hN, hQ⟩ := hSeries S
      let f (N : ℤ) (y : E) := (basis _).coord S (logNormalized (V N y))
      have hN' : ∀ᶠ N : ℤ in atTop, HasFPowerSeriesOnBall (f N) (qN N) 0 R := by
        simpa only [f, V, J, ite_eq_right hS] using hN
      have hQ' : HasFPowerSeriesOnBall (fun y => limUnder atTop fun N => f N y) q 0 R := by
        simpa only [f, V, J, ite_eq_right hS] using hQ
      have h := packet9UV_mixedDerivative_slice_tendsto_of_jointSeries
        (fN := f) (f := fun y => limUnder atTop fun N => f N y)
        (m := 0) hx 0 (B S) hSum hBound hLim hN' hQ'
      simpa only [gmt20MixedDerivative, iteratedFDeriv_zero_apply, zero_apply, add_zero, f, hV] using h
  exact hs.comp hNat

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
