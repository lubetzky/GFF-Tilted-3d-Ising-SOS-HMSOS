-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVSupportedProfilePeriod
public import TiltedIsing.Impl.RG.FiniteWindowHistory
import TiltedIsing.Impl.RG.UVFiniteProfileReadout
import Mathlib.Tactic

/-! # Fixed-period UV coordinate jets for the finite-window initial term

For a fixed physical period, the cutoff-removed finite-window UV logarithm converges jointly on
all nonempty exterior coordinates to the corresponding coordinates of the signed UV potential.
The period stays as a parameter in the limit, so this result can be used before taking the outer
period limit. The coupling radius is a parameter `σ` of the uniform-in-the-period physical ball
(`Packet9UVPhysicalRescaledBallAt`), chosen before the period and before the profiles; no
radius depends on either (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]).
-/

@[expose] public section

open Filter
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters
open scoped NNReal ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- Period-uniform source facts at a fixed period `L` and fixed profiles `J`, read off the
physical rescaled ball of radius `σ`: for every density calibration `d` and every coupling `g` of
norm below `σ`, (i) the finite signed UV weight has nonvanishing scalar part on a neighbourhood
of zero in the source amplitudes, eventually in the integer cutoff; (ii) every coordinate of the
signed UV potential is analytic at zero in the source amplitudes; (iii) mixed differentiation of
every nonempty exterior coordinate commutes with the cutoff limit. The ball hypothesis is the one: its radius `σ` is fixed before `L` and before the profiles. -/
theorem packet9UV_supportedBallFacts
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    {m : ℕ} {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)}
    (hJ : Packet9FourierSupportedIn r J) {σ : ℝ≥0}
    (H : ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ),
      Packet9UVPhysicalRescaledBallAt D L w p σ)
    (d : ℤˣ → ℂ) (g : ℂ) (hg : ‖g‖₊ < σ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let F := packet9BareProfileFourier J d
    (∃ U : Set (Fin m → ℂ), 0 ∈ U ∧ IsOpen U ∧ ∀ᶠ N : ℤ in atTop, ∀ t ∈ U,
      scalarPart (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g F L N t) ≠ 0) ∧
    (∀ S : Finset (Fin (4 * irDim c L)), AnalyticAt ℂ (fun t => (basis _).coord S
      (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L t)) 0) ∧
    (∀ S : Finset (Fin (4 * irDim c L)), S ≠ ∅ →
      Tendsto (fun N : ℤ => gmt20MixedDerivative (fun t => (basis _).coord S
        (logNormalized (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g F L N t))))
        atTop (𝓝 (gmt20MixedDerivative (fun t => (basis _).coord S
          (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L t))))) := by
  classical
  intro c P F
  obtain ⟨B, hB⟩ := packet9UV_exists_finiteTransfers_of_fourierSupported D hL hJ
  let k := Fintype.card (↥B × ℤˣ)
  let e := Fintype.equivFin (↥B × ℤˣ)
  let n (a : Fin k) := (e.symm a).1.val
  let w (a : Fin k) := (e.symm a).2
  let J₀ a := packet8UVPlaneWave L (w a) (packet8UVTransfer D L (n a))
  let E := ℂ × (Fin k → ℂ)
  obtain ⟨δ, hδ, M, hVac, hBall⟩ := H w n
  let T₀ : (Fin m → ℂ) →L[ℂ] (Fin k → ℂ) :=
    ContinuousLinearMap.pi fun a =>
      ∑ i, (F i (w a) (packet8UVTransfer D L (n a)) / (L : ℂ)^2) • ContinuousLinearMap.proj i
  let T : (Fin m → ℂ) →L[ℂ] E :=
    (0 : (Fin m → ℂ) →L[ℂ] ℂ).prod ((δ : ℂ)⁻¹ • T₀)
  let x : E := (g, 0)
  let A (t : Fin m → ℂ) := x + T t
  have hx : ‖x‖₊ < σ := by
    change ‖(g, (0 : Fin k → ℂ))‖₊ < σ
    rwa [Prod.nnnorm_def, nnnorm_zero, max_eq_left zero_le]
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hA : AnalyticAt ℂ A 0 := analyticAt_const.add (T.analyticAt 0)
  have hA0 : A 0 = x := by simp [A]
  have hA₁ (t : Fin m → ℂ) : (A t).1 = g := by
    change g + 0 = g
    exact add_zero g
  have hAg : A 0 ∈ Metric.eball 0 (σ : ℝ≥0∞) := by
    apply mem_eball_zero_iff.mpr
    have hAx : ‖A 0‖₊ < σ := by rw [hA0]; exact hx
    simpa only [enorm_eq_nnnorm, ENNReal.coe_lt_coe] using hAx
  let W N (t : Fin m → ℂ) := gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g F L N t
  let W₀ N (z : E) := gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian z.1 J₀ L N
    ((δ : ℂ) • z.2)
  have hW (N : ℤ) (t : Fin m → ℂ) : W N t = W₀ N (A t) := by
    have h := packet9UV_sourceTerm_eq_finiteTransferAmplitudes D hL F B (hB d) N t
    let a₀ (a : Fin k) := ∑ i, t i * (F i (w a) (packet8UVTransfer D L (n a)) / (L : ℂ)^2)
    change gmt20SignedUVSourceTerm _ _ _ _ F t = gmt20SignedUVSourceTerm _ _ _ _ J₀ a₀ at h
    have hTt : a₀ = T₀ t := by funext a; simp [a₀, T₀, mul_comm]
    have hA₂ : (δ : ℂ) • (A t).2 = T₀ t := by
      change (δ : ℂ) • ((0 : Fin k → ℂ) + (δ : ℂ)⁻¹ • T₀ t) = T₀ t
      rw [zero_add, smul_smul, mul_inv_cancel₀ hδ', one_smul]
    dsimp only [W, W₀]
    rw [hA₁, hA₂]
    unfold gmt20SignedUVWeight
    rw [h, hTt]
  have hCoord (S : Finset (Fin (4 * irDim c L))) (t : Fin m → ℂ) :
      (basis _).coord S (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L t) =
        limUnder (atTop : Filter ℤ) (fun N => (basis _).coord S (logNormalized (W N t))) := by
    unfold gmt20SignedUVPotential
    rw [map_sum, Finset.sum_eq_single S]
    · simp [Module.Basis.coord_apply, W]
    · intro Q _ hQ
      simp [Module.Basis.coord_apply, Ne.symm hQ]
    · simp
  have hVac' : ∀ᶠ N : ℤ in atTop, ∀ z ∈ Metric.eball 0 (σ : ℝ≥0∞), scalarPart (W₀ N z) ≠ 0 := hVac
  have hAcont : Continuous A := continuous_const.add T.continuous
  refine ⟨⟨A ⁻¹' Metric.eball 0 (σ : ℝ≥0∞), hAg, Metric.isOpen_eball.preimage hAcont, ?_⟩,
    ?_, ?_⟩
  · filter_upwards [hVac'] with N hN t ht
    change scalarPart (W N t) ≠ 0
    rw [hW]
    exact hN (A t) ht
  · intro S
    by_cases hS : S = ∅
    · apply (analyticAt_const (v := (0 : ℂ))).congr
      filter_upwards [hAcont.continuousAt.eventually_mem
        (Metric.isOpen_eball.mem_nhds hAg)] with t ht
      rw [hCoord, hS]
      exact ((tendsto_const_nhds : Tendsto (fun _ : ℤ => (0 : ℂ)) atTop (𝓝 0)).congr'
        (hVac'.mono fun N hN => by
          rw [hW]; exact (scalarPart_logNormalized (hN (A t) ht)).symm)).limUnder_eq.symm
    · obtain ⟨_, _, q, _, _, _, hq⟩ := hBall S
      let raw (N : ℤ) (z : E) := (basis _).coord S (logNormalized (W₀ N z))
      have hP' : HasFPowerSeriesOnBall (fun z => limUnder atTop fun N => raw N z) q 0 σ := by
        simpa only [raw, W₀, ite_eq_right hS] using hq
      apply ((hP'.analyticAt_of_mem hAg).comp hA).congr
      exact Eventually.of_forall fun t => by
        simp only [Function.comp_apply, hCoord, hW, raw]
  · intro S hS
    obtain ⟨hSum, pN, p, hb, hp, hN, hP⟩ := hBall S
    let raw (N : ℤ) (z : E) := (basis _).coord S (logNormalized (W₀ N z))
    have hN' : ∀ᶠ N : ℤ in atTop, HasFPowerSeriesOnBall (raw N) (pN N) 0 σ := by
      simpa only [raw, W₀, ite_eq_right hS] using hN
    have hP' : HasFPowerSeriesOnBall (fun z => limUnder atTop fun N => raw N z) p 0 σ := by
      simpa only [raw, W₀, ite_eq_right hS] using hP
    have hFin (N : ℤ) : (fun t => (basis _).coord S (logNormalized (W N t))) = raw N ∘ A :=
      funext fun t => congrArg (fun u => (basis _).coord S (logNormalized u)) (hW N t)
    have hLimit : (fun t => (basis _).coord S
        (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L t)) =
        (fun z : E => limUnder (atTop : Filter ℤ) (fun N => raw N z)) ∘ A := by
      funext t
      rw [hCoord]
      simp only [Function.comp_apply, hW, raw]
    change Tendsto (fun N : ℤ => gmt20MixedDerivative (fun t => (basis _).coord S
      (logNormalized (W N t)))) atTop _
    simp only [hLimit, hFin]
    exact packet9UV_mixedDerivative_slice_tendsto_of_jointSeries hx T (M S) hSum hb hp hN' hP'

/-- Fixed-period convergence of the nonempty exterior UV coordinate jets of the finite-window
initial term, with the coupling radius `σ` a parameter of the uniform physical ball chosen before
the period `L`, before the profiles `J` and before the number `m` of source slots.
Quantifier order: `∀ D σ hBall`, then `∀ L m r J`, then `∀ g` with `‖g‖₊ < σ`. -/
theorem packet9_finiteWindow_fixedPeriodUVCoordinatePrefix_tendsto_of_ball
    (D : AdaptedInfraredCutoffData) {σ : ℝ≥0}
    (hBall : ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
      ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ),
        Packet9UVPhysicalRescaledBallAt D L w p σ) :
    let c := packet7InitialRadius D
    ∀ {L : ℝ} (hL : 0 < L), 1 ≤ (c / 2) * L →
      ∀ {m : ℕ} {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)},
        Packet9FourierSupportedIn r J →
        ∀ g : ℝ, ‖(g : ℂ)‖₊ < σ →
          let F := packet9BareProfileFourier J (packet9InitialDensity D g)
          let w (M : ℕ) : Window := ⟨D, L, hL, M⟩
          let I := {S : Finset (Fin (4 * irDim c L)) // S.Nonempty}
          Tendsto
            (fun M : ℕ => fun S : I =>
              gmt20MixedDerivative (fun t : Fin m → ℂ =>
                (basis _).coord S.1 (logNormalized (W (w M) g F 0 t))))
            atTop
            (𝓝 (fun S : I =>
              gmt20MixedDerivative (fun t : Fin m → ℂ =>
                (basis _).coord S.1
                  (gmt20SignedUVPotential (packet7C3Parameters D) packet7C3UVProfile c
                    packet7Gaussian (g : ℂ) F L t)))) := by
  classical
  intro c L hL hT m r J hJ g hg F w I
  apply tendsto_pi_nhds.mpr
  intro S
  have hS : S.1 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp S.2
  have hN := (packet9UV_supportedBallFacts D hL hJ (hBall hL hT)
    (packet9InitialDensity D g) (g : ℂ) hg).2.2 S.1 hS
  have hCast := hN.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun M : ℕ => (M : ℤ)) atTop atTop)
  simpa only [F, w, W, Function.comp_def] using hCast

/-- The same convergence with the radius supplied by `packet9UV_physicalRescaledBall_uniformInPeriod`.
Quantifier order: `∀ D ε`, `∃ R`, then `∀ L m r J`, then `∀ g` with `‖g‖₊ < R`. -/
theorem packet9_finiteWindow_fixedPeriodUVCoordinatePrefix_tendsto_on_disc
    (D : AdaptedInfraredCutoffData) (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    let c := packet7InitialRadius D
    ∃ R : ℝ≥0, 0 < R ∧
      ∀ {L : ℝ} (hL : 0 < L), 1 ≤ (c / 2) * L →
        ∀ {m : ℕ} {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)},
          Packet9FourierSupportedIn r J →
          ∀ g : ℝ, ‖(g : ℂ)‖₊ < R →
            let F := packet9BareProfileFourier J (packet9InitialDensity D g)
            let w (M : ℕ) : Window := ⟨D, L, hL, M⟩
            let I := {S : Finset (Fin (4 * irDim c L)) // S.Nonempty}
            Tendsto
              (fun M : ℕ => fun S : I =>
                gmt20MixedDerivative (fun t : Fin m → ℂ =>
                  (basis _).coord S.1 (logNormalized (W (w M) g F 0 t))))
              atTop
              (𝓝 (fun S : I =>
                gmt20MixedDerivative (fun t : Fin m → ℂ =>
                  (basis _).coord S.1
                    (gmt20SignedUVPotential (packet7C3Parameters D) packet7C3UVProfile c
                      packet7Gaussian (g : ℂ) F L t)))) := by
  obtain ⟨R, hR, H⟩ := packet9UV_physicalRescaledBall_uniformInPeriod D ε hε hsmall
  exact ⟨R, hR, fun {L} hL hT {m} {r} {J} hJ g hg =>
    packet9_finiteWindow_fixedPeriodUVCoordinatePrefix_tendsto_of_ball D
      (fun {L} hL hT {n} w p => H hL hT w p) hL hT hJ g hg⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
