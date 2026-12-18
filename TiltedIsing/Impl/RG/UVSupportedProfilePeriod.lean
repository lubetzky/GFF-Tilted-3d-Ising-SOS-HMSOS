-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVPhysicalPeriodBall
public import TiltedIsing.Impl.RG.UVSupportedProfileGerms
public import TiltedIsing.Impl.RG.UVScalarSliceDerivative
public import TiltedIsing.Impl.RG.GaussianUVInput
import TiltedIsing.Impl.RG.UVFiniteProfileReadout

/-! # Uniform coupling radius for physical profiles with bounded Fourier support -/

public section

open Filter
open scoped SchwartzMap NNReal ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- The same coupling ball supplies the retained UV coordinate germs and the scalar
cutoff-derivative limit for all admissible periods and bounded Fourier profiles.
The density calibration is fixed during source differentiation. -/
theorem packet9UV_supportedProfile_periodUniform
    (D : AdaptedInfraredCutoffData) (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    ∃ R : ℝ≥0, 0 < R ∧ ∀ {L : ℝ}, 0 < L → 1 ≤ (c/2)*L →
      ∀ {m : ℕ} {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)},
        Packet9FourierSupportedIn r J →
        ∀ (d : ℤˣ → ℂ) (g : ℂ), ‖g‖₊ < R →
        let F := packet9BareProfileFourier J d
        let f := gmt20SignedUVScalar P packet7C3UVProfile c packet7Gaussian g F L
        AnalyticAt ℂ f 0 ∧
        Tendsto (fun N : ℤ => gmt20MixedDerivative (packet8UVScalarN D g F L N))
          atTop (𝓝 (gmt20MixedDerivative f)) ∧
        ∀ S : Finset (Fin (4 * irDim c L)),
          AnalyticAt ℂ (fun t => (basis _).coord S
            (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L t)) 0 := by
  classical
  intro c P
  obtain ⟨R, hR, H⟩ := packet9UV_physicalRescaledBall_uniformInPeriod D ε hε hsmall
  refine ⟨R, hR, ?_⟩
  intro L hL hT m r J hJ d g hg F f
  obtain ⟨B, hB⟩ := packet9UV_exists_finiteTransfers_of_fourierSupported D hL hJ
  let k := Fintype.card (↥B × ℤˣ)
  let e := Fintype.equivFin (↥B × ℤˣ)
  let n (a : Fin k) := (e.symm a).1.val
  let w (a : Fin k) := (e.symm a).2
  let J₀ a := packet8UVPlaneWave L (w a) (packet8UVTransfer D L (n a))
  let E := ℂ × (Fin k → ℂ)
  obtain ⟨δ, hδ, M, hVac, hBall⟩ := H hL hT w n
  let T₀ : (Fin m → ℂ) →L[ℂ] (Fin k → ℂ) :=
    ContinuousLinearMap.pi fun a =>
      ∑ i, (F i (w a) (packet8UVTransfer D L (n a)) / (L : ℂ)^2) • ContinuousLinearMap.proj i
  let T : (Fin m → ℂ) →L[ℂ] E :=
    (0 : (Fin m → ℂ) →L[ℂ] ℂ).prod ((δ : ℂ)⁻¹ • T₀)
  let x : E := (g, 0)
  let A (t : Fin m → ℂ) := x + T t
  have hx : ‖x‖₊ < R := by
    change ‖(g, (0 : Fin k → ℂ))‖₊ < R
    rwa [Prod.nnnorm_def, nnnorm_zero, max_eq_left zero_le]
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hA : AnalyticAt ℂ A 0 := analyticAt_const.add (T.analyticAt 0)
  have hA0 : A 0 = x := by simp [A]
  have hA₁ (t : Fin m → ℂ) : (A t).1 = g := by
    change g + 0 = g
    exact add_zero g
  have hAx : ‖A 0‖₊ < R := by rw [hA0]; exact hx
  have hAg : A 0 ∈ Metric.eball 0 (R : ℝ≥0∞) := by
    apply mem_eball_zero_iff.mpr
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
  let raw (N : ℤ) (z : E) := Complex.log (scalarPart (W₀ N z) / scalarPart (W₀ N (z.1, 0)))
  have hFin (N : ℤ) : packet8UVScalarN D g F L N = raw N ∘ A := by
    funext t
    rw [packet8UVScalarN, Function.comp_apply]
    dsimp only [raw]
    rw [hA₁]
    change Complex.log (scalarPart (W N t) / scalarPart (W N 0)) =
      Complex.log (scalarPart (W₀ N (A t)) / scalarPart (W₀ N x))
    rw [hW, hW, hA0]
  have hLimit : f = (fun z : E => limUnder (atTop : Filter ℤ) (fun N => raw N z)) ∘ A := by
    funext t
    change gmt20SignedUVScalar _ _ _ _ _ _ _ t = _
    rw [packet8UVScalarN_limUnder D g F L t]
    simp only [hFin, Function.comp_apply]
  obtain ⟨hSum, pN, p, hb, hp, hN, hP⟩ := hBall ∅
  have hN' : ∀ᶠ N : ℤ in atTop, HasFPowerSeriesOnBall (raw N) (pN N) 0 R := by
    simpa only [raw, W₀, ite_eq_left rfl, ite_true] using hN
  have hP' : HasFPowerSeriesOnBall (fun z => limUnder atTop fun N => raw N z) p 0 R := by
    simpa only [raw, W₀, ite_eq_left rfl, ite_true] using hP
  refine ⟨?_, ?_, fun S => ?_⟩
  · rw [hLimit]
    exact (hP'.analyticAt_of_mem hAg).comp hA
  · rw [hLimit]
    simp only [hFin]
    exact packet9UV_mixedDerivative_slice_tendsto_of_jointSeries
      (fN := raw) (f := fun z => limUnder atTop fun N => raw N z) hx T (M ∅)
      hSum hb hp hN' hP'
  have hCoord (t : Fin m → ℂ) :
      (basis _).coord S (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L t) =
        limUnder (atTop : Filter ℤ) (fun N => (basis _).repr (logNormalized (W N t)) S) := by
    unfold gmt20SignedUVPotential
    rw [map_sum, Finset.sum_eq_single S]
    · simp [Module.Basis.coord_apply, W]
    · intro Q _ hQ
      simp [Module.Basis.coord_apply, Ne.symm hQ]
    · simp
  by_cases hS : S = ∅
  · apply (analyticAt_const (v := (0 : ℂ))).congr
    filter_upwards [hA.continuousAt.eventually_mem (Metric.isOpen_eball.mem_nhds hAg)] with t ht
    rw [hCoord, hS]
    exact ((tendsto_const_nhds : Tendsto (fun _ : ℤ => (0 : ℂ)) atTop (𝓝 0)).congr'
      (hVac.mono fun N hN => by rw [hW]; exact (scalarPart_logNormalized (hN (A t) ht)).symm)).limUnder_eq.symm
  · obtain ⟨_, uN, u, _, _, _, hu⟩ := hBall S
    apply ((hu.analyticAt_of_mem hAg).comp hA).congr
    exact Eventually.of_forall fun t => by
      simp only [Function.comp_apply, hCoord, hW, W₀, if_neg hS]
      rfl

end TiltedIsing.Impl.RG.Weak51
