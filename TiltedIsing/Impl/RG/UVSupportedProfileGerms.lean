-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVPhysicalCommonBall
public import TiltedIsing.Impl.RG.UVSupportedProfileTransfers
import TiltedIsing.Impl.RG.UVFiniteProfileReadout
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions

/-! # Ultraviolet germs on a common coupling ball -/

public section

open Filter Topology
open scoped NNReal ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- At a fixed admissible period, bounded Fourier support gives a coupling ball on which the
scalar and every retained potential coordinate are analytic in the source amplitudes at zero.
The coupling ball works for every choice of density calibration, including one depending on
the coupling. -/
theorem packet9UV_sourceGerms_of_fourierSupported
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (hT : 1 ≤ (packet7InitialRadius D / 2) * L)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    {m : ℕ} {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)}
    (hJ : Packet9FourierSupportedIn r J) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    ∃ R : ℝ, 0 < R ∧ ∀ (d : ℤˣ → ℂ) (g : ℂ), ‖g‖ < R →
      let F := packet9BareProfileFourier J d
      AnalyticAt ℂ (gmt20SignedUVScalar P packet7C3UVProfile c packet7Gaussian g F L) 0 ∧
      ∀ S : Finset (Fin (4 * irDim c L)),
        AnalyticAt ℂ (fun t => (basis _).coord S
          (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L t)) 0 := by
  classical
  intro c P
  obtain ⟨B, hB⟩ := packet9UV_exists_finiteTransfers_of_fourierSupported D hL hJ
  let k := Fintype.card (↥B × ℤˣ)
  let e := Fintype.equivFin (↥B × ℤˣ)
  let n (a : Fin k) := (e.symm a).1.val
  let w (a : Fin k) := (e.symm a).2
  let J₀ a := packet8UVPlaneWave L (w a) (packet8UVTransfer D L (n a))
  let E := ℂ × (Fin k → ℂ)
  let W₀ N (z : E) := gmt20SignedUVWeight P packet7C3UVProfile c
    packet7Gaussian z.1 J₀ L N z.2
  obtain ⟨R, hR, hV, ⟨p, hp⟩, hF⟩ :=
    packet9UV_physicalCommonBall_planeWaves D hL hT ε hε hsmall w n
  refine ⟨(R : ℝ), NNReal.coe_pos.mpr hR, fun d g hg => ?_⟩
  intro F
  let T : (Fin m → ℂ) →L[ℂ] (Fin k → ℂ) :=
    ContinuousLinearMap.pi fun a =>
      ∑ i, (F i (w a) (packet8UVTransfer D L (n a)) / (L : ℂ)^2) • ContinuousLinearMap.proj i
  let A : (Fin m → ℂ) → E := fun t => (g, T t)
  have hA : AnalyticAt ℂ A 0 := analyticAt_const.prod (T.analyticAt 0)
  have hA₀ : A 0 = (g, 0) := by simp [A]
  have hAg : A 0 ∈ Metric.eball 0 (R : ℝ≥0∞) := by
    apply mem_eball_zero_iff.mpr
    have hn : ‖A 0‖ < (R : ℝ) := by
      rw [hA₀, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg g)]
      exact hg
    simpa only [enorm_eq_nnnorm, ENNReal.coe_lt_coe] using (show ‖A 0‖₊ < R from hn)
  let W N (t : Fin m → ℂ) := gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g F L N t
  have hW (N : ℤ) (t : Fin m → ℂ) : W N t = W₀ N (A t) := by
    have h := packet9UV_sourceTerm_eq_finiteTransferAmplitudes D hL F B (hB d) N t
    let a₀ (a : Fin k) := ∑ i, t i * (F i (w a) (packet8UVTransfer D L (n a)) / (L : ℂ)^2)
    change gmt20SignedUVSourceTerm _ _ _ _ F t = gmt20SignedUVSourceTerm _ _ _ _ J₀ a₀ at h
    have hTt : a₀ = T t := by
      funext a
      simp [a₀, T, mul_comm]
    change gmt20SignedUVWeight P _ c _ g F L N t = gmt20SignedUVWeight P _ c _ g J₀ L N (T t)
    unfold gmt20SignedUVWeight
    rw [h, hTt]
  have hScalar :
      (gmt20SignedUVScalar P packet7C3UVProfile c packet7Gaussian g F L) =
        (fun z : E => limUnder (atTop : Filter ℤ) (fun N =>
          Complex.log (scalarPart (W₀ N z) / scalarPart (W₀ N (z.1, 0))))) ∘ A := by
    funext t
    change (limUnder atTop fun N : ℤ =>
        Complex.log (scalarPart (W N t) / scalarPart (W N 0))) =
      limUnder atTop (fun N : ℤ => Complex.log (scalarPart (W₀ N (A t)) / scalarPart (W₀ N (g, 0))))
    simp only [hW, hA₀]
  refine ⟨?_, fun S => ?_⟩
  · rw [hScalar]
    exact (hp.analyticAt_of_mem hAg).comp hA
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
      (hV.mono fun N hN => by rw [hW]; exact (scalarPart_logNormalized (hN (A t) ht)).symm)).limUnder_eq.symm
  · obtain ⟨q, hq, _⟩ := hF S (Finset.nonempty_iff_ne_empty.mpr hS)
    apply ((hq.analyticAt_of_mem hAg).comp hA).congr
    exact Eventually.of_forall fun t => by
      simp only [Function.comp_apply, hCoord, hW, W₀, gmt20SignedUVWeight_restrict_self,
        coordV2, ite_eq_right hS]
      rfl

end TiltedIsing.Impl.RG.Weak51
