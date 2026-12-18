-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVSupportedProfilePeriod
public import TiltedIsing.Impl.RG.UVCompactSmoothedPairBound
import TiltedIsing.Impl.RG.UVPhysicalCompactBall
import TiltedIsing.Impl.RG.UVFiniteProfileReadout

/-! # Cutoff convergence of the differentiated retained UV coordinates -/

public section

open Filter Set
open scoped SchwartzMap NNReal ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- The supported-profile UV ball controls mixed differentiation of each
retained, nonempty exterior coordinate. The finite transfer map holds the
coupling and the density calibrations fixed. One coupling radius serves
all chart widths in the compact interval with the given discriminant floor. -/
theorem packet8WardUV_coord_mixedDerivative_tendsto_on_compact
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ (D : AdaptedInfraredCutoffData),
      packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
      let c := packet7InitialRadius D
      let P := packet7C3Parameters D
      ∀ {L : ℝ}, 0 < L → 1 ≤ (c/2)*L →
      ∀ {m : ℕ} {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)},
        Packet9FourierSupportedIn r J →
        ∀ (d : ℤˣ → ℂ) (g : ℂ), ‖g‖₊ < R →
        let F := packet9BareProfileFourier J d
        ∀ S : Finset (Fin (4 * irDim c L)), S ≠ ∅ →
          Tendsto (fun N : ℤ => gmt20MixedDerivative (fun t => (basis _).coord S
            (logNormalized (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g F L N t))))
            atTop (𝓝 (gmt20MixedDerivative (fun t => (basis _).coord S
              (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L t)))) := by
  classical
  obtain ⟨R, hR, H⟩ := packet9UV_physicalRescaledBall_on_compact hlo hd₀ ε hε hsmall
    (packet9UV_compactSmoothedPairBound (Icc lo hi) isCompact_Icc
      (fun _ h => hlo.trans_le h.1) ε hε hsmall)
  refine ⟨R, hR, ?_⟩
  intro D hWidth hDisc c P L hL hT m r J hJ d g hg F S hS
  obtain ⟨B, hB⟩ := packet9UV_exists_finiteTransfers_of_fourierSupported D hL hJ
  let k := Fintype.card (↥B × ℤˣ)
  let e := Fintype.equivFin (↥B × ℤˣ)
  let n (a : Fin k) := (e.symm a).1.val
  let w (a : Fin k) := (e.symm a).2
  let J₀ a := packet8UVPlaneWave L (w a) (packet8UVTransfer D L (n a))
  let E := ℂ × (Fin k → ℂ)
  obtain ⟨δ, hδ, M, _, hBall⟩ := H D hWidth hDisc hL hT w n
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
  have hA₁ (t : Fin m → ℂ) : (A t).1 = g := by
    change g + 0 = g
    exact add_zero g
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
  let raw (N : ℤ) (z : E) := (basis _).coord S (logNormalized (W₀ N z))
  have hFin (N : ℤ) : (fun t => (basis _).coord S (logNormalized (W N t))) = raw N ∘ A :=
    funext fun t => congrArg (fun u => (basis _).coord S (logNormalized u)) (hW N t)
  have hLimit : (fun t => (basis _).coord S
      (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L t)) =
      (fun z : E => limUnder (atTop : Filter ℤ) (fun N => raw N z)) ∘ A := by
    funext t
    unfold gmt20SignedUVPotential
    rw [map_sum, Finset.sum_eq_single S]
    · simp [Module.Basis.coord_apply, Function.comp_apply, raw, ← hW, W]
    · intro Q _ hQ
      simp [Module.Basis.coord_apply, Ne.symm hQ]
    · simp
  obtain ⟨hSum, pN, p, hb, hp, hN, hP⟩ := hBall S
  have hN' : ∀ᶠ N : ℤ in atTop, HasFPowerSeriesOnBall (raw N) (pN N) 0 R := by
    simpa only [raw, W₀, ite_eq_right hS] using hN
  have hP' : HasFPowerSeriesOnBall (fun z => limUnder atTop fun N => raw N z) p 0 R := by
    simpa only [raw, W₀, ite_eq_right hS] using hP
  change Tendsto (fun N : ℤ => gmt20MixedDerivative (fun t => (basis _).coord S
    (logNormalized (W N t)))) atTop _
  simp only [hLimit, hFin]
  exact packet9UV_mixedDerivative_slice_tendsto_of_jointSeries hx T (M S) hSum hb hp hN' hP'

end TiltedIsing.Impl.RG.Weak51
