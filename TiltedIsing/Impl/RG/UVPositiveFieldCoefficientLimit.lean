-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRetainedCoordinates
public import TiltedIsing.Impl.RG.UVProjectionLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Fixed-period limits at a signed positive-field Taylor order -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

private theorem tendsto_uvTwo_zpow : Tendsto (fun N : ℤ => (2 : ℝ) ^ N) atTop atTop := by
  simpa only [Function.comp_def, Real.rpow_intCast] using
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
      (tendsto_intCast_atTop_atTop : Tendsto (fun N : ℤ => (N : ℝ)) atTop atTop)

private theorem eventually_uvCutoff_eq_one (D : AdaptedInfraredCutoffData)
    (L : ℝ) (n : ℤ × ℤ) :
    ∀ᶠ N : ℤ in atTop, packet7C3UVProfile.cutoff (packet7C3Parameters D) L N n = 1 := by
  filter_upwards [tendsto_uvTwo_zpow.eventually (eventually_ge_atTop (planeNorm (adaptedMode L n)))] with N hN
  unfold GMT20NativeUVProfile.cutoff
  rw [chartInv_modeMomentum, zpow_neg]
  exact packet7C3UVProfile.eq_one _ ((inv_mul_le_iff₀ (by positivity)).2 (by simpa using hN))

private theorem eventually_initialRadius_le_uvRadius (D : AdaptedInfraredCutoffData) :
    ∀ᶠ N : ℤ in atTop, packet7InitialRadius D ≤ gmt20NativeUVRadius N := by
  filter_upwards [tendsto_uvTwo_zpow.eventually (eventually_ge_atTop (packet7InitialRadius D))] with N hN
  exact hN.trans (by
    unfold gmt20NativeUVRadius
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    exact le_mul_of_one_le_right (by positivity) (by norm_num))

/-- Each signed finite-cutoff coefficient for a positive-field word and
plane-wave tests converges to the physical Fourier projection of its pinned
fixed-period measure limit. -/
theorem packet9UVPositiveField_signedTaylor_tendsto
    {D : AdaptedInfraredCutoffData} {K : FamilyV2} {c' L : ℝ} (hc' : 0 ≤ c')
    (hL : 8 ≤ packet8UVTorusSize D L) {f m : ℕ} (hf : 2 ≤ f) (r : ℕ)
    (v : Fin f → IRPair (packet7InitialRadius D) L × Bool)
    (ω : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ)
    (hLimit : limitsV2 D c' (fun L' N => K f m (fun i => ((v i).1.2, (v i).2)) ω r L' N 0))
    (hFinite : ∀ N, packet7InitialRadius D ≤ gmt20NativeUVRadius N →
      Packet9UVPositiveFieldDictionary D K L N ∧
      (K f m (fun i => ((v i).1.2, (v i).2)) ω r L N 0).variation univ < ⊤) :
    let B := packet7InitialRadius D
    let J := fun i => packet8UVPlaneWave L (ω i) (packet8UVTransfer D L (n i))
    let ix := fun i => (irEquiv B L) (v i).1
    let S := Finset.univ.image fun i => phiIdx (ix i) (v i).2
    let sign := (basis _).repr ((List.ofFn fun i => phi (v i).2 (ix i)).prod) S
    let raw := fun (N : ℤ) g t => (basis _).repr (logNormalized
      (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile B
        packet7Gaussian g J L N t)) S
    let factor := packet8UVPhysicalOrderFactor D r m *
      Real.rpow (packet8UVDiscriminant D) ((f : ℝ) / 4)
    ∃ (T : ℝ → MeasuresV2 (f + m)) (P : MeasuresV2 (f + m)),
      (∀ L', 8 ≤ packet8UVTorusSize D L' → Tendsto (fun N =>
        tvV2 D c' L' univ (K f m (fun i => ((v i).1.2, (v i).2)) ω r L' N 0 - T L'))
        atTop (𝓝 0)) ∧
      (∀ R : ℝ, 0 < R → Tendsto (fun L' =>
        tvV2 D c' 0 (Metric.ball 0 R) (T L' - P)) atTop (𝓝 0)) ∧
      Tendsto (fun N => sign * taylorV2 r (raw N)) atTop
        (𝓝 ((factor : ℂ) * projectionV2 L
          (fun i => let k := adaptedMode L (v i).1.1.val; if (v i).2 then k else -k)
          (fun j => (2 * Real.pi / L * (n j).1, 2 * Real.pi / L * (n j).2)) (T L))) := by
  classical
  intro B J ix S sign raw factor
  let α := fun i => ((v i).1.2, (v i).2)
  obtain ⟨T, P, hCutoff, hPlane⟩ := hLimit
  refine ⟨T, P, hCutoff, hPlane, ?_⟩
  have hN := eventually_initialRadius_le_uvRadius D
  have hMeasure : ∀ᶠ N : ℤ in atTop, (K f m α ω r L N 0).variation univ < ⊤ :=
    hN.mono fun N h => (hFinite N h).2
  have hKeep : ∀ᶠ N : ℤ in atTop, ∀ i,
      packet7C3UVProfile.cutoff (packet7C3Parameters D) L N (v i).1.1.val ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro i
    exact (eventually_uvCutoff_eq_one D L (v i).1.1.val).mono
      fun N h => h.trans_ne one_ne_zero
  have hS : S ≠ ∅ := by
    let i : Fin f := ⟨0, by omega⟩
    exact Finset.nonempty_iff_ne_empty.mp
      ⟨phiIdx (ix i) (v i).2, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  refine (tendsto_const_nhds.mul (tendsto_projectionV2_of_weightedVariation D hc' L
    _ _ (fun N => K f m α ω r L N 0) (T L) hMeasure (hCutoff L hL))).congr' ?_
  filter_upwards [hN, hKeep] with N hGuard hKeepN
  have h := ((hFinite N hGuard).1 f m r hf v ω n).2
  dsimp only at h
  rw [ite_eq_left hKeepN] at h
  rw [show (fun g t => coordV2 S (gmt20NativeRestrictModes B B L
      (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile B
        packet7Gaussian g J L N t))) = raw N by
    funext g t
    exact packet9UVPositiveField_projectedCoord_eq D g J L N t hS] at h
  exact h.symm

end TiltedIsing.Impl.RG.Weak51
