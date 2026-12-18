-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVProfileCumulantLimit
public import TiltedIsing.Impl.RG.UVPhysicalCompactGeometric
import all TiltedIsing.Impl.RG.UVPhysicalCoefficientGeometric
import TiltedIsing.Impl.RG.UVPhysicalPlaneWaveLimit
import TiltedIsing.Impl.RG.UVPhysicalTaylor
import Mathlib.Tactic

/-! # Cutoff limits of retained positive-field Taylor coordinates for Schwartz profiles -/

public section

open Filter Set Topology
open scoped SchwartzMap ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- Every positive even exterior word has the signed cutoff limit for arbitrary
Schwartz source profiles. Its finite-cutoff Taylor bound is the per-transfer
geometric bound multiplied by the absolute Fourier mass of the source word. -/
theorem packet9UV_profileTaylor_tendsto_and_bound_on_compact
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ A > (0 : ℝ), ∀ (D : AdaptedInfraredCutoffData),
    packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    ∃ n₀ : ℤ, ∀ {L : ℝ}, 0 < L → 1 ≤ (c/2)*L →
      ∀ {d : ℕ} (u : Finset (Fin (2*d))), Even u.card → 2 ≤ u.card →
      ∃ C ≥ (0 : ℝ), ∀ {m : ℕ} (r : ℕ) [Nonempty (Fin (r+m))]
        (v : Fin u.card → IRPair c L × Bool), Function.Injective v →
        ∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (cal : ℤˣ → ℂ),
        let F := packet9BareProfileFourier J cal
        let S := Finset.univ.image fun i => phiIdx ((irEquiv c L) (v i).1) (v i).2
        let raw N g t := coordV2 S (gmt20NativeRestrictModes c c L
          (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g F L N t))
        let s (i : Fin (m+r)) : Option (Fin m) :=
          if hi : i.val < r then none else some ⟨i.val-r, by omega⟩
        (∃ z : ℂ, Tendsto (fun N : ℤ => taylorV2 r (raw N)) atTop (𝓝 z)) ∧
        ∀ N : ℤ, n₀ ≤ N → c ≤ gmt20NativeUVRadius N → ‖taylorV2 r (raw N)‖ ≤ C * A^(m+r) *
          ∑' a : Fin (m+r) → Option ((ℤ × ℤ) × ℤˣ),
            ∏ i, ‖packet9UV_transferAmplitude D L ((s i).map F) (a i)‖ := by
  classical
  obtain ⟨A, hA, hFamily⟩ :=
    packet9UV_physicalTaylor_geometric_on_compact hlo hd₀ ε hε hsmall
  refine ⟨A, hA, ?_⟩
  intro D hWidth hDisc c P
  have hs : 0 < packet7InitialRadius D / 2 := hlo.trans_le hWidth.1
  obtain ⟨_, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier D
  refine ⟨k+2, ?_⟩
  intro L hL hT d u hu hdeg
  let : Fact (0 < (c/2)*L) := ⟨mul_pos hs hL⟩
  obtain ⟨C, hC, hBound⟩ := hFamily D hWidth hDisc hL hT u hu hdeg
  refine ⟨C, hC, ?_⟩
  intro m r _ v hv J cal F S raw s
  let N (M : ℕ) : ℤ := (M : ℤ)+k+1
  let M (n : ℤ) : ℕ := (n-k-1).toNat
  have hAtTop : Tendsto M atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun j => ⟨(j : ℤ)+k+1, fun t ht => ?_⟩
    change j ≤ (t-k-1).toNat
    omega
  have hShiftAt (n : ℤ) (hn : k+2 ≤ n) : N (M n) = n ∧ 1 ≤ M n := by
    dsimp [N, M]
    omega
  have hShift : ∀ᶠ n : ℤ in atTop, N (M n) = n ∧ 1 ≤ M n :=
    (eventually_ge_atTop (k+2)).mono hShiftAt
  have hCut : ∀ᶠ n : ℤ in atTop, c ≤ gmt20NativeUVRadius n := by
    have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    have hN : Tendsto (fun n : ℤ => (n+1).toNat) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun j => ⟨(j : ℤ), fun t ht => ?_⟩
      omega
    filter_upwards [(h.comp hN).eventually_ge_atTop c, eventually_ge_atTop (0 : ℤ)] with n hn hn₀
    simpa only [Function.comp_apply, gmt20NativeUVRadius, ← zpow_natCast,
      Int.toNat_of_nonneg (show 0 ≤ n+1 by omega)] using hn
  let ix (i : Fin u.card) := phiIdx ((irEquiv c L) (v i).1) (v i).2
  have hIx : Function.Injective ix := by
    intro i j hij
    obtain ⟨ha, hb⟩ := phiIdx_inj.mp hij
    exact hv (Prod.ext ((irEquiv c L).injective ha) hb)
  have hS : S.Nonempty :=
    ⟨ix ⟨0, by omega⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  let read (n : ℤ) : Grassmann.Algebra (irDim (gmt20NativeUVRadius n) L) →ₗ[ℂ] ℂ :=
    (((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹) •
      ((basis _).coord S).comp ((gmt20NativeRestrictModes (gmt20NativeUVRadius n) c L).toLinearMap.comp
        (phiEmbed : Grassmann.Algebra (irDim (gmt20NativeUVRadius n) L) →ₐ[ℂ] _).toLinearMap)
  let amp (a : Fin (m+r) → Option ((ℤ × ℤ) × ℤˣ)) :=
    ∏ i, packet9UV_transferAmplitude D L ((s i).map F) (a i)
  let slot (j : Fin m) : Fin (m+r) := ⟨r+j.val, by omega⟩
  let w (a : Fin (m+r) → Option ((ℤ × ℤ) × ℤˣ)) (j : Fin m) := ((a (slot j)).getD (0, 1)).2
  let l (a : Fin (m+r) → Option ((ℤ × ℤ) × ℤˣ)) (j : Fin m) := ((a (slot j)).getD (0, 1)).1
  let wave a j := packet8UVPlaneWave L (w a j) (packet8UVTransfer D L (l a j))
  let row (n : ℤ) (a : Fin (m+r) → Option ((ℤ × ℤ) × ℤˣ)) := read n (gaussianCovarianceJointCumulant
    (Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L n)) fun i =>
      splitAlg (substitute ((a i : Option ((ℤ × ℤ) × ℤˣ)).elim
        (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L n) fun p =>
          gmt20NativeProfileInsertion P packet7C3UVProfile L n
            (packet8UVPlaneWave L p.2 (packet8UVTransfer D L p.1)))))
  have hRow n a (ha : amp a ≠ 0) (hn : c ≤ gmt20NativeUVRadius n) :
      row n a = taylorV2 r (fun g t => coordV2 S (gmt20NativeRestrictModes c c L
        (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g (wave a) L n t))) := by
    let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L n
    let I := gmt20NativeProfileInsertion P packet7C3UVProfile L n
    have hSlot (i : Fin (m+r)) :
        (a i).elim V (fun p => I (packet8UVPlaneWave L p.2 (packet8UVTransfer D L p.1))) =
          (if hi : i.val < r then V else I (wave a ⟨i.val-r, by omega⟩)) := by
      have hi : packet9UV_transferAmplitude D L ((s i).map F) (a i) ≠ 0 :=
        (Finset.prod_ne_zero_iff.mp ha) i (Finset.mem_univ _)
      by_cases hir : i.val < r
      · cases hai : a i with
        | none => simp only [Option.elim_none, dite_eq_left hir]
        | some p => simp [s, hir, hai, packet9UV_transferAmplitude] at hi
      · cases hai : a i with
        | none => simp [s, hir, hai, packet9UV_transferAmplitude] at hi
        | some p =>
          have he : slot ⟨i.val-r, by omega⟩ = i := Fin.ext (by dsimp [slot]; omega)
          simp only [Option.elim_some, dite_eq_right hir, wave, w, l, he, hai, Option.getD_some]
    calc
      row n a = read n (gaussianCovarianceJointCumulant
          (Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L n))
          (fun (i : Fin (m+r)) => splitAlg (substitute
            (if hi : i.val < r then V else I (wave a ⟨i.val-r, by omega⟩))))) := by
        unfold row
        simp only [← hSlot, V, I]
      _ = _ := by
        simpa only [read, LinearMap.smul_apply, LinearMap.comp_apply,
          AlgHom.toLinearMap_apply, smul_eq_mul] using
          (packet9UV_physicalTaylor_eq_nativeCumulant D hL n hn (wave a) r hS).symm
  have hRows (n : ℤ) (hn : c ≤ gmt20NativeUVRadius n) (hnM : N (M n) = n ∧ 1 ≤ M n) (a) :
      ‖amp a * row n a‖ ≤ (C*A^(m+r)) * ‖amp a‖ := by
    by_cases ha : amp a = 0
    · simp [ha]
    rw [norm_mul, mul_comm ‖amp a‖, hRow n a ha hn]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hCutM : c ≤ gmt20NativeUVRadius (N (M n)) := by rwa [hnM.1]
    have hb := hBound k hk top (M n) hnM.2 hCutM (htop L hL (M n)) m r v hv (w a) (l a)
    change ‖taylorV2 r (fun g t => coordV2 S (gmt20NativeRestrictModes c c L
      (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g (wave a) L (N (M n)) t)))‖
      ≤ C*A^(m+r) at hb
    rwa [hnM.1] at hb
  have hLimits a (ha : amp a ≠ 0) : ∃ z : ℂ, Tendsto (fun n => row n a) atTop (𝓝 z) := by
    obtain ⟨z, hz⟩ := packet9UV_signedTaylor_tendsto_of_selectedTopCarrier D hL k hs hk hT top
      (htop L hL) ε hε hsmall (w a) (l a) r u hu hdeg v hv
    let sign := (basis _).repr ((List.ofFn fun i => gen (ix i)).prod) S
    have hSign : sign ≠ 0 := by
      have h := enorm_wordSign_of_injective ix hIx
      change ‖sign‖ₑ = 1 at h
      intro hz'
      simp [hz'] at h
    refine ⟨sign⁻¹*z, (((hz.comp hAtTop).const_mul sign⁻¹).congr' ?_)⟩
    filter_upwards [hCut, hShift] with n hn hnM
    change sign⁻¹ * (sign * taylorV2 r (fun g t => coordV2 S
      (gmt20NativeRestrictModes c c L
        (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g (wave a) L (N (M n)) t)))) = row n a
    rw [hnM.1, ← mul_assoc, inv_mul_cancel₀ hSign, one_mul, hRow n a ha hn]
  let z a := if ha : amp a = 0 then 0 else (hLimits a ha).choose
  have hz a (ha : amp a ≠ 0) : Tendsto (fun n => row n a) atTop (𝓝 (z a)) := by
    simpa only [z, dite_eq_right ha] using (hLimits a ha).choose_spec
  let value (n : ℤ) := read n (gaussianCovarianceJointCumulant
    (Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L n)) fun i =>
      splitAlg (substitute (((s i).map F).elim
        (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L n)
        (gmt20NativeProfileInsertion P packet7C3UVProfile L n))))
  have hRead (n : ℤ) (hn : c ≤ gmt20NativeUVRadius n) : taylorV2 r (raw n) = value n := by
    let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L n
    let I := gmt20NativeProfileInsertion P packet7C3UVProfile L n
    have hSlot (i : Fin (m+r)) : ((s i).map F).elim V I =
        (if hi : i.val < r then V else I (F ⟨i.val-r, by omega⟩)) := by
      by_cases hi : i.val < r <;> simp only [s, dite_eq_left, dite_eq_right, hi, not_false_eq_true,
        Option.map_none, Option.map_some, Option.elim_none, Option.elim_some]
    rw [packet9UV_physicalTaylor_eq_nativeCumulant D hL n hn F r hS]
    simpa only [c, P, value, hSlot, V, I, read, LinearMap.smul_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, smul_eq_mul]
  have he : ∀ᶠ n in atTop, ∀ a, ‖amp a * row n a‖ ≤ (C*A^(m+r)) * ‖amp a‖ :=
    (hCut.and hShift).mono fun n hn => hRows n hn.1 hn.2
  have h := packet9UV_profileCumulant_tendsto_of_transferBounds D hL J cal s read he z hz
  have hLim : ∃ z : ℂ, Tendsto value atTop (𝓝 z) := ⟨_, h.1⟩
  obtain ⟨t, ht⟩ := hLim
  refine ⟨⟨t, ht.congr' (hCut.mono fun n hn => (hRead n hn).symm)⟩, ?_⟩
  intro n hn hc
  have hsum : HasSum (fun a => amp a * row n a) (value n) := by
    simpa only [amp, row, value, map_smul, smul_eq_mul] using
      packet9UV_cumulant_hasSum_cutoffTransfers D hL n (fun i => (s i).map F) (read n)
  have hMass : Summable (fun a => ‖amp a‖) := by
    simpa only [amp, norm_prod] using packet9UV_profileTransferWord_summable D hL J cal s
  have hBound' := hRows n hc (hShiftAt n hn)
  have hAbs : Summable (fun a => ‖amp a * row n a‖) :=
    (hMass.mul_left (C*A^(m+r))).of_nonneg_of_le (fun _ => norm_nonneg _) hBound'
  rw [hRead n hc, ← hsum.tsum_eq]
  calc
    _ ≤ ∑' a, ‖amp a * row n a‖ := norm_tsum_le_tsum_norm hAbs
    _ ≤ ∑' a, (C*A^(m+r)) * ‖amp a‖ := hAbs.tsum_le_tsum hBound' (hMass.mul_left _)
    _ = _ := by rw [tsum_mul_left]; simp only [amp, norm_prod]

end TiltedIsing.Impl.RG.Weak51
