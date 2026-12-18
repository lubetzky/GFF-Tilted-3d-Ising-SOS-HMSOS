-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVScalarTransferCompact
public import TiltedIsing.Impl.RG.UVProfileFourierGeometric
import TiltedIsing.Impl.RG.GaussianUVYTransferSupport
import Mathlib.Tactic

/-! # Finite scalar Taylor control for arbitrary Schwartz source lists -/

public section

open Filter Set Topology
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- The source-dependent scalar cumulant has a cutoff-dependent prefactor and a
cutoff-independent rate. Repetition costs one Fourier mass factor per source
slot, as for the retained positive-field cumulants. -/
theorem packet9UV_schwartzScalarCumulant_geometric_on_compact_of_smoothedPairing
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hSmooth : Packet9UVCompactSmoothedPairBound (Icc lo hi)
      (fun _ h => hlo.trans_le h.1)) :
    ∃ A > (0 : ℝ), ∀ (D : AdaptedInfraredCutoffData),
    packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    ∃ n₀ : ℤ, ∀ {L : ℝ} (hL : 0 < L), 1 ≤ (c/2)*L →
     ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (cal : ℤˣ → ℂ),
      ∃ B ≥ (1 : ℝ), ∀ N : ℤ, n₀ ≤ N → ∃ C ≥ (0 : ℝ),
        ∀ q r : ℕ, 0 < q → ∀ a : Fin q → Fin m,
          let U (i : Fin (q+r)) := if hi : i.val < r then
            gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
            else gmt20NativeProfileInsertion P packet7C3UVProfile L N
              (packet9BareProfileFourier J cal (a ⟨i.val-r, by omega⟩))
          ‖((r.factorial : ℂ)*(q.factorial : ℂ))⁻¹ * grassmannScalarPart _
            (gaussianCovarianceJointCumulant
              (Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N))
              (fun i => splitAlg (substitute (U i))))‖ ≤ C*A^(q+r)*B^q := by
  classical
  obtain ⟨A, hA, hFamily⟩ :=
    packet9UV_scalarTransfer_geometric_on_compact_of_smoothedPairing hlo hd₀ ε hε hsmall hSmooth
  refine ⟨A, hA, ?_⟩
  intro D hWidth hDisc c P
  have hs : 0 < c/2 := hlo.trans_le hWidth.1
  obtain ⟨_, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier D
  refine ⟨k+2, ?_⟩
  intro L hL hT m J cal
  let : Fact (0 < (c/2)*L) := ⟨mul_pos hs hL⟩
  obtain ⟨B, hB, hMass⟩ := packet9UV_profileTransferWord_mass_le_pow D hL J cal
  refine ⟨B, hB, ?_⟩
  intro N hN
  let M := (N-k-1).toNat
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hMN : (M : ℤ)+k+1 = N := by dsimp [M]; omega
  let e := Fintype.equivFin (↥(packet8UVBox L N) × ℤˣ)
  let w i := (e.symm i).2
  let n i := (e.symm i).1.val
  obtain ⟨C, hC, hGeom⟩ := hFamily D hWidth hDisc top hL hT w n
  refine ⟨C, hC, ?_⟩
  intro q r hq a U
  let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
  let I := gmt20NativeProfileInsertion P packet7C3UVProfile L N
  let G := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
  let F := packet9BareProfileFourier J cal
  let s (i : Fin (q+r)) : Option (Fin m) := if hi : i.val < r then none
    else some (a ⟨i.val-r, by omega⟩)
  let X := Fin (q+r) → Option ((ℤ × ℤ) × ℤˣ)
  let amp (x : X) := ∏ i, packet9UV_transferAmplitude D L ((s i).map F) (x i)
  let Z (x : Option ((ℤ × ℤ) × ℤˣ)) := x.elim V fun p =>
    I (packet8UVPlaneWave L p.2 (packet8UVTransfer D L p.1))
  let read : Grassmann.Algebra (irDim (gmt20NativeUVRadius N) L) →ₗ[ℂ] ℂ :=
    (((r.factorial : ℂ)*(q.factorial : ℂ))⁻¹) • grassmannScalarPart _
  let row (x : X) := read (gaussianCovarianceJointCumulant G fun i => splitAlg (substitute (Z (x i))))
  have hU (i : Fin (q+r)) : ((s i).map F).elim V I = U i := by
    by_cases hi : i.val < r <;> simp only [s, dite_eq_left, dite_eq_right, hi, not_false_eq_true,
      Option.map_none, Option.map_some, Option.elim_none, Option.elim_some, U, V, I, F]
  have hSum : HasSum (fun x => amp x * row x)
      (read (gaussianCovarianceJointCumulant G (fun i => splitAlg (substitute (U i))))) := by
    simp_rw [← hU]
    simpa only [row, amp, G, Z, V, I, map_smul, smul_eq_mul, P, c] using
      packet9UV_cumulant_hasSum_cutoffTransfers D hL N (fun i => (s i).map F) read
  have hBound (x : X) : ‖amp x * row x‖ ≤ (C*A^(q+r)) * ‖amp x‖ := by
    by_cases hx : amp x = 0
    · simp [hx]
    have hAmp (i : Fin (q+r)) : packet9UV_transferAmplitude D L ((s i).map F) (x i) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ _)
    by_cases hBox : ∀ i p, x i = some p → p.1 ∈ packet8UVBox L N
    · let slot (j : Fin q) : Fin (q+r) := ⟨r+j.val, by omega⟩
      have hSome (j : Fin q) : ∃ p, x (slot j) = some p := by
        cases z : x (slot j) with
        | some p => exact ⟨p, rfl⟩
        | none =>
          have h := hAmp (slot j)
          have hj : ¬ (slot j).val < r := by dsimp [slot]; omega
          simp [s, hj, z, packet9UV_transferAmplitude] at h
      choose p hp using hSome
      let label (j : Fin q) := e (⟨(p j).1, hBox _ _ (hp j)⟩, (p j).2)
      have hSlot (i : Fin (q+r)) : Z (x i) = if hi : i.val < r then V else
          let j := label ⟨i.val-r, by omega⟩
          I (packet8UVPlaneWave L (w j) (packet8UVTransfer D L (n j))) := by
        by_cases hi : i.val < r
        · cases z : x i with
          | none => simp only [Z, Option.elim_none, dite_eq_left hi]
          | some p =>
            have h := hAmp i
            simp [s, hi, z, packet9UV_transferAmplitude] at h
        · have eSlot : slot ⟨i.val-r, by omega⟩ = i := Fin.ext (by dsimp [slot]; omega)
          have h := hp ⟨i.val-r, by omega⟩
          rw [eSlot] at h
          simp only [dite_eq_right hi, Z, h, Option.elim_some, w, n, label, Equiv.symm_apply_apply]
      have hb := hGeom k hk M hM (htop L hL M) q r hq label
      rw [hMN] at hb
      rw [norm_mul, mul_comm ‖amp x‖]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [row, hSlot, read, LinearMap.smul_apply, smul_eq_mul, G, V, I, c, P] using hb
    · push_neg at hBox
      obtain ⟨i, p, hp, hOut⟩ := hBox
      let f := firstSourceCumulantMultilinear (V := Fin (q+r)) (externalCovarianceFunctional (d := irDim (gmt20NativeUVRadius N) L) G)
      have hz : Z (x i) = 0 := by
        rw [hp]
        exact packet8UVProfileInsertion_zero_of_notMem_box D hL N p.2 hOut
      have hf : f (fun j => splitAlg (substitute (Z (x j)))) = 0 :=
        f.map_coord_zero i (by rw [hz, map_zero, map_zero])
      have hGaussian := firstSourceCumulantMultilinear_gaussian G
        (fun j => splitAlg (substitute (Z (x j))))
      change f _ = _ at hGaussian
      rw [show row x = 0 by simp only [row, ← hGaussian, hf, map_zero]]
      simp only [mul_zero, norm_zero]
      positivity
  have hSummable : Summable (fun x => ‖amp x‖) := by
    simpa only [amp, norm_prod] using packet9UV_profileTransferWord_summable D hL J cal s
  have hAbs : Summable (fun x => ‖amp x * row x‖) :=
    (hSummable.mul_left (C*A^(q+r))).of_nonneg_of_le (fun _ => norm_nonneg _) hBound
  change ‖read (gaussianCovarianceJointCumulant G (fun i => splitAlg (substitute (U i))))‖ ≤ _
  rw [← hSum.tsum_eq]
  calc
    _ ≤ ∑' x, ‖amp x * row x‖ := norm_tsum_le_tsum_norm hAbs
    _ ≤ ∑' x, (C*A^(q+r))*‖amp x‖ := hAbs.tsum_le_tsum hBound (hSummable.mul_left _)
    _ ≤ _ := by
      rw [tsum_mul_left]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [amp, norm_prod] using hMass q r a

end TiltedIsing.Impl.RG.Weak51
