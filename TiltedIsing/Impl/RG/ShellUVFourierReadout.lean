-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInput
import all TiltedIsing.Impl.RG.GaussianUVYTransferSupport
import TiltedIsing.Impl.RG.ReferenceTerminalTailAdapted

/-! # Finite-cutoff plane-wave decomposition of the retained source insertion -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- Expand an arbitrary source profile into exactly the torus Fourier transfers seen by
the native cutoff insertion. The factor (L^{-2}) converts Fourier data to amplitudes for
the (L^2)-normalized plane waves used in the ultraviolet coefficient dictionary. -/
theorem packet8UVProfileInsertion_eq_sum_planeWaves
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (N : ℤ)
    (Jhat : ℤˣ → ℝ × ℝ → ℂ) :
    gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N Jhat =
      ∑ n ∈ packet8UVBox L N, ∑ w : ℤˣ,
        (Jhat w (packet8UVTransfer D L n) / (L : ℂ)^2) •
          gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
            (packet8UVPlaneWave L w (packet8UVTransfer D L n)) := by
  classical
  have hL₂ : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hL.ne')
  let B := packet8UVBox L N
  let P := packet7C3Parameters D
  let J' : ℤˣ → ℝ × ℝ → ℂ := fun w k =>
    ∑ n ∈ B, ∑ v : ℤˣ,
      (Jhat v (packet8UVTransfer D L n) / (L : ℂ)^2) *
        packet8UVPlaneWave L v (packet8UVTransfer D L n) w k
  have hJ (a d : ℤ × ℤ) (ha : a ∈ irModes (gmt20NativeUVRadius N) L)
      (hd : d ∈ irModes (gmt20NativeUVRadius N) L) (w : ℤˣ) :
      J' w (P.modeMomentum L d - P.modeMomentum L a) =
        Jhat w (P.modeMomentum L d - P.modeMomentum L a) := by
    rw [show P.modeMomentum L d - P.modeMomentum L a = packet8UVTransfer D L (d - a) from
      packet9_modeMomentum_sub P L a d]
    have hn : d - a ∈ B := transfer_mem_box hL N ha hd
    dsimp only [J']
    rw [Finset.sum_eq_single (d - a)]
    · rw [Finset.sum_eq_single w]
      · simp only [packet8UVPlaneWave, true_and, ite_true]
        exact div_mul_cancel₀ _ hL₂
      · intro v _ hv
        simp [packet8UVPlaneWave, Ne.symm hv]
      · exact fun hh => (hh (Finset.mem_univ w)).elim
    · intro n _ hne
      have hkn : packet8UVTransfer D L (d - a) ≠ packet8UVTransfer D L n :=
        fun he => hne ((transfer_injective D hL he).symm)
      simp [packet8UVPlaneWave, hkn]
    · exact fun hh => (hh hn).elim
  let insert : (ℤˣ → ℝ × ℝ → ℂ) →ₗ[ℂ] Alg (irDim (gmt20NativeUVRadius N) L) :=
    { toFun := gmt20NativeProfileInsertion P packet7C3UVProfile L N
      map_add' := by
        intro f g
        unfold gmt20NativeProfileInsertion
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
      map_smul' := by
        intro z f
        unfold gmt20NativeProfileInsertion
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
        exact smul_comm _ _ _ }
  have hInsert : insert Jhat = insert J' := by
    change gmt20NativeProfileInsertion P packet7C3UVProfile L N Jhat =
      gmt20NativeProfileInsertion P packet7C3UVProfile L N J'
    unfold gmt20NativeProfileInsertion
    dsimp only
    apply congrArg (fun x => ((P.Z : ℂ) * (L : ℂ)^4)⁻¹ • x)
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun d hd =>
      Finset.sum_congr rfl fun w _ => ?_
    rw [hJ a d ha hd w]
  change insert Jhat = _
  rw [hInsert]
  have hJsum : J' = ∑ n ∈ B, ∑ v : ℤˣ,
      (Jhat v (packet8UVTransfer D L n) / (L : ℂ)^2) •
        packet8UVPlaneWave L v (packet8UVTransfer D L n) := by
    ext w k
    simp only [J', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hJsum, map_sum]
  simp_rw [map_sum, map_smul]
  rfl

end TiltedIsing.Impl.RG.Weak51
