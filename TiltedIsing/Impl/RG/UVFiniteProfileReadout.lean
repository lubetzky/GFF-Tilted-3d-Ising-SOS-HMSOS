-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShellUVFourierReadout
import TiltedIsing.Impl.RG.GaussianUVYTransferSupport
import Mathlib.Tactic

/-! # Fixed-period source amplitudes for finitely supported Fourier data -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock

/-- A common finite transfer set for the sampled profiles gives the same
physical source term at every cutoff, with the Fourier area factor included. -/
theorem packet9UV_sourceTerm_eq_finiteTransferAmplitudes
    {m : ℕ} (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (J : Fin m → ℤˣ → ℝ × ℝ → ℂ) (B : Finset (ℤ × ℤ))
    (hB : ∀ i w n, n ∉ B → J i w (packet8UVTransfer D L n) = 0) :
    let P := packet7C3Parameters D
    let e := Fintype.equivFin (↥B × ℤˣ)
    let n a := (e.symm a).1.val
    let w a := (e.symm a).2
    let W a := packet8UVPlaneWave L (w a) (packet8UVTransfer D L (n a))
    ∀ N (t : Fin m → ℂ),
      gmt20SignedUVSourceTerm P packet7C3UVProfile L N J t =
        gmt20SignedUVSourceTerm P packet7C3UVProfile L N W
          (fun a => ∑ i, t i * (J i (w a) (packet8UVTransfer D L (n a)) / (L : ℂ)^2)) := by
  classical
  intro P e n w W N t
  let A k χ := gmt20NativeProfileInsertion P packet7C3UVProfile L N
    (packet8UVPlaneWave L χ (packet8UVTransfer D L k))
  let f i k χ := (J i χ (packet8UVTransfer D L k) / (L : ℂ)^2) • A k χ
  have hEq (i : Fin m) :
      gmt20NativeProfileInsertion P packet7C3UVProfile L N (J i) =
        ∑ a, f i (n a) (w a) := by
    rw [packet8UVProfileInsertion_eq_sum_planeWaves D hL]
    change (∑ k ∈ packet8UVBox L N, ∑ χ, f i k χ) = _
    have hSum : (∑ k ∈ packet8UVBox L N, ∑ χ, f i k χ) = ∑ k ∈ B, ∑ χ, f i k χ := by
      refine Finset.sum_bij_ne_zero (fun k _ _ => k) ?_ ?_ ?_ ?_
      · intro k hk hn
        by_contra hkB
        exact hn (Finset.sum_eq_zero fun χ _ => by simp [f, hB i χ k hkB])
      · intro k₁ _ _ k₂ _ _ h
        exact h
      · intro k _ hn
        have hk : k ∈ packet8UVBox L N := by
          by_contra hk
          exact hn (Finset.sum_eq_zero fun χ _ => by
            have hz : A k χ = 0 :=
              packet8UVProfileInsertion_zero_of_notMem_box D hL N χ hk
            unfold f
            rw [hz, smul_zero])
        exact ⟨k, hk, hn, rfl⟩
      · intro k _ _
        rfl
    rw [hSum]
    calc
      _ = ∑ b : ↥B × ℤˣ, f i b.1.val b.2 := by
        rw [Fintype.sum_prod_type]
        exact (Finset.sum_coe_sort B (fun k => ∑ χ, f i k χ)).symm
      _ = _ := Fintype.sum_equiv e _ _ (fun b => by simp [n, w])
  unfold gmt20SignedUVSourceTerm
  simp_rw [hEq, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.sum_smul, mul_smul, f]
  rfl

end TiltedIsing.Impl.RG.Weak51
