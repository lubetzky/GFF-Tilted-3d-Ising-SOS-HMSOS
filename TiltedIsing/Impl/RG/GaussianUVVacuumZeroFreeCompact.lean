-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.GaussianUVInputRevised
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCutoff
public import TiltedIsing.Impl.Reference.NativeUVInputC3CompactStatement
import TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumGuard
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import TiltedIsing.Impl.Reference.GMT17NativeShellProfile
import all TiltedIsing.Impl.Reference.GMT20UVRealVacuum
import Mathlib.Tactic

/-! # Uniform zero-free physical UV vacua -/

public section

open Filter Set
open scoped NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- Transport the compact-width vacuum guard to one physical coupling disc
using the common discriminant floor. The transport includes the first
admitted cutoff. -/
theorem packet8UVVacuumZeroFree_on_compact_of_transport {lo hi d₀ : ℝ}
    (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (hTransport :
      ∀ (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (k : ℤ)
      (hs : 0 < packet7InitialRadius G / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
      [Fact (0 < (packet7InitialRadius G / 2)*L)]
      (t : NativeUVC3TopDilation) (M : ℕ)
      (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
        nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) t M n) (g : ℂ),
      let s := packet7InitialRadius G / 2
      let T := s*L
      let hT := mul_pos hs hL
      let P := packet7C3Parameters G
      let N : ℤ := (M : ℤ)+k+1
      scalarPart (gmt20NativeUVWeight P packet7C3UVProfile (packet7InitialRadius G)
        packet7Gaussian g L N) =
        gaussianCovarianceFunctional (-nativeUVC3TopBandCovariance T hT t 0 M)
          (IsNilpotent.exp (referenceDensityTorusInteraction T hT (M+1)
            (g / (P.discriminant : ℂ))
            (referenceUV_potentialFourier T (nativeUVTorusPotential T s hT hs))))
    ) :
    ∃ γ > 0, ∀ D : AdaptedInfraredCutoffData, packet7InitialRadius D / 2 ∈ Icc lo hi →
      d₀ ≤ (packet7C3Parameters D).discriminant → Packet8UVVacuumZeroFree D γ := by
  let K := Icc lo hi
  have hpos : K ⊆ Ioi 0 := fun _ hw => hlo.trans_le hw.1
  obtain ⟨ε, hε, H⟩ := nativeUVC3TopVacuum_ne_zero_on_compact K isCompact_Icc hpos
  let γ := d₀ * ε
  have hγ : 0 < γ := mul_pos hd₀ hε
  refine ⟨γ, hγ, ?_⟩
  intro D hWidth hDisc
  let s := packet7InitialRadius D / 2
  have hs : 0 < s := hpos hWidth
  have hΔ := hd₀.trans_le hDisc
  refine ⟨hγ, ?_⟩
  intro L hsize N hcut u hu
  have hunit : packet8UVLengthUnit D = s := by
    dsimp [packet8UVLengthUnit, s, packet7InitialRadius]
    ring
  have hsize' : 8 ≤ s*L := by
    have h := hsize
    rw [packet8UVTorusSize, hunit] at h
    exact h
  have hrad : packet7InitialRadius D = 2*s := by
    dsimp [s, packet7InitialRadius]
    ring
  have hsL : 0 < s*L := by
    exact (show (0 : ℝ) < 8 by norm_num).trans_le hsize'
  have hL : 0 < L := by
    by_contra hL0
    have hprod : s*L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt hL0)
    linarith [hsize']
  have hT : 1 ≤ s*L := by
    exact (by norm_num : (1 : ℝ) ≤ 8).trans hsize'
  have hNpow : s ≤ (2 : ℝ)^N := by
    unfold gmt20NativeUVRadius at hcut
    rw [hrad] at hcut
    have hpow : (2 : ℝ)^(N+1) = 2 * (2 : ℝ)^N := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    rw [hpow] at hcut
    nlinarith
  obtain ⟨hs', k, hk, t, htopAll⟩ := packet7C3_selectedTopCarrier D
  have hsmall : ‖u / ((packet7C3Parameters D).discriminant : ℂ)‖ ≤ ε := by
    rw [norm_div, Complex.norm_of_nonneg hΔ.le, div_le_iff₀ hΔ]
    exact hu.le.trans (by
      simpa [γ, mul_comm] using mul_le_mul_of_nonneg_right hDisc hε.le)
  letI : Fact (0 < s*L) := ⟨hsL⟩
  have hnative : scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian u L N) ≠ 0 := by
    by_cases hsk : s = (2 : ℝ)^k
    · have hNk : k ≤ N := by
        apply (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
        simpa [hsk] using hNpow
      let M : ℕ := (N-k).toNat
      have hM : (M : ℤ) = N-k := by
        dsimp [M]
        exact Int.toNat_of_nonneg (by omega)
      have hidx : (M : ℤ) + (k-1) + 1 = N := by omega
      have hk' : (2 : ℝ)^(k-1) ≤ s := by
        rw [hsk]
        exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
      have hcutoff (n : ℤ × ℤ) :
          (packet7C3Parameters D).uvCutoff L N n =
            nativeUVC3TopCutoff (s*L) top M n := by
        have hbase : (packet7C3Parameters D).uvCutoff L N n =
            GMT17Native.chartProfile
              (s * (2 : ℝ)^(-N) * momentumNorm (referenceDensityShellMomentum (s*L) n)) := by
          calc
            (packet7C3Parameters D).uvCutoff L N n = nativeUVC3ScaleCutoff L N n :=
              (nativeUVC3ScaleCutoff_eq_uvCutoff D L N n).symm
            _ = GMT17Native.chartProfile
                (s * (2 : ℝ)^(-N) * planeNorm (adaptedMode (s*L) n)) :=
              nativeUVC3_uvCutoff_dilate s L hs hL N n
            _ = _ := by
              rw [show referenceDensityShellMomentum (s*L) n = adaptedMode (s*L) n from rfl]
              rfl
        have hexp : (2 : ℝ)^(-(M : ℤ)) = s * (2 : ℝ)^(-N) := by
          rw [hM, hsk]
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1
          omega
        rw [hbase]
        rw [nativeUVC3TopCutoff, one_mul, ← hexp]
      have htop : ∀ n, (packet7C3Parameters D).uvCutoff L
          ((M : ℤ)+(k-1)+1) n = nativeUVC3TopCutoff (s*L) top M n := by
        intro n
        rw [hidx]
        exact hcutoff n
      have htrans := hTransport D L hL (k-1)
        hs' hk' top M htop u
      rw [hidx] at htrans
      have hguard := H ⟨s, hWidth⟩ (s*L) hsL hT top M
        (u / ((packet7C3Parameters D).discriminant : ℂ)) hsmall
      rw [htrans]
      exact hguard
    · have hklt : (2 : ℝ)^k < s := lt_of_le_of_ne hk (Ne.symm hsk)
      have hNk : k < N := by
        by_contra hn
        have hpow : (2 : ℝ)^N ≤ (2 : ℝ)^k :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show N ≤ k by omega)
        linarith [hNpow]
      let M : ℕ := (N-k-1).toNat
      have hM : (M : ℤ) = N-k-1 := by
        dsimp [M]
        exact Int.toNat_of_nonneg (by omega)
      have hidx : (M : ℤ)+k+1 = N := by omega
      have htop : ∀ n, (packet7C3Parameters D).uvCutoff L
          ((M : ℤ)+k+1) n = nativeUVC3TopCutoff (s*L) t M n := by
        intro n
        exact htopAll L hL M n
      have htrans := hTransport D L hL k
        hs' hk t M htop u
      rw [hidx] at htrans
      have hguard := H ⟨s, hWidth⟩ (s*L) hsL hT t M
        (u / ((packet7C3Parameters D).discriminant : ℂ)) hsmall
      rw [htrans]
      exact hguard
  have hzero : (Fin.elim0 : Fin 0 → ℂ) = 0 := by
    funext i
    exact Fin.elim0 i
  rw [hzero, gmt20SignedUVWeight_zero]
  exact hnative

end TiltedIsing.Impl.RG.Weak51
