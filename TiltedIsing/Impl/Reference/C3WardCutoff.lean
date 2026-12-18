-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticeTransport
public import TiltedIsing.Impl.RG.ReferenceLatticeSquareInstance
import TiltedIsing.Impl.RG.ReferenceLatticeBubble
import TiltedIsing.Impl.RG.ReferenceLatticeWardWidthParameters
import Mathlib.Tactic

/-! # Identical cutoff and interaction multipliers across the Ward length change

The proof of Proposition 5.50 [`thm:sharp-source-flow`]. The Ward transfer uses the original
square period and the original dyadic cutoff. The compact-width UV proof
uses the rescaled period and keeps the residual real top dilation.
-/

public section

open Filter MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters

/-- On an original square period the lattice Ward carrier samples exactly
the UV multiplier of the selected C.3 run, mode by mode. -/
theorem packet7C3WardCutoff_eq_native
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (L : ℝ) (hL : 0 < L) (N : ℕ) (n : ℤ × ℤ) :
    referenceLatticeCutoffMultiplier G.shell.referenceLatticeProfile (L • 1) N n =
      (packet7C3Parameters G).uvCutoff L N n := by
  rw [referenceLatticeCutoffMultiplier, referenceLatticeModeMomentum_smul_one_eq hL.ne',
    InfraredShellData.referenceLatticeProfile_chi, hχ, uvCutoff_eq]
  change GMT17Native.chartProfile (momentumNorm (((2 : ℝ)^N)⁻¹ • adaptedMode L n)) =
    GMT17Native.chartProfile ((2 : ℝ)^(-(N : ℤ)) * planeNorm (adaptedMode L n))
  have hm : momentumNorm (((2 : ℝ)^N)⁻¹ • adaptedMode L n) =
      ((2 : ℝ)^N)⁻¹ * momentumNorm (adaptedMode L n) :=
    momentumNorm_scale _ _ (by positivity)
  rw [hm, zpow_neg, zpow_natCast]
  rfl

/-- The periodic Fourier potential on a square carrier is the native
Gaussian multiplier with that period and width. -/
theorem packet7C3WardGaussian_eq_native
    (P : GMT20WardTorusParameters) (w : ℝ) (hw : 0 < w) (L : ℝ) (hL : 0 < L)
    (n : ℤ × ℤ) :
    (referenceLatticeWardWithGaussianWidth P w hw).adaptedPotentialFourier
        (referenceLatticePeriodicMomentum (L • 1) n) =
      gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian w hw) L n := by
  rw [referenceLatticePeriodicMomentum_smul_one_eq hL.ne']
  unfold GMT20WardTorusParameters.adaptedPotentialFourier gmt20NativeUVTransfer
    GMT20NativePotential.fourier
  apply integral_congr_ae
  filter_upwards [] with x
  change Complex.exp (-Complex.I *
      (dot ((2 * Real.pi / L) • ((n.1 : ℝ), (n.2 : ℝ))) x : ℂ)) *
      (referenceLatticeWardDilatedGaussian w x : ℂ) =
    (referenceLatticeWardDilatedGaussian w x : ℂ) *
      Complex.exp (-Complex.I * (dot ((2 * Real.pi / L) • ((n.1 : ℝ), (n.2 : ℝ))) x : ℂ))
  exact mul_comm _ _

/-- At a cofinal sequence of the Ward cutoff indices the same multipliers
are those of the transported C.3 top and its transported width. Thus the
Ward transfer can be taken in the original units without changing the
finite-cutoff interaction or replacing the residual top by a unit one. -/
theorem packet7C3WardCutoff_cofinal_transport
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) :
    let s := packet7InitialRadius G / 2
    ∃ hs : 0 < s, ∃ t : NativeUVC3TopDilation, ∃ I : ℕ → ℕ,
      Tendsto I atTop atTop ∧
      ∀ᶠ M in atTop, ∀ (L : ℝ), 0 < L → ∀ n : ℤ × ℤ,
        referenceLatticeCutoffMultiplier G.shell.referenceLatticeProfile (L • 1) (I M) n =
          nativeUVC3TopCutoff (s*L) t M n ∧
        (referenceLatticeWardWithGaussianWidth P 1 zero_lt_one).adaptedPotentialFourier
            (referenceLatticePeriodicMomentum (L • 1) n) =
          gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian s hs) (s*L) n := by
  intro s
  obtain ⟨hs,k,t,H⟩ := packet7C3_cutoff_and_gaussian_transport G
  let I (M : ℕ) := Int.toNat ((M : ℤ) + k + 1)
  refine ⟨hs, t, I, ?_, ?_⟩
  · refine tendsto_atTop_atTop.mpr fun b => ⟨Int.toNat ((b : ℤ) - k), fun M hM => ?_⟩
    change b ≤ ((M : ℤ) + k + 1).toNat
    omega
  · refine eventually_atTop.mpr ⟨(-k).toNat, fun M hM L hL n => ?_⟩
    have hI : (I M : ℤ) = (M : ℤ) + k + 1 := by
      dsimp only [I]
      omega
    refine ⟨?_, ?_⟩
    · rw [packet7C3WardCutoff_eq_native G hχ L hL, hI]
      exact (H L hL M n).1
    · rw [packet7C3WardGaussian_eq_native P 1 zero_lt_one L hL]
      exact (H L hL M n).2

end TiltedIsing.Impl.Reference
