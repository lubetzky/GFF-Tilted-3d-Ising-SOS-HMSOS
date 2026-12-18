-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVResidualDiagonalReadout
import TiltedIsing.Impl.RG.InfraredTorusImageTranslation
import TiltedIsing.Impl.RG.InfraredTorusRemainderFourier
import Mathlib.Tactic

/-! # Plane and winding terms of the shell-zero residual diagonal -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The rooted plane trace is at zero displacement. At nonzero periods
the same row is used with its shifted-flavour boundary character. -/
@[expose] noncomputable def uvResidualDiagonalTraceRow
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (hist : ConditionalRenormalizedTreesHistoryCoordinates 0)
    (w : Fin 2) (x : Pt) : ℂ :=
  shellInverseFourierInterpolation (uvResidualDiagonalTraceSymbol P O hist w) (x.1, x.2)

private theorem traceSymbol_unitChart_boundary_zero
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (hist : ConditionalRenormalizedTreesHistoryCoordinates 0) (w : Fin 2)
    (hR : jetWickAdaptedRadius (physicalNativeShellChart (movingNativeChart O)) 0 < Real.pi)
    (x : Fin 2 → ℝ) (hx : ∃ i, 1 / 2 ≤ |x i|) :
    infraredUnitChart (uvResidualDiagonalTraceSymbol P O hist w) x = 0 := by
  let D := physicalNativeShellChart (movingNativeChart O)
  let g := criticalComplexShells D (physicalShellRatio hist) false 0
  let q : ℝ × ℝ := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
  have hq : Real.pi ≤ momentumNorm q := by
    obtain ⟨i, hi⟩ := hx
    have hc : Real.pi ≤ |2 * Real.pi * x i| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    fin_cases i
    · exact hc.trans ((norm_fst_le q).trans (momentumProductNorm_le q))
    · exact hc.trans ((norm_snd_le q).trans (momentumProductNorm_le q))
  have hzero : g w q = 0 := by
    by_contra hg
    have hs : q ∈ adaptedInfraredMomentumAnnulus D 0 :=
      jetWickAdaptedRunningMultiplier_support D 0 w _ _ _ false hg
    have hb := jetShell_adaptedAnnulus_le_lowRadius D (le_refl 0) (⟨q.1, q.2⟩ : ℂ) hs
    rw [← jetKernelOneStep_momentumNorm] at hb
    exact (hR.not_ge (hq.trans hb))
  change _ * g w q = 0
  rw [hzero, mul_zero]

/-- The original finite spectral trace divided by its spatial volume is
the signed image series of the same plane trace row. This uses the
unmasked symbol of the contracted pair and keeps both flavour phases. -/
theorem uvResidualDiagonalTrace_hasSum_images_of_latticeDecay
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O)
    (hist : ConditionalRenormalizedTreesHistoryCoordinates 0)
    (hd : ∀ i, physicalTorusUVJetFactor G S O 0 i ≠ 0)
    (hR : jetWickAdaptedRadius (physicalNativeShellChart (movingNativeChart O)) 0 < Real.pi) :
    let P := sourceFastSetup S.family S.member
    let H := physicalTorusGridMatrix G (movingNativeChart O) 0 hist
    let f := uvResidualDiagonalTraceRow P O hist
    (∀ w, Continuous (uvResidualDiagonalTraceSymbol P O hist w)) →
    (∀ w, Summable (fun x => ‖f w x‖)) →
    let image (γ : Γ[T]) := ∑ w : Fin 2, G.flavorTwist O w γ.val * f w γ.val
    Summable (fun γ => ‖image γ‖) ∧
    HasSum image ((Fintype.card Q[T] : ℂ)⁻¹ *
      ∑ i, preparedUVResidualDiagonal G S O 0 i * H i i) := by
  intro P H f hcont hmass image
  let Γ := Γ[T]
  let τ := G.flavorTwist O
  let m := uvResidualDiagonalTraceSymbol P O hist
  have hτ : ∀ w x, ‖τ w x‖ = 1 := finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p
    (physicalTorusBoundary G) (fun x => by simp [physicalTorusBoundary,
      torusFirstStepOrientationCharacter_norm])
  have hterm (w : Fin 2) : Summable (fun γ : Γ => ‖τ w γ.val * f w γ.val‖) := by
    simp only [norm_mul, hτ, one_mul]
    exact (hmass w).comp_injective Subtype.val_injective
  have hs : Summable (fun γ => ‖image γ‖) :=
    (summable_sum fun w _ => hterm w).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun γ => norm_sum_le _ _)
  have hw (w : Fin 2) :
      (∑' γ : Γ, τ w γ.val * f w γ.val) = (Fintype.card Q[T] : ℂ)⁻¹ *
        ∑ χ : AddChar Q[T] ℂ, m w (finiteVolumeBBFGridMomentum Γ τ (w, χ)) := by
    have hf (q : ℝ × ℝ) (hq : |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi) :
        (∑' x : Pt, f w x * Complex.exp (-Complex.I * (momentumPairing q (x.1,x.2) : ℂ))) =
          m w q :=
      infraredSymbol_lattice_fourier _ (hcont w) (traceSymbol_unitChart_boundary_zero P O hist w hR)
        (hmass w).of_norm q hq
    have h := infraredTorusImageCovariance_fourier_of_lattice_fourier Γ (τ w) (hτ w)
      (f w) (hmass w) (m w) hf (0 : Pt)
    rw [infraredTorusImageCovariance_eq_image_sum] at h
    simpa [finiteVolumeBBFGridMomentum, momentumPairing] using h
  refine ⟨hs, hs.of_norm.hasSum_iff.mpr ?_⟩
  unfold image
  rw [Summable.tsum_finsetSum (fun w _ => (hterm w).of_norm)]
  simp_rw [hw]
  rw [← Finset.mul_sum]
  have hSample (i : Fin G.modes) : preparedUVResidualDiagonal G S O 0 i * H i i =
      m (G.grid i).1 (finiteVolumeBBFGridMomentum Γ τ (G.grid i)) :=
    uvResidualDiagonalTrace_eq_symbol_sample_of_ne_zero G S O hO hist i (hd i)
  congr 1
  let sample (u : FiniteVolumeBBFGrid Γ) := m u.1 (finiteVolumeBBFGridMomentum Γ τ u)
  calc
    (∑ w : Fin 2, ∑ χ : AddChar Q[T] ℂ, sample (w, χ)) = ∑ u, sample u :=
      (Fintype.sum_prod_type sample).symm
    _ = ∑ i, sample (G.grid i) := (Equiv.sum_comp G.grid sample).symm
    _ = _ := Finset.sum_congr rfl fun i _ => (hSample i).symm

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
