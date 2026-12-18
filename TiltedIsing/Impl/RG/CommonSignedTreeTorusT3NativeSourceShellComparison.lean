-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRemainders
public import TiltedIsing.Impl.RG.CoefficientRgBulkSourceCarrier
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledScalar
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledScalar
import TiltedIsing.Impl.Transfer.HmsosCanonicalStoppedScalar

/-! # Assembly of the native finite-source remainders from shell estimates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance nativeSourceShellComparisonRing : IsTopologicalRing (Algebra 2) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra 2) inferInstance

local instance nativeSourceShellComparisonSMul : ContinuousSMul ℂ (Algebra 2) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra 2).norm_smul_le).continuousSMul

local instance nativeSourceShellComparisonScalarNorm : Norm (Algebra 2 →L[ℂ] ℂ) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℂ)

/-- The scalar tail and winding sum at the actual native stop give the
normalized Berezin comparison with a constant chosen before the torus
and its twist. The inputs are the ultraviolet and regular scalar
comparisons, the scalar bound on the last step, and the mixed estimate
at the terminal readout. See the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
theorem physicalT3_nativeStoppedBerezin_sub_le_of_shellComparisons
    {d hi c : ℝ} (hd : 0 < d) (hhi : 0 < hi) (hc : 0 < c) :
    ∃ L > 0,
      ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
        (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
        (J : ℕ) (selected : Fin 2 → Fin G.modes) (UV₀ UV₁ : Algebra G.modes),
        GrassmannEven UV₀ → GrassmannEven UV₁ →
        d ≤ A.shell.dStar.val → (T.scale : ℝ) * infraredScale A.shell J ≤ hi →
      ∀ {E : Finset CoefficientRgEdge} (B : CoefficientRgFiniteSourceFunctional E)
        (X : CoefficientRgFiniteSource E), ‖X‖ ≤ B.smallerRadius →
      ∀ (C₀ Cbulk Cscalar Cmixed : ℝ), 0 ≤ Cscalar → 0 ≤ Cmixed →
        let a₀ j := grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV₀ j)
        let a₁ j := grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV₁ j)
        let W₀ := physicalT3NativeStoppedPolynomial G A u J selected UV₀
        let W₁ := physicalT3NativeStoppedPolynomial G A u J selected UV₁
        let b₀ := grassmannScalarPart 2 W₀
        let b₁ := grassmannScalarPart 2 W₁
        let H := finiteVolumeConnectedInteraction (b₀⁻¹ • W₀)
        let R := finiteVolumeConnectedInteraction (b₁⁻¹ • W₁) - H
        let σuv := Complex.log (a₁ 0 / a₀ 0)
        let σshell j := physicalT3NativeSourceScalarIncrement (a₀ j) (a₁ j) (a₀ (j+1)) (a₁ (j+1))
        let σstop := physicalT3NativeSourceScalarIncrement (a₀ J) (a₁ J) b₀ b₁
        let x := (T.scale : ℝ) ^ (-(1 / 2) : ℝ)
        (∀ j ≤ J, a₀ j ≠ 0) → (∀ j ≤ J, a₁ j ≠ 0) → b₀ ≠ 0 → b₁ ≠ 0 →
        B.tailConstant ≤ Cscalar → ‖H‖ ≤ C₀ → ‖B.limit X‖ ≤ Cbulk →
        ‖σuv - B.ultraviolet X‖ ≤ Cscalar * x →
        ‖σstop‖ ≤ Cscalar * x →
        (∀ j < J, ‖σshell j - B.scaleTerm j X‖ ≤
          Cscalar * dyadicSourceTerm (1 / 2) c ((T.scale : ℝ) * A.shell.dStar.val) j) →
        ‖R‖ ≤ Cmixed * x →
        ‖berezin 2 (b₀⁻¹ • W₁ - Complex.exp (B.limit X) • (b₀⁻¹ • W₀))‖ ≤
          (Real.exp (Cbulk + C₀ + Cscalar * L + Cmixed) *
            ‖(berezin 2).toContinuousLinearMap‖ * (Cscalar * L + Cmixed)) * x := by
  obtain ⟨L, hL, hscalar⟩ := hmsosStoppedScalar_sub_le_of_shells d hi c hd hhi hc
  refine ⟨L, hL, ?_⟩
  intro T G A u J selected UV₀ UV₁ hEven₀ hEven₁ hfloor hstop E B X hX
    C₀ Cbulk Cscalar Cmixed hCs hCm a₀ a₁ W₀ W₁ b₀ b₁ H R σuv σshell σstop x
    ha₀ ha₁ hb₀ hb₁ htail hH hbulk huv hterminal hshell hmixed
  let σ := σuv + (∑ j ∈ Finset.range J, σshell j) + σstop
  have hN : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hσ : ‖σ - B.limit X‖ ≤ Cscalar * L * x :=
    hscalar A.shell T.scale J hfloor hN hstop B X hX σuv σstop σshell Cscalar
      hCs htail huv hterminal hshell
  have haug : b₁ = b₀ * Complex.exp σ :=
    physicalT3_nativeStoppedAugmentation_eq_exp_sourceScalars G A u J selected UV₀ UV₁
      ha₀ ha₁ hb₀ hb₁
  exact physicalT3_nativeStoppedBerezin_sub_le_of_connectedRemainders G A u J selected UV₀ UV₁
    hEven₀ hEven₁ (B.limit X) σ (mul_nonneg hCs hL.le) hCm hb₀ haug hH hbulk hσ hmixed

/-- Sum the positive source orders on the native scalar readouts using
one disc for the entire prefix. The coefficient inputs are at fixed,
possibly coincident source positions, as in Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalT3_nativeSourceScalarPieces_of_taylorRows
    {d hi c : ℝ} (hd : 0 < d) (hc : 0 < c)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes)
    {E : Finset CoefficientRgEdge} (B : CoefficientRgFiniteSourceFunctional E)
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    {r K : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (hdisc : (E.card : ℝ) * K * r ≤ 1 / 2)
    (hfloor : d ≤ A.shell.dStar.val) (hstop : (T.scale : ℝ) * infraredScale A.shell J ≤ hi) :
    let a j X := grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV X) j)
    let b X := grassmannScalarPart 2 (physicalT3NativeStoppedPolynomial G A u J selected (UV X))
    let uvd X := Complex.log (a 0 X / a 0 0) - B.ultraviolet X
    let shell j X := physicalT3NativeSourceScalarIncrement (a j 0) (a j X) (a (j+1) 0) (a (j+1) X)
    let terminal X := physicalT3NativeSourceScalarIncrement (a J 0) (a J X) (b 0) (b X)
    let x := (T.scale : ℝ) ^ (-(1 / 2) : ℝ)
    let rate j := dyadicSourceTerm (1 / 2) c ((T.scale : ℝ) * A.shell.dStar.val) j
    HmsosSampledScalarTaylorRows E r K
      (Real.exp (-c * Real.sqrt ((T.scale : ℝ) * A.shell.dStar.val))) uvd →
    (∀ j < J, HmsosSampledScalarTaylorRows E r K (rate j) (fun X => shell j X - B.scaleTerm j X)) →
    HmsosSampledScalarTaylorRows E r K (Real.sqrt (infraredScale A.shell J)) terminal →
    ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ r →
      ‖uvd X‖ ≤ (c * Real.sqrt d)⁻¹ * x ∧
      (∀ j < J, ‖shell j X - B.scaleTerm j X‖ ≤ rate j) ∧
      ‖terminal X‖ ≤ Real.sqrt hi * x := by
  intro a b uvd shell terminal x rate huv hshell hterminal X hX
  have hN : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hrate (j : ℕ) : 0 ≤ rate j := by
    unfold rate dyadicSourceTerm dyadicWeight
    positivity
  refine ⟨?_, fun j hj => sampledScalarTaylor_norm_le (hshell j hj) hr hK (hrate j) hdisc X hX, ?_⟩
  · exact (sampledScalarTaylor_norm_le huv hr hK (Real.exp_pos _).le hdisc X hX).trans
      (sampledScalar_uv_le hd hfloor hc hN)
  · have hhi : 2 * (hi / 2) = hi := by ring
    have h := sampledScalar_terminal_le hN (lo := hi / 2) (s := infraredScale A.shell J)
      (hhi.symm ▸ hstop)
    rw [hhi] at h
    exact (sampledScalarTaylor_norm_le hterminal hr hK (Real.sqrt_nonneg _) hdisc X hX).trans h

end

end TiltedIsing.Impl.RG.Packet3
