-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceShellComparison

import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledScalar

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance stoppedS8BerezinRing : IsTopologicalRing (Algebra 2) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra 2) inferInstance

local instance stoppedS8BerezinSMul : ContinuousSMul ℂ (Algebra 2) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra 2).norm_smul_le).continuousSMul

local instance stoppedS8BerezinNorm : Norm (Algebra 2 →L[ℂ] ℂ) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℂ)

/-- The UV and regular Taylor rows on the common source disc, combined
with the two terminal bounds, give the normalized stopped Berezin estimate. -/
theorem s8Stopped_berezinComparison_of_scalarRows_and_terminalBounds
    {d lo c Cscalar Cterm : ℝ} (hd : 0 < d) (hlo : 0 < lo) (hc : 0 < c)
    (hScalar : 0 ≤ Cscalar) (hTerm : 0 ≤ Cterm) :
    ∃ M : ℝ, ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      (J : ℕ) (selected : Fin 2 → Fin G.modes) {E : Finset CoefficientRgEdge}
      (UV : CoefficientRgFiniteSource E → Algebra G.modes) (B : CoefficientRgFiniteSourceFunctional E)
      (r K C₀ Cbulk : ℝ), 0 ≤ r → 0 ≤ K → (E.card : ℝ) * K * r ≤ 1 / 2 →
    let a j X := grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV X) j)
    let W X := physicalT3NativeStoppedPolynomial G A u J selected (UV X)
    let b X := grassmannScalarPart 2 (W X)
    let conn X := finiteVolumeConnectedInteraction ((b X)⁻¹ • W X)
    let shell j X := physicalT3NativeSourceScalarIncrement (a j 0) (a j X) (a (j+1) 0) (a (j+1) X)
    let rate j := dyadicSourceTerm (1 / 2) c ((T.scale : ℝ) * A.shell.dStar.val) j
    let x := (T.scale : ℝ) ^ (-(1 / 2) : ℝ)
    d ≤ A.shell.dStar.val → (T.scale : ℝ) * infraredScale A.shell J ≤ 2 * lo →
    HmsosSampledScalarTaylorRows E r K (Real.exp (-c * Real.sqrt ((T.scale : ℝ) * A.shell.dStar.val)))
      (fun X => Complex.log (a 0 X / a 0 0) - B.ultraviolet X) →
    (∀ j < J, HmsosSampledScalarTaylorRows E r K (rate j) (fun X => shell j X - B.scaleTerm j X)) →
    ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ r → ‖X‖ ≤ B.smallerRadius →
    GrassmannEven (UV 0) → GrassmannEven (UV X) →
    (∀ j ≤ J, a j 0 ≠ 0) → (∀ j ≤ J, a j X ≠ 0) → b 0 ≠ 0 → b X ≠ 0 →
    B.tailConstant ≤ Cscalar → ‖conn 0‖ ≤ C₀ → ‖B.limit X‖ ≤ Cbulk →
    ‖physicalT3NativeSourceScalarIncrement (a J 0) (a J X) (b 0) (b X)‖ ≤ Cterm * x →
    ‖conn X - conn 0‖ ≤ Cterm * x →
    ‖berezin 2 ((b 0)⁻¹ • W X - Complex.exp (B.limit X) • ((b 0)⁻¹ • W 0))‖ ≤
      (Real.exp (Cbulk + C₀ + M) *
        ‖(berezin 2).toContinuousLinearMap‖ * M) * x := by
  let C := max (max Cscalar Cterm) (max 1 (c * Real.sqrt d)⁻¹)
  have hC : 0 ≤ C := hScalar.trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨L, _, hCompare⟩ :=
    physicalT3_nativeStoppedBerezin_sub_le_of_shellComparisons hd (mul_pos (show (0 : ℝ) < 2 by norm_num) hlo) hc
  refine ⟨C * L + Cterm, ?_⟩
  intro T G A u J selected E UV B r K C₀ Cbulk hr hK hDisc a W b conn shell rate x
    hFloor hStop huv hShell X hX hXB he₀ he₁ ha₀ ha₁ hb₀ hb₁ hTail hConn hBulk hTerminal hMixed
  have hN : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hx : 0 ≤ x := Real.rpow_nonneg hN.le _
  have hUV : ‖Complex.log (a 0 X / a 0 0) - B.ultraviolet X‖ ≤ C * x := by
    exact (sampledScalarTaylor_norm_le huv hr hK (Real.exp_pos _).le hDisc X hX).trans
      ((sampledScalar_uv_le hd hFloor hc hN).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hx))
  have hRegular (j) (hj : j < J) : ‖shell j X - B.scaleTerm j X‖ ≤ C * rate j := by
    have hRate : 0 ≤ rate j := by unfold rate dyadicSourceTerm dyadicWeight; positivity
    exact (sampledScalarTaylor_norm_le (hShell j hj) hr hK hRate hDisc X hX).trans
      (le_mul_of_one_le_left hRate ((le_max_left _ _).trans (le_max_right _ _)))
  have h := hCompare G A u J selected (UV 0) (UV X) he₀ he₁ hFloor hStop B X hXB
    C₀ Cbulk C Cterm hC hTerm ha₀ ha₁ hb₀ hb₁
    (hTail.trans ((le_max_left _ _).trans (le_max_left _ _))) hConn hBulk hUV
    (hTerminal.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hx))
    hRegular hMixed
  simpa only [add_assoc] using h

end

end TiltedIsing.Impl.RG.Packet3

end
