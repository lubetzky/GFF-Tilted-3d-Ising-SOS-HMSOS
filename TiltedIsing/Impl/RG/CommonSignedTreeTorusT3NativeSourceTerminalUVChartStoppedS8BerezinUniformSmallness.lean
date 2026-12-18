-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8Berezin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8TerminalUniformSmallness

import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledScalar

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance stoppedS8PreparedBerezinRingUniformSmallness : IsTopologicalRing (Algebra 2) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra 2) inferInstance

local instance stoppedS8PreparedBerezinSMulUniformSmallness : ContinuousSMul ℂ (Algebra 2) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra 2).norm_smul_le).continuousSMul

local instance stoppedS8PreparedBerezinNormUniformSmallness : Norm (Algebra 2 →L[ℂ] ℂ) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℂ)

/-- Apply the terminal stability estimates to the prepared rows on the
same UV disc as the scalar comparisons, retaining both stopped augmentations. -/
theorem s8Stopped_berezinComparison_of_scalarRows_and_preparedRows_uniformSmallness
    (b' : ℕ) {d H lo I Gcap Cscalar c : ℝ} (hd : 0 < d) (hlo : 0 < lo)
    (hc : 0 < c) (hGcap : 0 ≤ Gcap) (hScalar : 0 ≤ Cscalar) :
    ∃ ε > 0, ∀ C : ℝ, 0 ≤ C → ∃ D ≥ 0, ∃ M : ℝ, ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      (J : ℕ) (selected : Fin 2 → Fin G.modes) {E : Finset CoefficientRgEdge}
      (UV : CoefficientRgFiniteSource E → Algebra G.modes) (B : CoefficientRgFiniteSourceFunctional E)
      (r K C₀ Cbulk : ℝ) {m : ℕ} (act : Fin (m + 2) ↪ Fin G.modes), 0 ≤ r → 0 ≤ K → (E.card : ℝ) * K * r ≤ 1 / 2 →
    let s := infraredScale (physicalNativeShellChart A).shell J
    let g i := physicalT3TerminalCovariance G A J (u J).1 selected i i
    let a j X := grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV X) j)
    let V X := physicalT3NativeTerminalPrepared G A u J (UV X) act
    let W X := physicalT3NativeStoppedPolynomial G A u J selected (UV X)
    let b X := grassmannScalarPart 2 (W X)
    let conn X := finiteVolumeConnectedInteraction ((b X)⁻¹ • W X)
    let shell j X := physicalT3NativeSourceScalarIncrement (a j 0) (a j X) (a (j+1) 0) (a (j+1) X)
    let rate j := dyadicSourceTerm (1 / 2) c ((T.scale : ℝ) * A.shell.dStar.val) j
    let x := (T.scale : ℝ) ^ (-(1 / 2) : ℝ)
    d ≤ A.shell.dStar.val → m ≤ b' → rgTorusShapeNorm T ≤ H → ‖A.A.symm.toContinuousLinearMap‖ ≤ I →
    ‖KernelChart.z (u J).1‖ ≤ 1 / 4 →
    (∀ i, nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A (act i)) ≠ 0) →
    lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ 2 * lo →
    act ∘ Fin.natAdd m = selected →
    (∀ i, i ∉ Set.range (act ∘ Fin.castAdd 2) → g i = 0) →
    (∀ i, ‖g (act (Fin.castAdd 2 i)) / (T.scale : ℂ)‖ ≤ Gcap) →
    PhysicalT3NativeTerminalPreparedRows G A u UV J b' r C → ‖V 0‖ ≤ ε → D * x ≤ ε →
    HmsosSampledScalarTaylorRows E r K (Real.exp (-c * Real.sqrt ((T.scale : ℝ) * A.shell.dStar.val)))
      (fun X => Complex.log (a 0 X / a 0 0) - B.ultraviolet X) →
    (∀ j < J, HmsosSampledScalarTaylorRows E r K (rate j) (fun X => shell j X - B.scaleTerm j X)) →
    ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ r → ‖X‖ ≤ B.smallerRadius →
    GrassmannEven (UV 0) → GrassmannEven (UV X) →
    (∀ j ≤ J, a j 0 ≠ 0) → (∀ j ≤ J, a j X ≠ 0) →
    B.tailConstant ≤ Cscalar → ‖conn 0‖ ≤ C₀ → ‖B.limit X‖ ≤ Cbulk →
    b 0 ≠ 0 ∧ b X ≠ 0 ∧
    ‖berezin 2 ((b 0)⁻¹ • W X - Complex.exp (B.limit X) • ((b 0)⁻¹ • W 0))‖ ≤
      (Real.exp (Cbulk + C₀ + M) *
        ‖(berezin 2).toContinuousLinearMap‖ * M) * x := by
  obtain ⟨ε, hε, hTerm⟩ :=
    s8Stopped_terminalComparisons_of_preparedRows_uniformSmallness b' H lo I Gcap hlo hGcap
  refine ⟨ε, hε, fun C hC => ?_⟩
  obtain ⟨D, hD, hTerm⟩ := hTerm C hC
  obtain ⟨M, hBerezin⟩ :=
    s8Stopped_berezinComparison_of_scalarRows_and_terminalBounds hd hlo hc hScalar hD
  refine ⟨D, hD, M, ?_⟩
  intro T G A u J selected E UV B r K C₀ Cbulk m act hr hK hDisc s g a V W b conn shell rate x
    hFloor hm hShape hInv hz hSupport hLo hHi hAct hCovSupport hCov hRows hV hSmall hUV hShell
    X hX hXB he₀ he₁ ha₀ ha₁ hTail hConn hBulk
  obtain ⟨hb₀, hb₁, hScalarTerm, hMixed⟩ :=
    hTerm G A u UV J selected r act X hm hShape hInv hz hSupport hLo hHi hAct hCovSupport hCov
      hRows hX he₀ he₁ (ha₀ J le_rfl) (ha₁ J le_rfl) hV hSmall
  refine ⟨hb₀, hb₁, ?_⟩
  exact hBerezin G A u J selected UV B r K C₀ Cbulk hr hK hDisc hFloor hHi hUV hShell
    X hX hXB he₀ he₁ ha₀ ha₁ hb₀ hb₁ hTail hConn hBulk hScalarTerm hMixed

end

end TiltedIsing.Impl.RG.Packet3

end
