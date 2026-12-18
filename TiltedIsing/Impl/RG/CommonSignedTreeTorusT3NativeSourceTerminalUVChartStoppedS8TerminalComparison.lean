-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8TerminalRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalBounds

import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalPreparedRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularShellRows
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledScalar

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- The balanced prepared rows give both terminal estimates on the same
active grid. The bound for the prepared zero-source interaction leaves
room for the sourced difference before applying terminal stability. -/
theorem s8Stopped_terminalComparisons_of_preparedRows
    (b' : ℕ) (H lo I Gcap C : ℝ)
    (hlo : 0 < lo) (hGcap : 0 ≤ Gcap) (hC : 0 ≤ C) :
    ∃ ε > 0, ∃ D ≥ 0, ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
      (J : ℕ) (selected : Fin 2 → Fin G.modes) (r : ℝ)
      {m : ℕ} (act : Fin (m + 2) ↪ Fin G.modes)
      (X : CoefficientRgFiniteSource E),
    let s := infraredScale (physicalNativeShellChart A).shell J
    let g i := physicalT3TerminalCovariance G A J (u J).1 selected i i
    let a Y := grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV Y) J)
    let V Y := physicalT3NativeTerminalPrepared G A u J (UV Y) act
    let W Y := physicalT3NativeStoppedPolynomial G A u J selected (UV Y)
    let b Y := grassmannScalarPart 2 (W Y)
    let x := (T.scale : ℝ) ^ (-(1 / 2) : ℝ)
    m ≤ b' → rgTorusShapeNorm T ≤ H → ‖A.A.symm.toContinuousLinearMap‖ ≤ I →
    ‖KernelChart.z (u J).1‖ ≤ 1 / 4 →
    (∀ i, nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A (act i)) ≠ 0) →
    lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ 2 * lo →
    act ∘ Fin.natAdd m = selected →
    (∀ i, i ∉ Set.range (act ∘ Fin.castAdd 2) → g i = 0) →
    (∀ i, ‖g (act (Fin.castAdd 2 i)) / (T.scale : ℂ)‖ ≤ Gcap) →
    PhysicalT3NativeTerminalPreparedRows G A u UV J b' r C → ‖X‖ ≤ r →
    GrassmannEven (UV 0) → GrassmannEven (UV X) → a 0 ≠ 0 → a X ≠ 0 →
    ‖V 0‖ ≤ ε → D * x ≤ ε →
    b 0 ≠ 0 ∧ b X ≠ 0 ∧
    ‖physicalT3NativeSourceScalarIncrement (a 0) (a X) (b 0) (b X)‖ ≤ D * x ∧
    ‖finiteVolumeConnectedInteraction ((b X)⁻¹ • W X) -
      finiteVolumeConnectedInteraction ((b 0)⁻¹ • W 0)‖ ≤ D * x := by
  obtain ⟨B, hB, hPrepared⟩ :=
    physicalT3_nativeTerminalPrepared_sub_le_of_terminalMixedRowsD2 b' H lo I hlo
  obtain ⟨η, L, hη, hL, hTerminal⟩ :=
    physicalT3_nativeSourceTerminal_le_of_preparedDifference b' Gcap hGcap
  let C' := (5 / 4 : ℝ) ^ (b' + 2) * C
  have hC' : 0 ≤ C' := by dsimp only [C']; positivity
  let M := B * C' * Real.sqrt (2 * lo)
  let D := max M (L * M)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨η / 3, by positivity, D, hM.trans (le_max_left _ _), ?_⟩
  intro T G A u E UV J selected r m act X s g a V W b x
    hm hShape hInv hz hSupport hLo hHi hAct hCovSupport hCov hRows hX he₀ he₁ ha₀ ha₁ hV hSmall
  have hRows' := physicalT3_nativeTerminalMixedRowsD2_of_preparedRows G A u UV J b' r C hC hz hRows
  have hDifference := hPrepared G A u UV J r C' hC' hRows' X hX act hm hShape hInv hz hSupport hLo
  have hN : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hRate : 0 ≤ x := Real.rpow_nonneg hN.le _
  have hDiff : ‖V X - V 0‖ ≤ M * x := by
    refine hDifference.trans ?_
    rw [← Real.sqrt_eq_rpow, mul_assoc (B * C') _ x]
    exact mul_le_mul_of_nonneg_left (sampledScalar_terminal_le hN hHi) (mul_nonneg hB hC')
  have hV₀ : ‖V 0‖ < η := by linarith only [hV, hη]
  have hV₁ : ‖V X‖ < η := by
    have hDiffSmall := hDiff.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hRate).trans hSmall)
    rw [← sub_add_cancel (V X) (V 0)]
    exact (norm_add_le _ _).trans_lt (by linarith only [hDiffSmall, hV, hη])
  obtain ⟨hb₀, hb₁, hScalar, hMixed⟩ :=
    hTerminal m hm G A u J selected (UV 0) (UV X) act hAct hCovSupport hCov he₀ he₁ ha₀ ha₁ hV₀ hV₁
  have hLdiff : L * ‖V X - V 0‖ ≤ D * x := by
    calc
      _ ≤ L * (M * x) := mul_le_mul_of_nonneg_left hDiff hL.le
      _ = (L * M) * x := (mul_assoc _ _ _).symm
      _ ≤ D * x := mul_le_mul_of_nonneg_right (le_max_right _ _) hRate
  exact ⟨hb₀, hb₁, hScalar.trans hLdiff, hMixed.trans hLdiff⟩

end TiltedIsing.Impl.RG.Packet3

end
