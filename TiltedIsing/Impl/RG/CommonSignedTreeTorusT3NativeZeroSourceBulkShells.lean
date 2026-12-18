-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceCausalRatio
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
import TiltedIsing.Impl.RG.CommonSignedTreePhysicalBounds
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularReadout
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.JetKernelLocalBound
import Mathlib.Tactic

/-! # Shell controls for the same native bulk history as the vacuum comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

/-- The full running shell, including its curvature divisor, has uniform
line and Gram controls on the actual native prefix. A common bound
on the stored quartics gives the ratio guard on every earlier entry.
The working spatial weight may be chosen below the certified cap. -/
theorem physicalT3_nativeBulkShells_of_quarticBound (support : ℝ) (hSupport : 0 < support) :
    ∃ cap e₀ κCap I c₁ cΓ : ℝ, 0 < cap ∧ 0 < e₀ ∧ 0 < κCap ∧ 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∀ (i : W.weights) (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar),
    let A := movingNativeChart (P.O i y)
    let D := physicalNativeShellChart A
    ∀ (V : JetKernel A.shell.p) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
    PhysicalT3ReferenceHistory A V u →
    ∀ (e κ : ℝ), 0 ≤ e → e ≤ e₀ → 0 ≤ κ → κ ≤ κCap →
    (∀ j, ‖((u j).1 (Fin.last j)).1.2.2‖ ≤ e) →
    ‖jetAdaptedMomentumInverse D‖ ≤ I ∧
      (∀ j, SourceRGShellBounds D j κ c₁ cΓ (PhysicalT2BulkHistory.shells A V j)) ∧
      (∀ j, ‖KernelChart.z (u j).1‖ ≤ 1 / 4) := by
  obtain ⟨I, cap, η, κCap, c₁, cΓ, hI, hCap, hη, hκCap, hc₁, hcΓ, hShell⟩ :=
    physicalNativeRunningShells_of_supportBound support hSupport
  obtain ⟨capRatio, eRatio, C, hCapRatio, heRatio, hC, hRatio⟩ :=
    physicalT3_nativeReferenceRatio_le_of_quarticBound support hSupport
  let ζ := min η (1 / 4 : ℝ)
  have hζ : 0 < ζ := lt_min hη (by norm_num)
  let e₀ := min eRatio (Real.sqrt (ζ / C))
  have he₀ : 0 < e₀ := lt_min heRatio (Real.sqrt_pos.2 (div_pos hζ hC))
  refine ⟨min cap capRatio, e₀, κCap, max 1 (2 * I), c₁, cΓ, lt_min hCap hCapRatio, he₀, hκCap,
    le_max_left .., hc₁, hcΓ, ?_⟩
  intro W s b P hs i y A D V u hHist e κ he hActivity hκ hκle hQuartic
  have heMass : C * e ^ 2 ≤ ζ := by
    have h := pow_le_pow_left₀ he (hActivity.trans (min_le_right ..)) 2
    rw [Real.sq_sqrt (div_nonneg hζ.le hC.le)] at h
    calc
      _ ≤ C * (ζ / C) := mul_le_mul_of_nonneg_left h hC.le
      _ = ζ := mul_div_cancel₀ ζ hC.ne'
  have hz (j : ℕ) : ‖KernelChart.z (u j).1‖ ≤ ζ :=
    ((hRatio W s b P (hs.trans (min_le_right ..)) i y V u hHist e he
      (hActivity.trans (min_le_left ..)) hQuartic j).1).trans heMass
  have hBounds (j : ℕ) := hShell i.val (P.fast i) rfl (P.support_eq i).le
    (hs.trans (min_le_left ..)) y (P.O i y) (P.chart i y) j (u j).1 (fun k => by
      have hk : k.val ≤ j := Nat.le_of_lt_succ k.isLt
      have hEq : physicalShellRatio (u j).1 k.val = KernelChart.z (u k.val).1 :=
        hHist.scalar_prefix.2 j k.val hk
      have h : ‖physicalShellRatio (u j).1 k.val‖ ≤ η := by
        rw [hEq]
        exact (hz k.val).trans (min_le_left η (1 / 4))
      simpa only [physicalShellRatio, dite_eq_left hk, Fin.eta] using h)
  refine ⟨(hBounds 0).1.trans (le_max_right ..), ?_, fun j => (hz j).trans (min_le_right ..)⟩
  intro j
  have h := (hBounds j).2.2
  obtain ⟨ctrl⟩ := h.1.2
  rw [PhysicalT2BulkHistory.shells, ← hHist.eq_state j]
  exact ⟨⟨h.1.1, coefficientRgReferenceTreeControl_of_smallerWeight ctrl hκ hκle⟩, h.2⟩

/-- The initial seed, the residual local bound and the trim bound give
the prepared norm at every shell in that shell's incoming field units. -/
theorem PhysicalT2BulkHistory.preparedNorm_le_of_seed_local_trim
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (κ ρ δ Bseed Blocal Btrim : ℝ) (hδ : 0 ≤ δ)
    (hBseed : 0 ≤ Bseed) (hBlocal : 0 ≤ Blocal) (hBtrim : 0 ≤ Btrim) :
    let D := physicalNativeShellChart A
    let s := infraredScale D.shell
    let H := PhysicalT2BulkHistory.prescription A V
    V.normAt κ ρ (s 0) ≤ ENNReal.ofReal (Bseed * δ) →
    (∀ j, ((H.localCoefficients (j + 1)).magnitude : ℝ) ≤ Blocal * δ) →
    (∀ j, (@JetKernel.trim (jetF54SamplingKernel D) _
      (PhysicalT2BulkHistory.normalized A V (j + 1)) D.shell (j + 1)).normAt κ ρ (s (j + 1)) ≤
        ENNReal.ofReal (Btrim * δ)) →
    ∀ j, (PhysicalT2BulkHistory.input A V j).normAt κ ρ (s j) ≤
      ENNReal.ofReal ((Bseed + (6 * ρ ^ 2 + ρ ^ 4) * Blocal + Btrim) * δ) := by
  intro D s H hSeed hLocal hTrim j
  have hFactor : 0 ≤ 6 * ρ ^ 2 + ρ ^ 4 := by positivity
  cases j with
  | zero =>
    have hInput : PhysicalT2BulkHistory.input A V 0 = V :=
      physicalT2_firstInput A V (jetFlowLocalEncode (V.localReadout (s 0)))
    rw [hInput]
    apply hSeed.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hFactor hBlocal) |>.trans
        (le_add_of_nonneg_right hBtrim)) hδ
  | succ j =>
    have hs : 0 < s (j + 1) := div_pos D.shell.dStar.property (by positivity)
    rw [PhysicalT2BulkHistory.input_succ A V j]
    refine (JetKernel.add_normAt_le _ _ κ ρ (s (j + 1)) hs.le).trans ?_
    have hLoc := (JetKernel.localize_normAt_le A.shell.p κ ρ (s (j + 1)) hs
      (H.localCoefficients (j + 1))).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hLocal j) hFactor))
    refine (add_le_add hLoc (hTrim j)).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hFactor (mul_nonneg hBlocal hδ)) (mul_nonneg hBtrim hδ)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [hBseed] : (6 * ρ ^ 2 + ρ ^ 4) * Blocal + Btrim ≤
        Bseed + (6 * ρ ^ 2 + ρ ^ 4) * Blocal + Btrim) hδ

end TiltedIsing.Impl.RG.Packet3
