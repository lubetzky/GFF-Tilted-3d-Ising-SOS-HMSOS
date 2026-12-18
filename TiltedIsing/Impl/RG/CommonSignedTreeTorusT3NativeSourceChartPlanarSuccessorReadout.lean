-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarOrderReadout
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarOrderConvergence
import Mathlib.Tactic

/-! # Literal running planar successor on a fixed quotient word -/

public section

namespace TiltedIsing.Impl.RG

open Transfer

/-- Absolute convergence permits reading the signed successor by connected
order on a retained quotient word. The seed is the input of the running
recursion, so the identity allows the native covariance-corrected seed. -/
theorem sourcedPlanarWord_succ_eq_orderSum_of_positionLifts
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    {E : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource E → SourceRGRawKernel)
    (hδ₀ : δ₀ 0 = fun _ _ _ => 0) (j : ℕ) (A : CoefficientRgFiniteSource E)
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hz : H.normalization j ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (R : NNReal)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → (ℤ × ℤ) ⧸ Γ) :
    let Y := HmsosSampledShellPositionLifts Γ x
    let V := (sourceRGSourceFreeInput D shells H V₀ j).value
    let δ := sourceRGSourceFieldDifference D shells H V₀ δ₀
    let C := sourceRGPairing D shells j
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase (v : Y) := ∏ i, χ (α i) (v.val i)
    let w (v : Y) := (H.normalization j)⁻¹ ^ (n / 2) * phase v
    let raw (r : ℕ) (K : SourceRGRawKernel) (v : Y) :=
      hmsosSampledShell_planarRawOrder C K r n α v.val
    let row (r : ℕ) (v : Y) :=
      w v * (raw r (sourceRGRawAdd V (δ j A)) v - raw r V v)
    SourceRGOrdinaryWickWordBudget C (fun t => sourceRGRawAdd V (δ j t))
      ρ (infraredScale D.shell j) (H.normalization j) R →
    Summable (fun p : Y × ℕ => ‖row p.2 p.1‖) →
    (∑' v : Y, phase v * δ (j + 1) A n α v.val) = ∑' r, ∑' v : Y, row r v := by
  intro Y V δ C χ phase w raw row hWick hJoint
  rw [Summable.tsum_comm (f := fun (v : Y) (r : ℕ) => row r v) hJoint.of_norm]
  apply tsum_congr
  intro v
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hδ : δ j 0 = fun _ _ _ => 0 := sourceRGSourceFieldDifference_zero D shells H V₀ δ₀ hδ₀ j
  have hInput : sourceRGRawAdd V (δ j 0) = V := by
    rw [hδ]
    funext n a z
    exact add_zero _
  have hOrd : Summable (fun r => raw r V v) := by
    have h := (hmsosSampledShell_planarRawOrder_norm_summable_of_ordinaryWickBudget C
      (fun t => sourceRGRawAdd V (δ j t)) hρ hs hz R hWick n α v.val).of_norm
    rwa [hInput] at h
  have hw : w v ≠ 0 := by
    apply mul_ne_zero (pow_ne_zero _ (inv_ne_zero hz))
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    dsimp only [χ]
    split_ifs <;> exact (AddChar.val_isUnit _ _).ne_zero
  have hDiff : Summable (fun r => raw r (sourceRGRawAdd V (δ j A)) v - raw r V v) :=
    (summable_mul_left_iff hw).mp (hJoint.prod_factor v).of_norm
  have hFull : Summable (fun r => raw r (sourceRGRawAdd V (δ j A)) v) :=
    (hDiff.add hOrd).congr (fun _ => sub_add_cancel _ _)
  have hRead (K : SourceRGRawKernel) (hK : Summable (fun r => raw r K v)) :
      (∑' r, raw r K v) = sourceRGRawGaussianStep C K n α v.val :=
    hmsosSampledShell_planarRawOrder_tsum_eq_gaussianStep _ _ _ _ _ ((summable_nat_add_iff 1).mpr hK)
  dsimp only [row]
  rw [tsum_mul_left, hFull.tsum_sub hOrd, hRead _ hFull, hRead _ hOrd]
  change phase v * sourceRGSourceFieldDifference D shells H V₀ δ₀ (j + 1) A n α v.val = _
  simp only [sourceRGSourceFieldDifference, sourceRGRawNormalize, sourceRGRawSub, w, mul_assoc]
  rw [mul_left_comm (phase v)]

end TiltedIsing.Impl.RG

end
