-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalAfterFloor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedSelectedSupport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeContracts
import Mathlib.Tactic

/-! # The exceptional profile's selected Fourier support-line field -/

public section

open Classical TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
  TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The selected fast-line estimates give the support-line field of the
exceptional pin core, with the exact coefficient used by the S-8 profile
(Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem s8ExceptionalDatumPinCore_line_of_fastLineCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : {x : ℝ // 0 < x})
    {N : ℕ} {lo : ℝ} {hlo : 0 < lo}
    (C : UVSectionLongNativeFamilyMassInputs S pressure N lo hlo)
    {β : ℝ} {Nseed : ℕ} (x : S8ReceiverTuple S Nseed β)
    (hFastData : UVSectionLongNativeFastLineData (s8DatumOfTuple S x)
      C.κline C.Ci C.Cg C.Mline)
    (hFastLineNorm : UVSectionLongNativeFastLineNormCap (s8DatumOfTuple S x)
      C.κline C.Mline) :
    ∀ q, (∑' y,
      ENNReal.ofReal (4 * Real.exp 4) *
        (2 * vacuumTorusSelectedSupportLine
          (s8DatumOfTuple S x).T 0
          (uvTaggedSiteCovariance (s8DatumOfTuple S x).G
            (s8DatumOfTuple S x).frame
            (S.P.O (s8DatumOfTuple S x).i (s8DatumOfTuple S x).y)
            (S.P.cut (s8DatumOfTuple S x).i)
            ((s8DatumOfTuple S x).receiverRadius
              (s8DatumOfTuple S x).hReceiverPoint)
            (s8DatumOfTuple S x).G.sites 1) q y)) ≤
      ENNReal.ofReal (32 * Real.exp 4 *
        (C.Mline + 8 * ((C.Ci * 4 ^ jetMaxOrder) / (S.s.val / 2)))) := by
  let d := s8DatumOfTuple S x
  let a := 8 * Real.sqrt 3 * S.H.val * S.κ.val
  let sc := S.s.val / 2
  let Lfast := C.Mline + 8 * ((C.Ci * 4 ^ jetMaxOrder) / sc)
  have ha : 0 ≤ a := by
    dsimp [a]
    exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt S.H.property))
      (le_of_lt S.κ.property)
  have hFastRate : Real.rpow 2 (1 / 4 : ℝ) * a ≤ C.κline := by
    dsimp [a]
    exact C.hFastRate
  have hFast := uvSectionLongNativeFastLine_of_selectedData d hFastRate hFastData
  have hNorm : firstStepTorusWeightedNorm (Γ[d.T]) 0
      (fun q => (Fintype.card
          (HexCoord ⧸ rgPeriodLattice d.T.basis) : ℂ)⁻¹ *
        ∑ χ : AddChar (HexCoord ⧸ Γ[d.T]) ℂ,
          uvTaggedNativeFastSample d.G d.frame (S.P.O d.i d.y) 1 χ * χ (-q)) ≤ Lfast := by
    dsimp only [Lfast, sc] at hFast ⊢
    have hmono := firstStepTorusWeightedNorm_mono_weight (Γ[d.T])
      (f := fun q => (Fintype.card
        (HexCoord ⧸ rgPeriodLattice d.T.basis) : ℂ)⁻¹ *
          ∑ χ : AddChar (HexCoord ⧸ Γ[d.T]) ℂ,
            uvTaggedNativeFastSample d.G d.frame (S.P.O d.i d.y) 1 χ * χ (-q))
      (a' := 0) (a := a * Real.sqrt sc) (by positivity)
    have hFast' : firstStepTorusWeightedNorm (Γ[d.T]) (a * Real.sqrt sc)
        (fun q => (Fintype.card
          (HexCoord ⧸ rgPeriodLattice d.T.basis) : ℂ)⁻¹ *
          ∑ χ : AddChar (HexCoord ⧸ Γ[d.T]) ℂ,
            uvTaggedNativeFastSample d.G d.frame (S.P.O d.i d.y) 1 χ * χ (-q)) ≤
        firstStepPlanarWeightedNorm
            ((C.κline / Real.sqrt (Real.sqrt 2)) * Real.sqrt sc)
            (dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member) +
          8 * ((C.Ci * 4 ^ jetMaxOrder) / sc) := by
      simpa only [sc] using hFast
    have hPlanar : firstStepPlanarWeightedNorm
          ((C.κline / Real.sqrt (Real.sqrt 2)) * Real.sqrt sc)
          (dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member) +
        8 * ((C.Ci * 4 ^ jetMaxOrder) / sc) ≤
        C.Mline + 8 * ((C.Ci * 4 ^ jetMaxOrder) / sc) := by
      have hFastLineNorm' := hFastLineNorm
      have hFastLineNorm'' : firstStepPlanarWeightedNorm
          ((C.κline / Real.sqrt (Real.sqrt 2)) * Real.sqrt sc)
          (dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member) ≤ C.Mline :=
        hFastLineNorm'
      linarith [hFastLineNorm'']
    exact hmono.trans (hFast'.trans hPlanar)
  have hGeometry := uvSectionLongNativeGeometry_of_jointMember d
  have hlineRow (q : QuotientHexVertex (rgPeriodLattice d.T.basis)) :
      (∑' y, vacuumTorusSelectedSupportLine d.T 0
        (uvTaggedSiteCovariance d.G d.frame (S.P.O d.i d.y) (S.P.cut d.i)
          (d.receiverRadius d.hReceiverPoint) d.G.sites 1) q y) =
        ENNReal.ofReal (4 * firstStepTorusWeightedNorm (Γ[d.T]) 0
          (fun z => (Fintype.card
              (HexCoord ⧸ rgPeriodLattice d.T.basis) : ℂ)⁻¹ *
            ∑ χ : AddChar (HexCoord ⧸ Γ[d.T]) ℂ,
              uvTaggedNativeFastSample d.G d.frame (S.P.O d.i d.y) 1 χ * χ (-z))) := by
    exact uvTaggedSelectedSupportLine_row_le_of_quotientMass d.G d.frame
      (S.P.O d.i d.y) (S.P.cut d.i) (d.receiverRadius d.hReceiverPoint)
      d.hReceiverNonzero hGeometry.1 1 hGeometry.2 0 q
  intro q
  simp only [ENNReal.tsum_mul_left]
  rw [hlineRow]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hNorm (by norm_num))))).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * Real.exp 4)]
  congr 1
  ring

end TiltedIsing.Impl.RG.Packet3
