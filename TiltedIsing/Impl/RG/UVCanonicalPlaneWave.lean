-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVPlaneWaveWard
public import TiltedIsing.Impl.Reference.C3WardSpatialSource
import TiltedIsing.Impl.Reference.C3WardFreeCalibration

/-! # Canonical transport of one plane-wave density -/

public section

open MeasureTheory
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The actual plane-wave vertex on the physical carrier is the
masked canonical vertex integrated against the positive periodic
character. Its bare source and length conversions are explicit. -/
theorem packet9UV_planeWaveInsertion_eq_canonical
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius D / 2)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius D / 2)
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ)
    (htop : ∀ n, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius D / 2)*L) top M n)
    (w : ℤˣ) (n : ℤ × ℤ) :
    let s := packet7InitialRadius D / 2
    let P := packet7C3Parameters D
    let N : ℤ := (M : ℤ)+k+1
    let T := s*L
    let hT := mul_pos hs hL
    let b := gmt20NativeUVRadius N
    let d := irDim b L
    let E := referenceDensityTorusFieldModeEquiv T hT (M+1)
    let e := ((irEquiv b L).symm.toEmbedding.trans
      (packet7C3_uvMode_topEmbedding s L hs hL k hk M)).trans E.toEmbedding
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let keep i := nativeUVC3TopCutoff T top M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
    let F := (ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e a)).comp (gmt20NativeUVBareColourMap d)
    F (gmt20NativeProfileInsertion P packet7C3UVProfile L N
      (packet8UVPlaneWave L w (packet8UVTransfer D L n))) =
      ((s : ℂ) * (L : ℂ)^2 / ((P.sqrtDisc : ℂ) * (T : ℂ)^2)) •
        ExteriorAlgebra.map (packet7C3FourierMask keep) (∫ z : ReferenceUVSquareTorus T,
          (referenceUV_densityPhase T (-n) z • referenceUV_densityOnTorus T hT (M+1) (decide (w = 1)) z :
            Algebra (Fintype.card (ReferenceDensityTorusFieldMode T hT (M+1))))) := by
  classical
  intro s P N T hT b d E e a keep F
  rw [show gmt20NativeProfileInsertion P packet7C3UVProfile L N
      (packet8UVPlaneWave L w (packet8UVTransfer D L n)) = _ from
    packet9UV_planeWaveInsertion_eq_freeWardTest D hL N w n]
  have ha (p : ℤ × ℤ) (hp : p ∉ ({n} : Finset (ℤ × ℤ))) :
      (if p = n then (1 : ℂ) else 0) = 0 := by
    simpa using hp
  have h := packet7C3WardTestedDensity_eq_transportedSpatial D L hL k hs hk top M htop
    0 w {n} (fun p => if p = n then 1 else 0) ha
  dsimp only at h
  simpa only [packet7C3WardInitialDensity_zero, mul_one, packet7C3WardSpatialProfile,
    Finset.sum_singleton, ite_true, one_mul] using h

end TiltedIsing.Impl.RG.Weak51
