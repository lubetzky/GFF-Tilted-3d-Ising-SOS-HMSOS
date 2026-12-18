-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeUnaryRead
import TiltedIsing.Impl.Reference.SelectedCenteredProjectedReadoutSum
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic

/-! # Proper unary readout on a reconstructed marked input -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A reconstruction of the incoming marked field on the receiving mask
also reconstructs its tested self-contraction. -/
theorem routeB_nativeUnaryProbe_hasSum_of_projectedCoordinates
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (hL : 0 < L) {ι : Type*} :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L j
    0 < c/2*L →
    planeNorm (adaptedMode L (0,0)) ≤ c / 2^j →
    ∀ (word : ι → Alg (irDim c L)) (S : Alg (irDim c L)),
      (∀ u, HasSum (fun l => (basis _).coord u (Q (word l))) ((basis _).coord u (Q S))) →
      HasSum (fun l => nativeOutgoingProbe D g w L (j+1) (nativeSelfContraction D g L j (word l)))
        (nativeOutgoingProbe D g w L (j+1) (nativeSelfContraction D g L j S)) := by
  intro c Q hT hmesh word S hRead
  let read := nativeOutgoingProbe D g w L (j+1)
  let div := rescaleEven (m := irDim c L) (nativeDivisor D g j)⁻¹
  let C := nativeReceivingCovariance D g L j
  let test : Alg (irDim c L) →ₗ[ℂ] ℂ :=
    read.comp ((partialWick C).comp (substitute.toLinearMap.comp div)) - read.comp div
  have hTest (X : Alg (irDim c L)) : test X = read (nativeSelfContraction D g L j X) := by
    change read (partialWick C (substitute (div X))) - read (div X) = _
    have h := routeB_nativeOutgoingDiagonal_zero_eq_carry_add_self D g w L j X
    rw [← nativeOutgoingProbe_rescale D g w L j X] at h
    change read (partialWick C (substitute (div X))) = read (div X) + _ at h
    rw [h, add_sub_cancel_left]
  have hMask (X : Alg (irDim c L)) : test (Q X) = test X := by
    as_aux_lemma =>
      let f (k : Fin (irDim c L)) : ℂ := if k ∈ lowShellModes c L j then 1 else 0
      have hQ : Q = torus (f ∘ blockMode) := nativeReceivingLowModeProjection_eq c L j
      have hDiv : div (Q X) = Q (div X) := by
        rw [hQ]
        exact (torus_rescale (f ∘ blockMode) (nativeDivisor D g j)⁻¹ X).symm
      have hSub : Q (substitute (div X)) = substitute (Q (div X)) := by
        rw [hQ]
        exact torus_substitute_of_mode f (div X)
      have hProj Y : read (Q Y) = read Y :=
        nativeOutgoingProbe_lowModeProjection D g w L j (j+1) hmesh Y
      have hc : 0 < c := by
        have hHalf := pos_of_mul_pos_left hT hL.le
        linarith
      have hW : Q (partialWick C (Q (substitute (div X)))) =
          Q (partialWick C (substitute (div X))) :=
        partialWick_lowModeProjection c L j C
          ((packet7C3Parameters D).shellCovariance_eq_zero_off_lowShellModes c
            hc L j (nativeStepRatio D g j)) (substitute (div X))
      change read (partialWick C (substitute (div (Q X)))) - read (div (Q X)) =
        read (partialWick C (substitute (div X))) - read (div X)
      rw [hDiv, ← hSub, hProj]
      exact congrArg (fun z => z - read (div X))
        (((hProj _).symm.trans (congrArg read hW)).trans (hProj _))
  let B := basis (irDim c L)
  have hExpand (X : Alg (irDim c L)) : test X = ∑ u, B.coord u X * test (B u) := by
    as_aux_lemma =>
      have h := congrArg test (B.sum_repr X)
      simpa only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply] using h.symm
  have hSum : HasSum (fun l => test (Q (word l))) (test (Q S)) := by
    as_aux_lemma =>
      rw [hExpand (Q S)]
      have h := hasSum_sum (s := Finset.univ) (fun u _ => (hRead u).mul_right (test (B u)))
      exact h.congr_fun fun l => hExpand (Q (word l))
  simpa only [hMask, hTest] using hSum

end TiltedIsing.Impl.Reference.Packet7R1
