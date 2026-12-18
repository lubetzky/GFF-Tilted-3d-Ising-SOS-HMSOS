-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityReferenceJointEndpoint
import TiltedIsing.Impl.Reference.ReceivingTelescope

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Finset TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The joint component of a calibrated column is its propagated joint
seed plus one contribution for each step that joins the two labels.
The label-one input at a join follows the trimmed one-source evolution. -/
theorem nativeReceivingPairTrim_evolution_snd
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (Y : ℕ → Alg (irDim (packet7InitialRadius D) L)) (k j : ℕ)
    (X H : Alg (irDim (packet7InitialRadius D) L)) :
    let R := trimSourceTransfer (fun t => nativeReceivingPairStep D g L t (Y t))
      (fun t => (nativeOutgoingProbe D g w L t).comp (LinearMap.fst ℂ _ _))
      (fun t => (nativeSourceUnit D g w L t, 0))
    let U := nativeReceivingRemainder D g w L
    let T := nativeReceivingTransfer D g L
    (sourceRemainderEvolution R k j (X, H)).2 =
      sourceRemainderEvolution T k j H +
        ∑ t ∈ Ico k j, sourceRemainderEvolution T (t+1) j
          ((R t (sourceRemainderEvolution U k t X, 0)).2) := by
  intro R U T
  let S t := (U t).prodMap (T t)
  have hS (j : ℕ) : sourceRemainderEvolution S k j (X, H) =
      (sourceRemainderEvolution U k j X, sourceRemainderEvolution T k j H) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      by_cases hk : k ≤ j
      · simp only [sourceRemainderEvolution, ite_eq_left hk, LinearMap.comp_apply, ih, S,
          LinearMap.prodMap_apply]
      · simp [sourceRemainderEvolution, hk]
  have hDiff (t : ℕ) (x h : Alg (irDim (packet7InitialRadius D) L)) :
      (R t - S t) (x, h) = (0, (R t (x, 0)).2) := by
    have hJoin : R t (0, h) = (0, T t h) := by
      dsimp only [R, T]
      simp only [trimSourceTransfer, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.smulRight_apply, nativeReceivingPairStep_joint, LinearMap.fst_apply,
        map_zero, zero_smul, sub_zero]
    have hSplit : (x, h) = (x, 0) + (0, h) := by simp
    conv_lhs => rw [hSplit, map_add, LinearMap.sub_apply, LinearMap.sub_apply, hJoin]
    simp only [S, LinearMap.prodMap_apply, map_zero, Prod.sub_def, Prod.add_def,
      sub_self, sub_zero]
    rw [show (R t (x, 0)).1 = U t x from
      nativeReceivingPairTrim_fst D g w L Y t (x, 0), sub_self]
    change ((0 : Alg _) + 0, (R t (x, 0)).2 + 0) = _
    simp
  have h := sourceRemainderEvolution_sub_apply R S k j (X, H) (X, H)
  simp only [sub_self, map_zero, zero_add, hS, hDiff] at h
  apply sub_eq_iff_eq_add'.mp
  have h₂ := congrArg Prod.snd h
  simp only [Prod.sub_def] at h₂
  rw [h₂]
  change (LinearMap.snd ℂ _ _) (∑ t ∈ Ico k j,
      sourceRemainderEvolution R (t+1) j (0, (R t (sourceRemainderEvolution U k t X, 0)).2)) = _
  rw [map_sum]
  apply sum_congr rfl
  intro t _
  have hJoint (J : Alg (irDim (packet7InitialRadius D) L)) :
      sourceRemainderEvolution R (t+1) j (0, J) =
        (0, sourceRemainderEvolution T (t+1) j J) :=
    nativeReceivingPairTrim_evolution_joint D g w L Y (t+1) j J
  rw [hJoint]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
