-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityMixedCalibratedHistoryRows
import TiltedIsing.Impl.RG.DensityTransferSampling
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeRoutedShellLimit
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import TiltedIsing.Impl.Reference.GMT17PureLocalPairLimit
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleShell
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import all TiltedIsing.Impl.Reference.FreeInsertion
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.SelectedCovarianceReadout
import TiltedIsing.Impl.RG.DensityTransferUnit
import Mathlib.Tactic

public section
namespace TiltedIsing.Impl.Reference.Packet7R1
open Filter Finset TiltedIsing.Impl.RG GMT20Parameters TwoBlock
open scoped Topology

theorem scalarPart_partialWick_eq_pairProducts {m : ℕ} (G : Fin m → ℂ) (W : Alg m) :
    scalarPart (partialWick G W) =
      ∑ S : Finset (Fin (4*m)), (basis m).repr W S *
        (if XiPairClosed S ∧ S.filter InPhiBlock = ∅ then ∏ i ∈ xiPairs S, G i
         else 0) := by
  conv_lhs => rw [← (basis m).sum_repr W]
  rw [map_sum, map_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, partialWick, Module.Basis.constr_basis]
  by_cases h : XiPairClosed S
  · rw [if_pos h, map_smul, smul_eq_mul, scalarPart, TwoBlock.coord_basis]
    simp only [h, true_and, mul_ite, mul_one, mul_zero]
  · simp only [h, false_and, if_false, map_zero]

theorem nativeReceivingMoment_eq_shellProducts
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (Z : Alg (irDim (packet7InitialRadius D) L)) :
    let c := packet7InitialRadius D
    let m := irDim c L
    let line (i : Fin m) :=
      let b := (irEquiv c L).symm i
      (L : ℂ)^2 * (packet7C3Parameters D).shellMultiplier c j
        (nativeStepRatio D g j) b.2 (adaptedMode L b.1.val)
    nativeReceivingMoment D g L j Z =
      (∑ S : Finset (Fin (4*m)), (basis m).repr (nativeReceivingWeight D g L j * Z) S *
        (if XiPairClosed S ∧ S.filter InPhiBlock = ∅ then ∏ i ∈ xiPairs S, line i
         else 0)) / nativeReceivingVacuum D g L j := by
  intro c m line
  have hC : nativeReceivingCovariance D g L j = line := by
    funext i
    obtain ⟨⟨b,w⟩, rfl⟩ := (irEquiv c L).surjective i
    simp only [nativeReceivingCovariance, line, Equiv.symm_apply_apply]
    exact shellCovariance_irEquiv_eq_mul_shellMultiplier _ _ _ _ _ b w
  rw [nativeReceivingMoment, hC, scalarPart_partialWick_eq_pairProducts]

theorem nativeReceivingHistoryRows_eq_moments_of_vacuum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (k j : ℕ)
    (Y : ℕ → Alg (irDim (packet7InitialRadius D) L))
    (X H : Alg (irDim (packet7InitialRadius D) L)) (hv : nativeReceivingVacuum D g L j ≠ 0) :
    let R := trimSourceTransfer (fun t => nativeReceivingPairStep D g L t (Y t))
      (fun t => (nativeOutgoingProbe D g w L t).comp (LinearMap.fst ℂ _ _))
      (fun t => (nativeSourceUnit D g w L t, 0))
    let x t := sourceRemainderEvolution (nativeReceivingRemainder D g w L) k t X
    let T b := sourceRemainderEvolution (nativeReceivingTransfer D g L) b j
    let M t := nativeReceivingMixed D g L t (Y t) (x t, 0)
    let P (Z : Alg (irDim (packet7InitialRadius D) L)) :=
      substitute (rescaleEven (nativeDivisor D g j)⁻¹ Z)
    let μ := nativeReceivingMoment D g L j
    let emit := scalarPart.comp (nativeReceivingMixed D g L j (Y j))
    emit (x j, 0) = μ (P (x j) * P (Y j)) - μ (P (x j)) * μ (P (Y j)) ∧
    emit (0, T k H) = μ (P (T k H)) ∧
    ∀ t, emit (0, T (t+1) (R t (x t, 0)).2) =
      μ (P (T (t+1) (M t - algebraMap ℂ _ (scalarPart (M t))))) := by
  intro R x T M P μ emit
  have h (Z : Alg (irDim (packet7InitialRadius D) L)) : emit (0, Z) = μ (P Z) :=
    scalarPart_nativeReceivingMixed_joint_of_vacuum D g L j (Y j) Z hv
  refine ⟨?_, h _, fun t => ?_⟩
  · simpa only [emit, μ, P, LinearMap.comp_apply, map_zero, add_zero] using
      scalarPart_nativeReceivingMixed_eq_moments D g L j (x j) (Y j) 0 hv
  · rw [h]
    have e : (R t (x t, 0)).2 = M t - algebraMap ℂ _ (scalarPart (M t)) := by
      simp [R, trimSourceTransfer, nativeReceivingPairStep, M]
    rw [e]

end TiltedIsing.Impl.Reference.Packet7R1
end
