-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowHistory
public import TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Tactic

/-! # Cumulant readouts on the receiving mask of the actual finite window -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Dimers

/-- The actual finite-window cumulant descends to the receiving mask in
each of its vertices. Its covariance uses the auxiliary-period ratio
of the window. -/
theorem packet8_finiteWindowCumulant_projected_eq_of_mask
    {V : Type*} [Fintype V] [LinearOrder V] (w : Window) (g : ℝ) (j : ℕ) :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L j
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    ∀ X Y : V → Alg (irDim c w.L), (∀ i, Q (X i) = Q (Y i)) →
      Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (X i)))) =
      Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (Y i)))) := by
  classical
  intro c Q C X Y hXY
  have hrestrict (Z : Alg (irDim c w.L)) :
      Q (partialWick C (Q Z)) = Q (partialWick C Z) := by
    apply partialWick_lowModeProjection
    exact (packet7C3Parameters w.D).shellCovariance_eq_zero_off_lowShellModes c
      (packet7Radius_pos w.D) w.L j (zAt w g j)
  have hprod (s : List V) : Q (s.map X).prod = Q (s.map Y).prod := by
    simp only [map_list_prod, List.map_map]
    exact congrArg List.prod (congrArg (fun f => s.map f) (funext hXY))
  let C' := Matrix.diagonal C
  have hMoment (S : Finset V) :
      Q (phiEmbed (gaussianJointMoment (windowGaussianKernel C'.transpose)
        (windowGaussianKernel_det_ne_zero C'.transpose)
        (fun i => gaussianOccurrenceLift (splitAlg (X i))) S)) =
      Q (phiEmbed (gaussianJointMoment (windowGaussianKernel C'.transpose)
        (windowGaussianKernel_det_ne_zero C'.transpose)
        (fun i => gaussianOccurrenceLift (splitAlg (Y i))) S)) := by
    rw [gaussianOccurrenceLift_jointMoment, gaussianOccurrenceLift_jointMoment]
    simp only [show (fun i => splitAlg (X i)) = splitAlg ∘ X from rfl,
      show (fun i => splitAlg (Y i)) = splitAlg ∘ Y from rfl,
      ← List.map_map, ← map_list_prod splitAlg]
    have hW (Z : Alg (irDim c w.L)) :
        phiEmbed (externalCovarianceFunctional C' (splitAlg Z)) = partialWick C Z :=
      (LinearMap.congr_fun (partialWick_eq_external C) Z).symm
    simp only [hW]
    exact (hrestrict _).symm.trans ((congrArg (Q ∘ partialWick C) (hprod _)).trans (hrestrict _))
  change Q (phiEmbed (gaussianCovarianceJointCumulant C' _)) =
    Q (phiEmbed (gaussianCovarianceJointCumulant C' _))
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl (fun r _ => congrArg (_ • ·) ?_)
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : Function.Surjective f
  · simp only [ite_eq_left hf, map_list_prod, List.map_ofFn]
    exact congrArg (fun z : Fin r → Alg (irDim c w.L) => (List.ofFn z).prod)
      (funext fun i => hMoment (Finset.univ.filter fun k => f k = i))
  · simp [hf]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
