-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeSuccessorRooted
public import TiltedIsing.Impl.Reference.NativeSuccessorMarkedMask
import all TiltedIsing.Impl.Reference.NativeSuccessorRooted
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.Reference.ReceivingParity
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Tactic

/-! # Rooted native shell assembly from receiving-mask rows -/

public section

open PowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Dimers

/-- Each ordered Gaussian moment is determined on the receiving mask by
the reductions of its individual vertices. The ordered-partition formula
then gives the same compatibility for the joint cumulant. -/
theorem nativeReceivingCumulant_projected_eq_of_mask
    {V : Type*} [Fintype V] [LinearOrder V]
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L j
    let C := nativeReceivingCovariance D g L j
    ∀ X Y : V → Alg (irDim c L), (∀ i, Q (X i) = Q (Y i)) →
      Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (X i)))) =
      Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (Y i)))) := by
  classical
  intro c Q C X Y hXY
  have hrestrict (Z : Alg (irDim c L)) :
      Q (partialWick C (Q Z)) = Q (partialWick C Z) := by
    apply partialWick_lowModeProjection
    exact (packet7C3Parameters D).shellCovariance_eq_zero_off_lowShellModes c
      (packet7Radius_pos D) L j (nativeStepRatio D g j)
  have hprod (s : List V) : Q (s.map X).prod = Q (s.map Y).prod := by
    simp only [map_list_prod, List.map_map]
    exact congrArg List.prod (congrArg (fun f => s.map f) (funext hXY))
  let C' := Matrix.diagonal C
  have hM (S : Finset V) :
      Q (phiEmbed (gaussianJointMoment (windowGaussianKernel C'.transpose)
        (windowGaussianKernel_det_ne_zero C'.transpose) (fun i => gaussianOccurrenceLift (splitAlg (X i))) S)) =
      Q (phiEmbed (gaussianJointMoment (windowGaussianKernel C'.transpose)
        (windowGaussianKernel_det_ne_zero C'.transpose) (fun i => gaussianOccurrenceLift (splitAlg (Y i))) S)) := by
    rw [gaussianOccurrenceLift_jointMoment, gaussianOccurrenceLift_jointMoment]
    simp only [show (fun i => splitAlg (X i)) = splitAlg ∘ X from rfl,
      show (fun i => splitAlg (Y i)) = splitAlg ∘ Y from rfl,
      ← List.map_map, ← map_list_prod splitAlg]
    have hW (Z : Alg (irDim c L)) :
        phiEmbed (externalCovarianceFunctional C' (splitAlg Z)) = partialWick C Z := by
      exact (LinearMap.congr_fun (partialWick_eq_external C) Z).symm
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
    exact congrArg (fun z : Fin r → Alg (irDim c L) => (List.ofFn z).prod)
      (funext fun i => hM (Finset.univ.filter fun k => f k = i))
  · simp [hf]

private theorem torus_apply_idempotent {m : ℕ}
    (a : Fin (4*m) → ℂ) (ha : ∀ i, a i * a i = a i) (X : Alg m) :
    torus a (torus a X) = torus a X := by
  apply (basis m).ext_elem_iff.mpr
  intro u
  simp only [repr_torus]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg (· * (basis m).coord u X) (Finset.prod_congr rfl (fun i _ => ha i))

/-- The incoming masked ordinary and marked readouts suffice for each
rooted marked shell order. Unmasked input coordinates may be omitted from
the reconstruction. The summands use the original rows and the field
division is applied to the source root only. -/
theorem nativeMarkedOrder_hasSum_of_maskedRows
    {I H : Type}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j n : ℕ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L)
    let S := gmt20NativeSourcePotential P packet7C3UVProfile c packet7Gaussian g w w j L
    let div := rescaleEven (m := irDim c L) (nativeDivisor D g j)⁻¹
    let Q := nativeReceivingLowModeProjection c L j
    let C := nativeReceivingCovariance D g L j
    let b := basis (irDim c L)
    ∀ (Y : I → Alg (irDim c L)) (Z : H → Alg (irDim c L)),
      (∀ u, Summable (fun i => ‖b.coord u (Q (Y i))‖)) →
      (∀ u, HasSum (fun i => b.coord u (Q (Y i))) (b.coord u (Q A))) →
      (∀ u, Summable (fun i => ‖b.coord u (Q (Z i))‖)) →
      (∀ u, HasSum (fun i => b.coord u (Q (Z i))) (b.coord u (Q S))) →
      ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ X, read (Q X) = read X) →
        HasSum (fun p : H × (Fin n → I) => (n.factorial : ℂ)⁻¹ *
          read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
            (fun i => splitAlg (substitute (Fin.cons (α := fun _ => Alg (irDim c L)) (div (Z p.1)) (Y ∘ p.2) i))))))
          (read (coeff n (markedStepLogSeries (partialWick C) (substitute A) (substitute (div S))))) := by
  intro c P V A S div Q C b Y Z hYs hY hZs hZ read hRead
  let Slot : Fin (n+1) → Type := Fin.cases H (fun _ => I)
  let Rows : ∀ i, Slot i → Alg (irDim c L) :=
    Fin.cases (motive := fun i => Slot i → Alg (irDim c L)) (div ∘ Q ∘ Z) (fun _ => Q ∘ Y)
  let End : Fin (n+1) → Alg (irDim c L) := Fin.cons (div (Q S)) (fun _ => Q A)
  let F := centeredCumulantTest (Matrix.diagonal C) (n := n+1) read
  have hh (u) (X : Alg (irDim c L)) : b.coord u (div X) =
      (nativeDivisor D g j)⁻¹ ^ (u.card/2) * b.coord u X := coord_rescaleEven _ _ _
  have hRs (i u) : Summable (fun k => ‖b.coord u (Rows i k)‖) := by
    refine Fin.cases (motive := fun i => Summable (fun k => ‖b.coord u (Rows i k)‖))
      ?_ (fun _ => hYs u) i
    change Summable (fun k => ‖b.coord u (div (Q (Z k)))‖)
    simpa only [hh, norm_mul] using (hZs u).mul_left (‖(nativeDivisor D g j)⁻¹ ^ (u.card/2)‖)
  have hR (i u) : HasSum (fun k => b.coord u (Rows i k)) (b.coord u (End i)) := by
    refine Fin.cases (motive := fun i => HasSum (fun k => b.coord u (Rows i k)) (b.coord u (End i)))
      ?_ (fun _ => hY u) i
    change HasSum (fun k => b.coord u (div (Q (Z k)))) (b.coord u (div (Q S)))
    simpa only [hh] using (hZ u).mul_left ((nativeDivisor D g j)⁻¹ ^ (u.card/2))
  have hsum := (Fin.consEquiv Slot).hasSum_iff.mpr
    ((hasSum_basis_multilinear_of_slotCoordinates b F Rows End hRs hR).mul_left ((n.factorial : ℂ)⁻¹))
  have hDiv (X : Alg (irDim c L)) : Q (div X) = div (Q X) :=
    torus_rescale _ _ _
  have hSub (X : Alg (irDim c L)) : Q (substitute X) = substitute (Q X) :=
    torus_substitute_of_mode (fun k => if k ∈ lowShellModes c L j then 1 else 0) X
  have hId (X : Alg (irDim c L)) : Q (Q X) = Q X := by
    simp only [Q, nativeReceivingLowModeProjection_eq]
    apply torus_apply_idempotent
    intro i
    split_ifs <;> norm_num
  have hF (X X' : Fin (n+1) → Alg (irDim c L)) (h : ∀ i, Q (X i) = Q (X' i)) :
      F X = F X' := by
    have hc := nativeReceivingCumulant_projected_eq_of_mask D g L j
      (fun i => substitute (X i)) (fun i => substitute (X' i)) (fun i => by rw [hSub, hSub, h])
    have hc' := congrArg read hc
    change read (Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (X i)))))) =
      read (Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (X' i)))))) at hc'
    rw [hRead, hRead] at hc'
    simpa only [F, centeredCumulantTest_apply] using hc'

  let End' : Fin (n+1) → Alg (irDim c L) := Fin.cons (div S) (fun _ => A)
  have hEnd : F End = F End' := by
    apply hF
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · change Q (div (Q S)) = Q (div S)
      rw [hDiv, hDiv, hId]
    · exact hId A
  rw [hEnd] at hsum
  have hCoeff := coeff_nativeReceiving_markedStepLogSeries_eq_rootedCumulant D g L j S n
    (parityMap_gmt20NativeSourcePotential P packet7C3UVProfile c packet7Gaussian g w w j L)
  change coeff n (markedStepLogSeries (partialWick C) (substitute A) (substitute (div S))) =
    phiEmbed ((n.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (Fin.cons (α := fun _ => GaussianExternalAlgebra (irDim c L) (irDim c L))
          (splitAlg (substitute (div S))) (fun _ : Fin n => splitAlg (substitute A)))) at hCoeff
  rw [hCoeff, map_smul, map_smul, smul_eq_mul]
  have hEndEval (i : Fin (n+1)) : splitAlg (substitute (End' i)) =
      Fin.cons (α := fun _ => GaussianExternalAlgebra (irDim c L) (irDim c L))
          (splitAlg (substitute (div S))) (fun _ : Fin n => splitAlg (substitute A)) i :=
    Fin.cases rfl (fun _ => rfl) i
  simp only [F, centeredCumulantTest_apply, hEndEval] at hsum
  refine hsum.congr_fun fun p => ?_
  have hp : F (fun i => Rows i ((Fin.consEquiv Slot) p i)) =
      F (Fin.cons (α := fun _ => Alg (irDim c L)) (div (Z p.1)) (Y ∘ p.2)) := by
    apply hF
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · change Q (div (Q (Z p.1))) = Q (div (Z p.1))
      rw [hDiv, hDiv, hId]
    · exact hId (Y (p.2 k))
  exact congrArg (((n.factorial : ℂ)⁻¹) * ·)
    (by simpa only [F, centeredCumulantTest_apply] using hp.symm)

end TiltedIsing.Impl.Reference.Packet7R1
