-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardGaussianProductSlot
import all TiltedIsing.Impl.Reference.ReceivingLabelledSeries
import TiltedIsing.Impl.RG.ReferenceUVFormalTraceProductCoefficients
import Mathlib.Tactic

/-! # Labelled product insertion for the mixed Ward term -/

public section

open MvPowerSeries

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open Grassmann TiltedIsing.Impl.Reference.Packet7R1

/-- Opening the product insertion gives the signed mixed cumulant and
the disconnected terms for each allocation of the ordinary labels. -/
theorem wardGaussianCumulant_labels_productSlot
    {V : Type*} [Fintype V] [LinearOrder V] {m n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (X : V → GaussianExternalAlgebra m n)
    (hX : ∀ i, parityMap _ (X i) = X i) (g p q : V) (hproduct : X g = X p * X q)
    (S : Finset V) (hg : g ∉ S) (hp : p ∉ S) (hq : q ∉ S) (hpq : p ≠ q) :
    let K (T : Finset V) := gaussianCovarianceJointCumulant C (fun i : T => X i)
    K (insert g S) = K (insert q (insert p S)) +
      ∑ T ∈ S.powerset, K (insert p T) * K (insert q (S \ T)) := by
  classical
  intro K
  let W := referenceUV_formalSourceLog (referenceUV_gaussianPartitionSeries C X hX)
  let A (T : Finset V) := coeff (referenceUV_labelIndex T) W
  have hd := wardGaussianLog_pderiv_productSlot C X hX g p q hproduct
  change pderiv g W = _ at hd
  have hc := congrArg (coeff (referenceUV_labelIndex S)) hd
  rw [map_add, coeff_mul_labelIndex] at hc
  have hsingle (T : Finset V) (k : V) (hk : k ∉ T) :
      coeff (referenceUV_labelIndex T) (pderiv k W) = A (insert k T) := by
    rw [coeff_pderiv, labelIndex_insert _ _ hk]
    simp [A, hk]
  have hdouble : coeff (referenceUV_labelIndex S) (pderiv p (pderiv q W)) =
      A (insert q (insert p S)) := by
    rw [coeff_pderiv, labelIndex_insert _ _ hp, hsingle _ _ (by simp [hq, Ne.symm hpq])]
    simp [hp]
  rw [hsingle _ _ hg, hdouble] at hc
  have hsum : (∑ T ∈ S.powerset, coeff (referenceUV_labelIndex T) (pderiv p W) *
      coeff (referenceUV_labelIndex (S \ T)) (pderiv q W)) =
      ∑ T ∈ S.powerset, A (insert p T) * A (insert q (S \ T)) := by
    apply Finset.sum_congr rfl
    intro T hT
    rw [hsingle _ _ (fun h => hp ((Finset.mem_powerset.mp hT) h)),
      hsingle _ _ (fun h => hq (Finset.mem_sdiff.mp h).1)]
  rw [hsum] at hc
  let E : Algebra.even n →ₐ[ℂ] Algebra n := (Algebra.even n).val
  have hK (T : Finset V) : E (A T) = K T := formalGaussianLog_coeff_labelIndex C X hX T
  simpa only [map_add, map_sum, map_mul, hK] using congrArg E hc

end TiltedIsing.Impl.RG.Weak51.WardMerger
