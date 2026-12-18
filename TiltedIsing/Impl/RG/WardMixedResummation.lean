-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardMixedCumulantCoefficient
public import TiltedIsing.Impl.RG.WardUVStemMeasuredIdentity
import all TiltedIsing.Impl.Reference.ReceivingSeries
import all TiltedIsing.Impl.Reference.ReceivingInteraction
import TiltedIsing.Impl.Reference.SelectedCenteredProjectedResummation

/-! # Vacuum-normalized resummation of the signed mixed shell -/

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference TwoBlock Packet7R1 PowerSeries

noncomputable local instance wardMixedFinite (m : ℕ) : FiniteDimensional ℂ (Alg m) :=
  Module.Finite.of_basis (basis m)

noncomputable local instance wardMixedRing (m : ℕ) : NormedRing (Alg m) :=
  firstSourceFiniteAlgebraNormedRing (Alg m)

noncomputable local instance wardMixedAlgebra (m : ℕ) : NormedAlgebra ℂ (Alg m) :=
  firstSourceFiniteAlgebraNormedAlgebra (Alg m)

local instance wardMixedComplete (m : ℕ) : CompleteSpace (Alg m) :=
  firstSourceFiniteAlgebra_complete (Alg m)

set_option backward.isDefEq.respectTransparency false in
private theorem wardMarkedStep_hasSum_normalized {m n : ℕ} (F : Alg m →ₗ[ℂ] Alg n)
    (hF : F 1 = 1) {X : Alg m} (hX : scalarPart X = 0) (J : Alg m)
    (hW : scalarPart (F (expTrunc X)) ≠ 0)
    (hs : Summable (fun r => ‖coeff r (markedStepLogSeries F X J)‖)) :
    HasSum (fun r => coeff r (markedStepLogSeries F X J))
      (normalizedWeightInsertion (F (expTrunc X)) (F (expTrunc X * J))) := by
  let M := firstSourceExternalMomentSeries F X
  let S := markedStepLogSeries F X J
  let Z := F (expTrunc X)
  have he : Z * (∑' r, coeff r S) = F (expTrunc X * J) := calc
    _ = (∑' r, coeff r M) * (∑' r, coeff r S) := by rw [momentSeries_tsum F hX]
    _ = ∑' r, coeff r (M * S) := tsum_coeff_mul _ _ (momentSeries_summable F hX) hs
    _ = _ := by
      rw [show M * S = markedStepMomentSeries F X J from momentSeries_mul_markedStepLogSeries F hF X J,
        markedStepMomentSeries, momentSeries_tsum _ hX]
      rfl
  have hEq : normalizedWeightInsertion Z (F (expTrunc X * J)) = ∑' r, coeff r S := by
    change inverseWeight Z * F (expTrunc X * J) = _
    rw [← he, ← mul_assoc, inverseWeight_mul hW, one_mul]
  rw [hEq]
  exact hs.of_norm.hasSum

private theorem wardMarkedStep_coeff_mul_hasSum {A : Type*} [NormedRing A] [CompleteSpace A]
    (U V : PowerSeries A) (hU : Summable (fun r => ‖coeff r U‖))
    (hV : Summable (fun r => ‖coeff r V‖)) :
    HasSum (fun r => coeff r (U*V)) ((∑' r, coeff r U) * ∑' r, coeff r V) := by
  rw [tsum_coeff_mul U V hU hV]
  have h : Summable (fun r => coeff r (U*V)) := by
    simpa only [coeff_mul] using (summable_norm_sum_mul_antidiagonal_of_summable_norm hU hV).of_norm
  exact h.hasSum

set_option backward.isDefEq.respectTransparency false in
private theorem wardMarkedStep_eval_product {m : ℕ}
    (U V : PowerSeries (Alg m)) (u v : Alg m)
    (hU : Summable (fun r => ‖coeff r U‖)) (hV : Summable (fun r => ‖coeff r V‖))
    (hu : HasSum (fun r => coeff r U) u) (hv : HasSum (fun r => coeff r V) v) :
    HasSum (fun r => coeff r (U*V)) (u*v) := by
  rw [← hu.tsum_eq, ← hv.tsum_eq]
  exact wardMarkedStep_coeff_mul_hasSum U V hU hV

/-- The mixed cumulant series resums to the fresh native Wick insertion
under the same scalar vacuum logarithm as the one-mark shell. This
identity retains the scalar coefficient as well as every field degree. -/
theorem wardFreshCore_coord_hasSum_of_vacuumLog {m : ℕ}
    (C : Fin m → ℂ) (V x y : Alg m)
    (hV : scalarPart (substitute V) = 0)
    (hX : parityMap _ (splitAlg (substitute V)) = splitAlg (substitute V))
    (hx : parityMap _ (splitAlg (substitute x)) = splitAlg (substitute x))
    (hy : parityMap _ (splitAlg (substitute y)) = splitAlg (substitute y))
    (hW : scalarPart (partialWick C (expTrunc (substitute V))) ≠ 0)
    (hLog : Summable (fun k => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute V)) k‖))
    (u : Finset (Fin (4*m))) :
    HasSum (fun r => (basis m).coord u
      (phiEmbed ((r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (Fin.lastCases (splitAlg (substitute y))
          (Fin.lastCases (splitAlg (substitute x)) (fun _ : Fin r => splitAlg (substitute V)))))))
      ((basis m).coord u (freshCore C V x y)) := by
  letI : IsTopologicalAddGroup (Alg m) := SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI : IsBoundedSMul ℂ (Alg m) := IsBoundedSMul.of_norm_smul_le (wardMixedAlgebra m).norm_smul_le
  letI : ContinuousSMul ℂ (Alg m) := IsBoundedSMul.continuousSMul
  let F := partialWick C
  let X := substitute V
  let J := substitute x
  let K := substitute y
  let S := markedStepLogSeries F X
  let Z := F (expTrunc X)
  let M (I : Alg m) := normalizedWeightInsertion Z (F (expTrunc X * I))
  have hs (I : Alg m) : Summable (fun r => ‖coeff r (S I)‖) :=
    summable_norm_markedStepLogSeries_of_vacuumLog F (partialWick_one C) hV I hLog
  have hM (I : Alg m) : HasSum (fun r => coeff r (S I)) (M I) :=
    wardMarkedStep_hasSum_normalized F (partialWick_one C) hV I hW (hs I)
  have hProd : HasSum (fun r => coeff r (S J * S K)) (M J * M K) :=
    wardMarkedStep_eval_product (S J) (S K) (M J) (M K) (hs J) (hs K) (hM J) (hM K)
  have h := (hM (J*K)).sub hProd
  have hCore : M (J*K) - M J * M K = freshCore C V x y := by
    simp only [M, Z, F, X, J, K, freshCore, LinearMap.sub_apply, LinearMap.compr₂_apply,
      LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply, map_mul]
  rw [hCore] at h
  have hcoord := h.map ((basis m).coord u) ((basis m).coord u).continuous_of_finiteDimensional
  refine hcoord.congr_fun fun r => ?_
  rw [← wardMixedStepLog_coeff_eq_cumulant C X J K hX hx hy r, map_sub]
  rfl

end TiltedIsing.Impl.RG.Weak51.WardMerger
