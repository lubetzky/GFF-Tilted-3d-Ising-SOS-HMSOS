-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSourceBlocks
import all TiltedIsing.Impl.RG.FiniteWindowStagedHigherFactoring

/-! # Repeated source labels in the stage-zero jet -/

public section

open TiltedIsing.Impl.Reference GMT20Parameters
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- A tuple of possibly repeated source labels gives the distinct-slot
mixed derivative of the initial action tested with the relabelled tuple.
The source amplitudes are added at each original label before applying
the finite UV Gaussian and logarithm. -/
theorem packet9PreparedStageZero_basisJet_eq_mixedDerivative_relabel
    (w : Window) (g : ℝ) {m k : ℕ} (F : Fourier m) (a : Fin k → Fin m)
    (hF : ContDiffAt ℂ k (packet9PreparedShellCoordinates w g F 0) 0)
    (S : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    iteratedFDeriv ℂ k (packet9PreparedShellCoordinates w g F 0) 0 (fun i => Pi.single (a i) 1) S =
      gmt20MixedDerivative (fun t => packet9PreparedShellCoordinates w g (F ∘ a) 0 t S) := by
  classical
  let Q : (Fin k → ℂ) →L[ℂ] (Fin m → ℂ) :=
    ∑ i : Fin k, (ContinuousLinearMap.proj i).smulRight (Pi.single (a i) 1)
  have hQ (t : Fin k → ℂ) (j : Fin m) : Q t j = ∑ i, if a i = j then t i else 0 := by
    simp only [Q, ContinuousLinearMap.sum_apply, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : a i = j
    · subst j
      simp
    · simp [h, Ne.symm h]
  have hBasis (i : Fin k) : Q (Pi.single i 1) = Pi.single (a i) 1 := by
    funext j
    rw [hQ, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · by_cases h : a i = j
      · subst j
        simp
      · simp [h, Ne.symm h]
    · intro l _ hl
      simp [hl]
  have hUV (t : Fin k → ℂ) : W w g (F ∘ a) 0 t = W w g F 0 (Q t) := by
    let P := packet7C3Parameters w.D
    change gmt20SignedUVWeight P _ _ _ _ (F ∘ a) _ _ t = gmt20SignedUVWeight P _ _ _ _ F _ _ (Q t)
    have hSource : gmt20SignedUVSourceTerm P packet7C3UVProfile w.L (w.M : ℤ) (F ∘ a) t =
        gmt20SignedUVSourceTerm P packet7C3UVProfile w.L (w.M : ℤ) F (Q t) := by
      simp only [gmt20SignedUVSourceTerm, Function.comp_apply, hQ, Finset.sum_smul]
      rw [Finset.sum_comm]
      symm
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single_of_mem (a i) (Finset.mem_univ (a i))]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
    unfold gmt20SignedUVWeight
    rw [hSource]
  have hPrep : packet9PreparedShellCoordinates w g (F ∘ a) 0 =
      packet9PreparedShellCoordinates w g F 0 ∘ Q := by
    funext t S
    simp only [packet9PreparedShellCoordinates, Function.comp_apply, hUV]
  have hDiff : ContDiffAt ℂ k (packet9PreparedShellCoordinates w g (F ∘ a) 0) 0 := by
    rw [hPrep]
    exact (by simpa only [map_zero] using hF : ContDiffAt ℂ k
      (packet9PreparedShellCoordinates w g F 0) (Q 0)).comp 0 Q.contDiff.contDiffAt
  let R : PreparedCoords w →L[ℂ] ℂ := ContinuousLinearMap.proj S
  unfold gmt20MixedDerivative
  change _ = iteratedFDeriv ℂ k (R ∘ packet9PreparedShellCoordinates w g (F ∘ a) 0) 0
    (fun i : Fin k => Pi.single i 1)
  rw [R.iteratedFDeriv_comp_left hDiff le_rfl, hPrep, iteratedFDeriv_at_zero_comp_linear Q hF]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, hBasis, R, ContinuousLinearMap.proj_apply]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
