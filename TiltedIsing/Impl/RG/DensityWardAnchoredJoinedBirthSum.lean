-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferHistoryRouting
import all TiltedIsing.Impl.RG.DensityTransferHistoryRouting
public import TiltedIsing.Impl.RG.DensityWardReceivingHistory
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The joined terminal graph is linear in its even two-source insertion.
The other vertices and the ordinary factorial stay fixed. -/
theorem p8Graph_lastCases_sum {ι : Type*} (S : Finset ι) {n : ℕ}
    (c L : ℝ) (C : Fin (irDim c L) → ℂ) (r : ℕ)
    (V : Fin n → Alg (irDim c L)) (X : ι → Alg (irDim c L))
    (hV : ∀ k, parityMap _ (V k) = V k) (hX : ∀ a ∈ S, parityMap _ (X a) = X a)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) :
    p8Graph c L C r (Fin.lastCases (∑ a ∈ S, X a) V) read =
      ∑ a ∈ S, p8Graph c L C r (Fin.lastCases (X a) V) read := by
  classical
  let m := irDim c L
  let W (k : Fin (n+1)) := splitAlg (substitute (Fin.lastCases 0 V k))
  let F := (firstSourceCumulantMultilinear
    (externalCovarianceFunctional (d := m) (Matrix.diagonal C))).toLinearMap W (Fin.last n)
  let M := F.comp (splitAlg.toLinearMap.comp substitute.toLinearMap)
  have hApply (x : Alg m) (hx : parityMap _ x = x) :
      p8Graph c L C r (Fin.lastCases x V) read =
        (r.factorial : ℂ)⁻¹ * (read (phiEmbed (M x))) := by
    have hEven (k : Fin (n+1)) : parityMap _ (Fin.lastCases x V k) = Fin.lastCases x V k := by
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simpa only [Fin.lastCases_last] using hx
      · simpa only [Fin.lastCases_castSucc] using hV k
    have hW : Function.update W (Fin.last n) (splitAlg (substitute x)) =
        fun k => splitAlg (substitute (Fin.lastCases x V k)) := by
      funext k
      refine Fin.lastCases ?_ (fun a => ?_) k
      · simp only [Function.update_self, Fin.lastCases_last]
      · simp only [Function.update_of_ne (Fin.castSucc_ne_last a), W, Fin.lastCases_castSucc]
    have hCum : M x = gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun k => splitAlg (substitute (Fin.lastCases x V k))) := by
      change firstSourceCumulantMultilinear _
        (Function.update W (Fin.last n) (splitAlg (substitute x))) = _
      rw [hW, firstSourceCumulantMultilinear_gaussian]
    rw [← p8Graph_eq c L C r _ hEven read, ← hCum, map_smul, map_smul, smul_eq_mul]
  have hSum : parityMap _ (∑ a ∈ S, X a) = ∑ a ∈ S, X a := by
    rw [map_sum]
    exact Finset.sum_congr rfl hX
  rw [hApply _ hSum, map_sum, map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => (hApply _ (hX a ha)).symm

/-- At a fixed terminal order the actual joint Ward graph is the sum of
the UV and earlier-shell birth graphs, with the terminal divisor applied
to each propagated insertion. -/
theorem wardAbsorbedMarks_jointGraph_eq_sum_birthGraphs
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (w₁ w₂ : ℤˣ)
    (a₁ a₂ : (ℤ × ℤ) → ℂ) (j r : ℕ) :
    let c := packet7InitialRadius D
    let A := packet7C3WardAbsorbedMarks D g L w₁ w₂ a₁ a₂
    let R := nativeReceivingTransfer D g L
    let birth t := (nativeReceivingPairStep D g L t (A t).2.1 ((A t).1, 0)).2
    let J (t : Option (Fin j)) := t.elim (sourceRemainderEvolution R 0 j (A 0).2.2)
      (fun t => sourceRemainderEvolution R (t.val+1) j (birth t.val))
    let divide := rescaleEven (m := irDim c L) (nativeDivisor D g j)⁻¹
    let graph (x : Alg (irDim c L)) :=
      p8Graph c L (nativeReceivingCovariance D g L j) r
        (Fin.lastCases (divide x) (fun _ : Fin r => p8Exponent D g L j)) scalarPart
    (∀ t, parityMap _ (J t) = J t) →
    graph (A j).2.2 = ∑ t, graph (J t) := by
  intro c A R birth J divide graph hJ
  have h := wardAbsorbedMarks_joint_eq_signedBirthSum D g L w₁ w₂ a₁ a₂ j
  have hSum : (A j).2.2 = ∑ t, J t := by
    rw [Fintype.sum_option]
    change (A j).2.2 = sourceRemainderEvolution R 0 j (A 0).2.2 +
      ∑ t : Fin j, sourceRemainderEvolution R (t.val+1) j (birth t.val)
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => sourceRemainderEvolution R (t+1) j (birth t))]
    exact h
  rw [hSum]
  unfold graph
  rw [map_sum]
  refine p8Graph_lastCases_sum Finset.univ c L _ r _ _ (fun _ => p8Exponent_even D g L j) ?_ _
  intro t _
  rw [parityMap_rescaleEven, hJ t]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
