-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusWindingAnalyticEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeAnalytic

/-! # Signed Taylor readouts for every positive ordered source word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer

private theorem sourceMonomial_wordTaylor_sameOrder
    {E : Finset CoefficientRgEdge} {m : ℕ} (w v : Fin m → E) (c : ℂ) :
    coefficientRgSourceTaylorReadout (fun X : CoefficientRgFiniteSource E => c * ∏ j, X (v j)) w =
      (m.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m), if v = w ∘ π then c else 0 := by
  unfold coefficientRgSourceTaylorReadout
  rw [(vacuumSourceMonomial_hasSeries v c).iteratedFDeriv_eq_sum_of_completeSpace]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  simp only [vacuumSourceMonomialSeries, dite_true, Fin.cast_refl,
    ContinuousMultilinearMap.smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.proj_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
    List.prod_ofFn, smul_eq_mul]
  by_cases h : v = w ∘ π
  · rw [ite_eq_left h]
    simp [h, Function.comp_apply]
  · rw [ite_eq_right h]
    have hi : ∃ i, v i ≠ w (π i) := by
      by_contra! heq
      exact h (funext heq)
    obtain ⟨i, hi⟩ := hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne hi 1), mul_zero]

private theorem sourceMonomial_wordTaylor_neOrder
    {E : Finset CoefficientRgEdge} {m n : ℕ} (w : Fin n → E) (v : Fin m → E)
    (c : ℂ) (hm : n ≠ m) :
    coefficientRgSourceTaylorReadout (fun X : CoefficientRgFiniteSource E => c * ∏ j, X (v j)) w = 0 := by
  unfold coefficientRgSourceTaylorReadout
  rw [(vacuumSourceMonomial_hasSeries v c).iteratedFDeriv_eq_sum_of_completeSpace]
  simp [vacuumSourceMonomialSeries, hm]

/-- The derivative at an arbitrary positive word passes through the
absolute signed series on the common disc. Its readout is the average
over all labelled permutations of that word. Permutations of coincident
labels are counted with their multiplicities. Manuscript Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem sourceMonomialSeries_wordTaylor_of_jointMajorant
    {E : Finset CoefficientRgEdge} {I : (m : ℕ) → (Fin (m+1) → E) → Type}
    (c : (m : ℕ) → (v : Fin (m+1) → E) → I m v → ℂ)
    {B L R : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hR : 0 < R)
    (hPacking : (L * E.card) * E.card * R ≤ 1/2)
    (hMass : ∀ m v, Summable (fun i => ‖c m v i‖) ∧ (∑' i, ‖c m v i‖) ≤ B * L^(m+1))
    (m : ℕ) (w : Fin (m+1) → E) (d : (Fin (m+1) → E) → ℂ)
    (hd : ∀ v, HasSum (c m v) (d v)) :
    let row (i : Σ n, Σ v, I n v) (X : CoefficientRgFiniteSource E) :=
      c i.1 i.2.1 i.2.2 * ∏ j, X (i.2.1 j)
    let read (i : Σ n, Σ v, I n v) := coefficientRgSourceTaylorReadout (row i) w
    let limit := ((m+1).factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin (m+1)), d (w ∘ π)
    (∀ X ∈ Metric.ball 0 R, Summable (fun i => ‖row i X‖) ∧ (∑' i, ‖row i X‖) ≤ 2*B) ∧
      Summable (fun i => ‖read i‖) ∧ (∑' i, ‖read i‖) ≤ B * (L * E.card)^(m+1) ∧
      HasSum read limit ∧ coefficientRgSourceTaylorReadout (fun X => ∑' i, row i X) w = limit := by
  intro row read limit
  have hCoeff := vacuumMonomialSeries_basisEnvelope c hB hL hMass
  have hAnalytic (i : Σ n, Σ v, I n v) : AnalyticOnNhd ℂ (row i) (Metric.ball 0 R) := by
    intro X _
    apply analyticAt_const.mul
    exact Finset.univ.analyticAt_fun_prod fun j _ =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : E => ℂ) (i.2.1 j)).analyticAt X
  obtain ⟨hDisc,hRead⟩ := sourceWindingReadout_of_basisEnvelope row (fun X => ∑' i, row i X)
    hB (mul_nonneg hL (Nat.cast_nonneg _)) hR hPacking hAnalytic hCoeff Filter.EventuallyEq.rfl
  obtain ⟨hS,hBound⟩ := hCoeff (m+1) w
  have hSigned : Summable read := hS.of_norm
  have hSlice (v : Fin (m+1) → E) (i : I m v) :
      read ⟨m,v,i⟩ = ((m+1).factorial : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (m+1)), if v = w ∘ π then c m v i else 0 :=
    sourceMonomial_wordTaylor_sameOrder w v (c m v i)
  have hSumSlice (v : Fin (m+1) → E) :
      (∑' i : I m v, read ⟨m,v,i⟩) = ((m+1).factorial : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (m+1)), if v = w ∘ π then d v else 0 := by
    have hs (π : Equiv.Perm (Fin (m+1))) :
        Summable (fun i : I m v => if v = w ∘ π then c m v i else 0) := by
      by_cases he : v = w ∘ π
      · simpa only [ite_eq_left he] using (hd v).summable
      · simp only [ite_eq_right he, summable_zero]
    simp_rw [hSlice,tsum_mul_left]
    rw [Summable.tsum_finsetSum (fun π _ => hs π)]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    by_cases he : v = w ∘ π <;> simp [he, (hd v).tsum_eq]
  have hSum : (∑' i, read i) = limit := by
    rw [hSigned.tsum_sigma, tsum_eq_single m]
    · rw [(hSigned.sigma_factor m).tsum_sigma, tsum_fintype]
      simp_rw [hSumSlice, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [limit, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · intro n hn
      have hz (i : Σ v, I n v) : read ⟨n,i⟩ = 0 :=
        sourceMonomial_wordTaylor_neOrder w i.1 (c n i.1 i.2)
          (fun h => hn (Nat.succ.inj h.symm))
      simp only [hz, tsum_zero]
  exact ⟨hDisc,hS,hBound,hSum ▸ hSigned.hasSum,(hRead (m+1) w).1.tsum_eq.symm.trans hSum⟩

end TiltedIsing.Impl.RG.Packet3

