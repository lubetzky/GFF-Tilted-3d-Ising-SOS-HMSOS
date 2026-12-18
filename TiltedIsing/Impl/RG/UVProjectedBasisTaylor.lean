-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVProjectedSeries
public import TiltedIsing.Impl.RG.UVPhysicalTaylor
import all TiltedIsing.Impl.RG.UVPhysicalOddField
import all TiltedIsing.Impl.Reference.ReceivingLabelledSeries
import TiltedIsing.Impl.RG.ReferenceUVTorusSourceRelabeling
import Mathlib.Tactic

/-! # Taylor identification on ordered coupling and source basis tuples -/

public section

open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- In the polarized series, one independently labelled source
slot reads its own vector in the actual finite Gaussian cumulant.
A repeated source label is a repeated direction with its own slot. -/
theorem packet9UV_exists_projectedSeries_with_labelledCumulant
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    {m : ℕ} (J : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let Q := gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
    let C := gmt20NativeUVCovariance P packet7C3UVProfile c L N
    let X (z : ℂ × (Fin m → ℂ)) := substitute
      (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z.1 L N +
        gmt20SignedUVSourceTerm P packet7C3UVProfile L N J z.2)
    ∃ p : FormalMultilinearSeries ℂ (ℂ × (Fin m → ℂ)) ℂ,
      (∀ n z, p n (fun _ => z) = (basis _).coord S (Q (stepLogCoefficient C (X z) n))) ∧
      (∀ n z (σ : Equiv.Perm (Fin n)), p n (z ∘ σ) = p n z) ∧
      ∀ q r : ℕ, ∀ w : Fin q → Fin m,
        let v (i : Fin (q+r)) : ℂ × (Fin m → ℂ) :=
          if hi : i.val < r then (1, 0) else (0, Pi.single (w ⟨i.val-r, by omega⟩) 1)
        let U (i : Fin (q+r)) := if hi : i.val < r then
          gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
          else gmt20NativeProfileInsertion P packet7C3UVProfile L N (J (w ⟨i.val-r, by omega⟩))
        p (q+r) v = (Nat.factorial (q+r) : ℂ)⁻¹ * (basis _).coord S
          (Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
            (fun i => splitAlg (substitute (U i)))))) := by
  classical
  intro P c Q C X
  obtain ⟨p, hp, hd⟩ := packet9UV_exists_projectedSeries D L N J S
  have hPar (z : ℂ × (Fin m → ℂ)) : parityMap _ (splitAlg (X z)) = splitAlg (X z) := by
    unfold X splitAlg substitute gmt20SignedUVSourceTerm
    simp only [Packet7R1.parityMap_exteriorMap, map_add, map_smul, map_sum,
      Packet7R1.parityMap_nativeUVVertex, packet9UVSourceInsertion_parity]
  have hSym (n : ℕ) (z : Fin n → ℂ × (Fin m → ℂ)) (σ : Equiv.Perm (Fin n)) :
      p n (z ∘ σ) = p n z := by
    rw [hp, hp]
    simp only [Function.comp_apply]
    have hReindex : gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (X (z (σ i)))) = gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (X (z i))) :=
      referenceUV_gaussianCovarianceJointCumulant_equiv (Matrix.diagonal C)
        (fun i => splitAlg (X (z i))) (fun i _ =>
          Packet7R1.gaussianExternal_commute_of_parity _ _ (hPar (z i))) σ
    rw [hReindex]
  refine ⟨p, hd, hSym, ?_⟩
  intro q r w v U
  let A := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
  let B (i : Fin q) := gmt20NativeProfileInsertion P packet7C3UVProfile L N (J (w i))
  have hX (i : Fin (q+r)) : X (v i) = substitute (U i) := by
    by_cases hi : i.val < r
    · simp [v, hi, X, U, A, gmt20SignedUVSourceTerm_zero]
    · dsimp only [v, X, U]
      rw [dite_eq_right hi, dite_eq_right hi]
      have hz : gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 0 L N = 0 := by
        simp [gmt20NativeUVVertex]
      rw [hz, zero_add]
      congr 1
      unfold gmt20SignedUVSourceTerm
      rw [Finset.sum_eq_single_of_mem (w ⟨i.val-r, by omega⟩) (Finset.mem_univ _)]
      · simp [B]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
  rw [hp]
  change _ * (basis _).coord S (Q (phiEmbed (gaussianCovarianceJointCumulant
    (Matrix.diagonal C) (fun i => splitAlg (X (v i)))))) = _
  simp_rw [hX]

/-- Reorder an arbitrary coupling and source basis word with its
coupling slots first. The source list preserves every labelled slot,
including repeated uses of a single source coordinate. -/
theorem packet9UV_reorder_jointBasisWord {n m : ℕ} (I : Fin n → Unit ⊕ Fin m) :
    ∃ (q r : ℕ) (e : Fin (q+r) ≃ Fin n) (w : Fin q → Fin m),
      ∀ i : Fin (q+r), I (e i) =
        if hi : i.val < r then Sum.inl () else Sum.inr (w ⟨i.val-r, by omega⟩) := by
  classical
  let p (j : Fin n) := I j = Sum.inl ()
  let r := Fintype.card {j // p j}
  let q := Fintype.card {j // ¬p j}
  let a : Fin r ≃ {j // p j} := (Fintype.equivFin _).symm
  let b : Fin q ≃ {j // ¬p j} := (Fintype.equivFin _).symm
  let f : (Fin r ⊕ Fin q) ≃ Fin (q+r) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm r q))
  let e := f.symm.trans ((Equiv.sumCongr a b).trans (Equiv.sumCompl p))
  have hSource (j : Fin q) : ∃ x : Fin m, I (b j).val = Sum.inr x := by
    cases h : I (b j).val with
    | inl x =>
        cases x
        exact ((b j).property h).elim
    | inr x => exact ⟨x, rfl⟩
  choose w hw using hSource
  refine ⟨q, r, e, w, ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := f.surjective i
  have he : e (f j) = (Equiv.sumCompl p) ((Equiv.sumCongr a b) j) := by
    simp [e]
  rw [he]
  cases j with
  | inl j =>
      have hj : (f (.inl j)).val < r := j.isLt
      rw [dite_eq_left hj]
      change I ((Equiv.sumCompl p) (.inl (a j))) = _
      rw [Equiv.sumCompl_apply_inl]
      exact (a j).property
  | inr j =>
      have hj : ¬ (f (.inr j)).val < r := by
        change ¬ r + j.val < r
        omega
      rw [dite_eq_right hj]
      change I ((Equiv.sumCompl p) (.inr (b j))) = _
      rw [Equiv.sumCompl_apply_inr, hw]
      congr 2
      apply Fin.ext
      change j.val = r + j.val - r
      omega

end TiltedIsing.Impl.RG.Weak51
