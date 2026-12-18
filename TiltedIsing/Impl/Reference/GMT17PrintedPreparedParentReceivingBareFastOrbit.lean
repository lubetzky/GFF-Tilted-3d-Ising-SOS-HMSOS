-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareFastOrder
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChartOrdering
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopKineticPermutation
import Mathlib.Tactic

/-! # The signed fast permutation orbit on the original physical word -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem topLine_zero_of_equal_parity (x y : Position)
    (h : chartSiteParity x = chartSiteParity y) : planeTopPhysicalLine (x - y) = 0 := by
  apply topPhysicalLine_zero_of_same_parity
  unfold chartSiteParity at h
  simp only [Prod.fst_sub, Prod.snd_sub]
  omega

/-- Averaging the physical determinant over orders of the actual fast
complement recovers its Pfaffian in the printed order. The imbalance
case vanishes on both sides before any retained packet is summed. -/
theorem printedPreparedBare_fastOrbit_eq_pfaffian {ι : Type*} [Fintype ι]
    {m : ℕ} (x : ι → Position) (fast : List ι) (hNodup : fast.Nodup)
    (hLen : fast.length = m + m) :
    let y (i : Fin (m + m)) := x (fast.get (Fin.cast hLen.symm i))
    let F (u : Equiv.Perm (Fin (m + m))) :=
      (Matrix.of fun i j : Fin m => if
        chartSiteParity (y (u (Fin.castAdd m i))) = 0 ∧
        chartSiteParity (y (u (Fin.natAdd m j))) = 1
        then planeTopPhysicalLine (y (u (Fin.castAdd m i)) - y (u (Fin.natAdd m j))) else 0).det
    (pairNormalization m / (m.factorial : ℂ)^2) *
      ∑ u, (Equiv.Perm.sign u : ℂ) * F u =
      planePfaffian (fun i j => planeTopPhysicalLine (x i - x j)) fast.length fast := by
  classical
  intro y F
  let black (i : ι) := decide (chartSiteParity (x i) = 0)
  let B := fast.filter black
  let W := fast.filter (fun i => !(black i))
  let τ := fastColourPermutation fast hNodup black
  let C (i j : ι) := planeTopPhysicalLine (x i - x j)
  have hSort : List.ofFn (fast.get ∘ τ) = B ++ W := fastColourPermutation_ofFn fast hNodup black
  have hTotal : B.length + W.length = m + m := by
    have h := congrArg List.length hSort
    simpa only [List.length_ofFn, List.length_append, hLen] using h.symm
  have hb (i : Fin B.length) : chartSiteParity (x (B.get i)) = 0 := by
    simpa only [black, decide_eq_true_eq] using (List.mem_filter.mp (List.get_mem B i)).2
  have hw (i : Fin W.length) : chartSiteParity (x (W.get i)) = 1 := by
    have h := (List.mem_filter.mp (List.get_mem W i)).2
    simp only [black, Bool.not_eq_true', decide_eq_false_iff_not] at h
    unfold chartSiteParity at h ⊢
    omega
  by_cases hBal : B.length = W.length
  · have hB : B.length = m := by omega
    have hW : W.length = m := by omega
    let b (i : Fin m) := B.get (Fin.cast hB.symm i)
    let w (i : Fin m) := W.get (Fin.cast hW.symm i)
    have hListB : List.ofFn b = B := (List.ofFn_congr hB B.get).symm.trans (List.ofFn_get B)
    have hListW : List.ofFn w = W := (List.ofFn_congr hW W.get).symm.trans (List.ofFn_get W)
    have hList : List.ofFn (fast.get ∘ τ) = List.ofFn b ++ List.ofFn w := by
      rw [hListB, hListW, hSort]
    have hPoint (i : Fin (m + m)) :
        fast.get (τ (Fin.cast hLen.symm i)) = Fin.append b w i := by
      apply congrFun (List.ofFn_inj.mp ?_) i
      rw [List.ofFn_fin_append, ← hList]
      exact (List.ofFn_congr hLen (fast.get ∘ τ)).symm
    let T : Equiv.Perm (Fin (m + m)) := (finCongr hLen).permCongr τ
    let E : Equiv.Perm (Fin m ⊕ Fin m) ≃ Equiv.Perm (Fin (m + m)) :=
      (Equiv.permCongr finSumFinEquiv).trans (Equiv.mulLeft T)
    let Y : Fin m ⊕ Fin m → Position := Sum.elim (x ∘ b) (x ∘ w)
    have hY (v : Fin m ⊕ Fin m) : y (T (finSumFinEquiv v)) = Y v := by
      change x (fast.get (τ (Fin.cast hLen.symm (finSumFinEquiv v)))) = Y v
      rw [hPoint]
      cases v with
      | inl i => exact congrArg x (Fin.append_left b w i)
      | inr i => exact congrArg x (Fin.append_right b w i)
    let J (v : Equiv.Perm (Fin m ⊕ Fin m)) :=
      (Matrix.of fun i j : Fin m => if chartSiteParity (Y (v (.inl i))) = 0 ∧
        chartSiteParity (Y (v (.inr j))) = 1
        then planeTopPhysicalLine (Y (v (.inl i)) - Y (v (.inr j))) else 0).det
    have hJ (u : Equiv.Perm (Fin m ⊕ Fin m)) : F (E u) = J u := by
      have hE (i : Fin m ⊕ Fin m) : E u (finSumFinEquiv i) = T (finSumFinEquiv (u i)) := by
        simp [E, Equiv.permCongr_apply]
      unfold F J
      congr 1
      ext i j
      simp only [Matrix.of_apply, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right, hE, hY]
    have hSign (u : Equiv.Perm (Fin m ⊕ Fin m)) :
        (Equiv.Perm.sign (E u) : ℂ) = (Equiv.Perm.sign τ : ℂ) * (Equiv.Perm.sign u : ℂ) := by
      change (Equiv.Perm.sign (T * finSumFinEquiv.permCongr u) : ℂ) = _
      have hT : Equiv.Perm.sign T = Equiv.Perm.sign τ := Equiv.Perm.sign_permCongr _ _
      have hu : Equiv.Perm.sign (finSumFinEquiv.permCongr u) = Equiv.Perm.sign u :=
        Equiv.Perm.sign_permCongr _ _
      rw [Equiv.Perm.sign_mul, hT, hu, Units.val_mul, Int.cast_mul]
    have hSum : (∑ u, (Equiv.Perm.sign u : ℂ) * F u) =
        (Equiv.Perm.sign τ : ℂ) * ∑ v, (Equiv.Perm.sign v : ℂ) * J v := by
      rw [← E.sum_comp (fun u => (Equiv.Perm.sign u : ℂ) * F u), Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hSign, hJ, mul_assoc]
    have he := printedPreparedBare_orderedFastPermutations_eq_pfaffian x fast b w τ hList
      (fun i => hb (Fin.cast hB.symm i)) (fun i => hw (Fin.cast hW.symm i))
    change (pairNormalization m / (m.factorial : ℂ)^2) * ∑ u, (Equiv.Perm.sign u : ℂ) * J u =
      (Equiv.Perm.sign τ : ℂ) * _ at he
    rw [hSum, mul_left_comm, he, ← mul_assoc]
    rcases Int.isUnit_iff.mp (Equiv.Perm.sign τ).isUnit with h | h <;> simp [h]
  · have hC (i j : ι) : C i j = -C j i := by
      unfold C
      rw [← neg_sub, planeTopPhysicalLine_neg]
    have hPf := preparedParent_pfaffian_eq_zero_of_colourImbalance C hC fast B.get W.get τ
      (by rw [List.ofFn_get, List.ofFn_get]; exact hSort)
      (fun i j => topLine_zero_of_equal_parity _ _ ((hb i).trans (hb j).symm))
      (fun i j => topLine_zero_of_equal_parity _ _ ((hw i).trans (hw j).symm)) hBal
    have hz (u : Equiv.Perm (Fin (m + m))) : F u = 0 := by
      let z (i : Fin (m + m)) := fast.get (Fin.cast hLen.symm (u i))
      have hPerm : (List.ofFn z).Perm fast := by
        have h := u.ofFn_comp_perm (fun i => fast.get (Fin.cast hLen.symm i))
        have he : List.ofFn (fun i => fast.get (Fin.cast hLen.symm i)) = fast :=
          (List.ofFn_congr hLen fast.get).symm.trans (List.ofFn_get fast)
        rw [he] at h
        exact h
      by_cases hB : ∀ i : Fin m, chartSiteParity (y (u (Fin.castAdd m i))) = 0
      · by_cases hW : ∀ i : Fin m, chartSiteParity (y (u (Fin.natAdd m i))) = 1
        · let b (i : Fin m) := z (Fin.castAdd m i)
          let w (i : Fin m) := z (Fin.natAdd m i)
          have hF : z = Fin.append b w := by
            funext i
            refine Fin.addCases ?_ ?_ i
            · intro j
              exact (Fin.append_left b w j).symm
            · intro j
              exact (Fin.append_right b w j).symm
          have hBl : (List.ofFn b).filter black = List.ofFn b := by
            apply List.filter_eq_self.mpr
            intro a ha
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
            exact decide_eq_true (hB i)
          have hWl : (List.ofFn w).filter black = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro a ha
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
            have hc : black (w i) = false := decide_eq_false (by
              change ¬ chartSiteParity (y (u (Fin.natAdd m i))) = 0
              rw [hW i]
              decide)
            simp [hc]
          have hf := (hPerm.filter black).length_eq
          rw [hF, List.ofFn_fin_append, List.filter_append, hBl, hWl, List.append_nil,
            List.length_ofFn] at hf
          have hf' : m = B.length := hf
          exact (hBal (by omega)).elim
        · obtain ⟨j, hj⟩ := not_forall.mp hW
          exact Matrix.det_eq_zero_of_column_eq_zero j fun i => by
            simp only [Matrix.of_apply, hj, and_false, ite_false]
      · obtain ⟨i, hi⟩ := not_forall.mp hB
        exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by
          simp only [Matrix.of_apply, hi, false_and, ite_false]
    change _ = planePfaffian C fast.length fast
    simp only [hz, mul_zero, Finset.sum_const_zero, hPf]

end TiltedIsing.Impl.Reference.GMT17Printed
