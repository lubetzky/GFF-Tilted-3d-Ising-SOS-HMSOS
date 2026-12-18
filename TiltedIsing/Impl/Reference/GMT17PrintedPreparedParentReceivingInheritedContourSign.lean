-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareOrderedContraction
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareFastOrder
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareFastOrbit
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareOrderedContraction
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareRetainedOrder
import TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChartOrdering
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopSelectedWick
import Mathlib.Tactic

/-! # Signed physical determinant for an arbitrary skew line -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Grassmann
open scoped ENNReal InnerProductSpace

/-- At a placement with the fast slots already split by charge parity,
each parity-preserving permutation has the same signed determinant.
Their multiplicity is exactly the product of the two fast factorials. -/
private theorem polarizedFastPermutations_sum {X : Type*} {m : ℕ}
    (polarity : X → ℤ)
    (L : X → X → ℂ) (b w : Fin m → X) (hb : ∀ i, polarity (b i) = 0)
    (hw : ∀ i, polarity (w i) = 1) :
    let y : Fin m ⊕ Fin m → X := Sum.elim b w
    (∑ σ : Equiv.Perm (Fin m ⊕ Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (Matrix.of fun i j => if polarity (y (σ (.inl i))) = 0 ∧
        polarity (y (σ (.inr j))) = 1
        then L (y (σ (.inl i))) (y (σ (.inr j))) else 0).det) =
      ((m.factorial : ℂ)^2) * (Matrix.of fun i j => L (b i) (w j)).det := by
  classical
  intro y
  let A := Equiv.Perm.sumCongrHom (Fin m) (Fin m)
  let M (σ : Equiv.Perm (Fin m ⊕ Fin m)) : Matrix (Fin m) (Fin m) ℂ :=
    .of fun i j => if polarity (y (σ (.inl i))) = 0 ∧
      polarity (y (σ (.inr j))) = 1
      then L (y (σ (.inl i))) (y (σ (.inr j))) else 0
  let f (σ : Equiv.Perm (Fin m ⊕ Fin m)) := ((Equiv.Perm.sign σ : ℤ) : ℂ) * (M σ).det
  have hz (σ : Equiv.Perm (Fin m ⊕ Fin m)) (hσ : σ ∉ Set.range A) : f σ = 0 := by
    have hn : ¬ Set.MapsTo σ (Set.range Sum.inl) (Set.range Sum.inl) := by
      intro hh
      apply hσ
      exact Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hh
    change ¬ ∀ v : Fin m ⊕ Fin m, v ∈ Set.range Sum.inl → σ v ∈ Set.range Sum.inl at hn
    push Not at hn
    obtain ⟨v, ⟨i, rfl⟩, hi⟩ := hn
    have hpar : polarity (y (σ (.inl i))) = 1 := by
      cases he : σ (.inl i) with
      | inl j => exact (hi ⟨j, he.symm⟩).elim
      | inr j => exact hw j
    have hM := Matrix.det_eq_zero_of_row_eq_zero (A := M σ) i fun j => by
      simp only [M, Matrix.of_apply, hpar, one_ne_zero, false_and, ite_false]
    simp only [f, hM, mul_zero]
  have hA (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) :
      f (A p) = (Matrix.of fun i j => L (b i) (w j)).det := by
    have hM : M (A p) = Matrix.of fun i j => L (b (p.1 i)) (w (p.2 j)) := by
      ext i j
      simp only [M, A, Equiv.Perm.sumCongrHom_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        y, Sum.elim_inl, Sum.elim_inr, hb, hw, true_and, ite_true]
    dsimp only [f]
    rw [hM]
    exact orderedFastPerm_sign_det m (fun i j => L (b i) (w j)) p.1 p.2
  change (∑ σ, f σ) = _
  calc
    _ = ∑ σ ∈ Finset.univ.image A, f σ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro σ _ hs
      exact hz σ (by simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using hs)
    _ = ∑ p, f (A p) :=
      Finset.sum_image (fun _ _ _ _ he => Equiv.Perm.sumCongrHom_injective he)
    _ = _ := by
      simp only [hA, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, pow_two]

/-- On an ordered word the sum over fast permutations, after
dividing by the two fast factorials, is the original signed Pfaffian.
The sign of the actual reordering remains with the full contour. -/
private theorem polarizedFastPermutations_eq_pfaffian {ι X : Type*} [Fintype ι]
    {m : ℕ} (polarity : X → ℤ) (L : X → X → ℂ) (hskew : ∀ a b, L a b = -L b a)
    (hsame : ∀ a b, polarity a = polarity b → L a b = 0)
    (x : ι → X) (fast : List ι) (b w : Fin m → ι)
    (τ : Equiv.Perm (Fin fast.length))
    (hτ : List.ofFn (fast.get ∘ τ) = List.ofFn b ++ List.ofFn w)
    (hb : ∀ i, polarity (x (b i)) = 0) (hw : ∀ i, polarity (x (w i)) = 1) :
    let y : Fin m ⊕ Fin m → X := Sum.elim (x ∘ b) (x ∘ w)
    let f (σ : Equiv.Perm (Fin m ⊕ Fin m)) :=
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (Matrix.of fun i j => if polarity (y (σ (.inl i))) = 0 ∧
          polarity (y (σ (.inr j))) = 1
          then L (y (σ (.inl i))) (y (σ (.inr j))) else 0).det
    (pairNormalization m / (m.factorial : ℂ)^2) * ∑ σ, f σ =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        planePfaffian (fun i j => L (x i) (x j)) fast.length fast := by
  intro y f
  let C (i j : ι) := L (x i) (x j)
  have hC (i j : ι) : C i j = -C j i := hskew (x i) (x j)
  have hblack (i j : Fin m) : C (b i) (b j) = 0 :=
    hsame _ _ ((hb i).trans (hb j).symm)
  have hPf := preparedParent_pfaffian_eq_colourDet_of_reorder C hC fast b w τ hτ hblack
  have hsum := polarizedFastPermutations_sum polarity L (x ∘ b) (x ∘ w) hb hw
  change (∑ σ, f σ) = (m.factorial : ℂ)^2 * (Matrix.of fun i j => C (b i) (w j)).det at hsum
  rw [hsum, hPf]
  have hfac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hsign : ((Equiv.Perm.sign τ : ℤ) : ℂ)^2 = 1 := by
    rcases Int.isUnit_iff.mp (Equiv.Perm.sign τ).isUnit with h | h <;> simp [h]
  calc
    _ = pairNormalization m * (Matrix.of fun i j => C (b i) (w j)).det := by
      field_simp
    _ = _ := by
      calc
        _ = ((Equiv.Perm.sign τ : ℤ) : ℂ)^2 *
            (pairNormalization m * (Matrix.of fun i j => C (b i) (w j)).det) := by
          rw [hsign, one_mul]
        _ = _ := by ring

/-- Averaging the directed determinant over orders of the actual fast
complement recovers its Pfaffian in the printed order. The imbalance
case vanishes on both sides before any retained packet is summed. -/
private theorem polarizedFastOrbit_eq_pfaffian {ι X : Type*} [Fintype ι]
    {m : ℕ} (polarity : X → ℤ) (L : X → X → ℂ) (hskew : ∀ a b, L a b = -L b a)
    (hsame : ∀ a b, polarity a = polarity b → L a b = 0)
    (hpolarity : ∀ a, polarity a = 0 ∨ polarity a = 1)
    (x : ι → X) (fast : List ι) (hNodup : fast.Nodup)
    (hLen : fast.length = m + m) :
    let y (i : Fin (m + m)) := x (fast.get (Fin.cast hLen.symm i))
    let F (u : Equiv.Perm (Fin (m + m))) :=
      (Matrix.of fun i j : Fin m => if
        polarity (y (u (Fin.castAdd m i))) = 0 ∧
        polarity (y (u (Fin.natAdd m j))) = 1
        then L (y (u (Fin.castAdd m i))) (y (u (Fin.natAdd m j))) else 0).det
    (pairNormalization m / (m.factorial : ℂ)^2) *
      ∑ u, (Equiv.Perm.sign u : ℂ) * F u =
      planePfaffian (fun i j => L (x i) (x j)) fast.length fast := by
  classical
  intro y F
  let black (i : ι) := decide (polarity (x i) = 0)
  let B := fast.filter black
  let W := fast.filter (fun i => !(black i))
  let τ := fastColourPermutation fast hNodup black
  let C (i j : ι) := L (x i) (x j)
  have hSort : List.ofFn (fast.get ∘ τ) = B ++ W := fastColourPermutation_ofFn fast hNodup black
  have hTotal : B.length + W.length = m + m := by
    have h := congrArg List.length hSort
    simpa only [List.length_ofFn, List.length_append, hLen] using h.symm
  have hb (i : Fin B.length) : polarity (x (B.get i)) = 0 := by
    simpa only [black, decide_eq_true_eq] using (List.mem_filter.mp (List.get_mem B i)).2
  have hw (i : Fin W.length) : polarity (x (W.get i)) = 1 := by
    have h := (List.mem_filter.mp (List.get_mem W i)).2
    simp only [black, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact (hpolarity (x (W.get i))).resolve_left h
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
    let Y : Fin m ⊕ Fin m → X := Sum.elim (x ∘ b) (x ∘ w)
    have hY (v : Fin m ⊕ Fin m) : y (T (finSumFinEquiv v)) = Y v := by
      change x (fast.get (τ (Fin.cast hLen.symm (finSumFinEquiv v)))) = Y v
      rw [hPoint]
      cases v with
      | inl i => exact congrArg x (Fin.append_left b w i)
      | inr i => exact congrArg x (Fin.append_right b w i)
    let J (v : Equiv.Perm (Fin m ⊕ Fin m)) :=
      (Matrix.of fun i j : Fin m => if polarity (Y (v (.inl i))) = 0 ∧
        polarity (Y (v (.inr j))) = 1
        then L (Y (v (.inl i))) (Y (v (.inr j))) else 0).det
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
    have he := polarizedFastPermutations_eq_pfaffian polarity L hskew hsame x fast b w τ hList
      (fun i => hb (Fin.cast hB.symm i)) (fun i => hw (Fin.cast hW.symm i))
    change (pairNormalization m / (m.factorial : ℂ)^2) * ∑ u, (Equiv.Perm.sign u : ℂ) * J u =
      (Equiv.Perm.sign τ : ℂ) * _ at he
    rw [hSum, mul_left_comm, he, ← mul_assoc]
    rcases Int.isUnit_iff.mp (Equiv.Perm.sign τ).isUnit with h | h <;> simp [h]
  · have hC (i j : ι) : C i j = -C j i := hskew (x i) (x j)
    have hPf := preparedParent_pfaffian_eq_zero_of_colourImbalance C hC fast B.get W.get τ
      (by rw [List.ofFn_get, List.ofFn_get]; exact hSort)
      (fun i j => hsame _ _ ((hb i).trans (hb j).symm))
      (fun i j => hsame _ _ ((hw i).trans (hw j).symm)) hBal
    have hz (u : Equiv.Perm (Fin (m + m))) : F u = 0 := by
      let z (i : Fin (m + m)) := fast.get (Fin.cast hLen.symm (u i))
      have hPerm : (List.ofFn z).Perm fast := by
        have h := u.ofFn_comp_perm (fun i => fast.get (Fin.cast hLen.symm i))
        have he : List.ofFn (fun i => fast.get (Fin.cast hLen.symm i)) = fast :=
          (List.ofFn_congr hLen fast.get).symm.trans (List.ofFn_get fast)
        rw [he] at h
        exact h
      by_cases hB : ∀ i : Fin m, polarity (y (u (Fin.castAdd m i))) = 0
      · by_cases hW : ∀ i : Fin m, polarity (y (u (Fin.natAdd m i))) = 1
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
              change ¬ polarity (y (u (Fin.natAdd m i))) = 0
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

/-- At one placement, group the fast-first orders of the original word
by the actual retained embedding. The signed determinant becomes the
printed Pfaffian on that embedding's original fast complement. -/
theorem printedPrepared_polarizedDet_eq_orderedSelection {X : Type*} {s d m : ℕ}
    (polarity : X → ℤ) (L : X → X → ℂ) (hskew : ∀ a b, L a b = -L b a)
    (hsame : ∀ a b, polarity a = polarity b → L a b = 0)
    (hpolarity : ∀ a, polarity a = 0 ∨ polarity a = 1)
    (degree : Fin s → ℕ)
    (hl : (planeSlots degree).length = m + m + 2 * (d + 1))
    (x : PlaneSlot degree → X) (G : Fin (2 * (d + 1)) → PlaneSlot degree → ℂ) :
    let n := 2 * (d + 1)
    let l := planeSlots degree
    let Y (i : Fin (m + m + n)) := l.get (Fin.cast hl.symm i)
    let C (a b : PlaneSlot degree) := L (x a) (x b)
    let W (σ : Equiv.Perm (Fin (m + m + n))) :=
      (Matrix.of fun i j : Fin m =>
        let a := Y (σ (Fin.castAdd n (Fin.castAdd m i)))
        let b := Y (σ (Fin.castAdd n (Fin.natAdd m j)))
        if polarity (x a) = 0 ∧ polarity (x b) = 1 then C a b else 0).det *
      ∏ i : Fin n, G i (Y (σ (Fin.natAdd (m + m) i)))
    (pairNormalization m / (m.factorial : ℂ)^2) *
      (∑ σ, (Equiv.Perm.sign σ : ℂ) * W σ) =
      ∑ e : Fin n ↪ PlaneSlot degree,
        let A : PlaneWickDatum s d := ⟨degree, e, fun _ => (0, 0)⟩
        let fast := planeInternalSlots A
        planeExternalSign A * planePfaffian C fast.length fast * ∏ i, G i (e i) := by
  classical
  intro n l Y C W
  let slotEquiv := List.Nodup.getEquivOfForallMemList l (planeSlots_nodup degree) (fun b => planeSlots_mem b)
  let E := (finCongr hl.symm).trans slotEquiv
  let B := Equiv.embeddingCongr (Equiv.refl (Fin n)) E
  let A (e : Fin n ↪ Fin (m + m + n)) : PlaneWickDatum s d :=
    ⟨degree, B e, fun _ => (0, 0)⟩
  have hA (e : Fin n ↪ Fin (m + m + n)) (i : Fin n) : (A e).external i = Y (e i) := rfl
  have hLen (e : Fin n ↪ Fin (m + m + n)) : (planeInternalSlots (A e)).length = m + m := by
    have h := barePrinted_slotLength (A e)
    change l.length = (planeInternalSlots (A e)).length + n at h
    rw [hl] at h
    omega
  have hLift (e : Fin n ↪ Fin (m + m + n)) :
      ∃ σ : Equiv.Perm (Fin (m + m + n)),
        (∀ i : Fin n, σ (Fin.natAdd (m + m) i) = e i) ∧
        (∀ i : Fin (m + m), Y (σ (Fin.castAdd n i)) =
          (planeInternalSlots (A e)).get (Fin.cast (hLen e).symm i)) ∧
        (Equiv.Perm.sign σ : ℂ) = planeExternalSign (A e) := by
    obtain ⟨σ, hR, hF, hS⟩ := printedPreparedBare_fastFirstShuffle (A e)
    let h : (planeInternalSlots (A e)).length + n = m + m + n := congrArg (· + n) (hLen e)
    let ρ := (finCongr h).permCongr σ
    refine ⟨ρ, ?_, ?_, ?_⟩
    · intro i
      apply E.injective
      have H := hR i
      change l.get _ = (A e).external i at H
      rw [hA] at H
      change Y (ρ (Fin.natAdd (m + m) i)) = Y (e i)
      have hCast : Fin.cast h.symm (Fin.natAdd (m + m) i) =
          Fin.natAdd (planeInternalSlots (A e)).length i := by
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_natAdd]
        rw [hLen e]
      simpa only [Y, ρ, Equiv.permCongr_apply, finCongr_apply, finCongr_symm,
        hCast, Fin.cast_cast] using H
    · intro i
      have hCast : Fin.cast h.symm (Fin.castAdd n i) =
          Fin.castAdd n (Fin.cast (hLen e).symm i) := rfl
      simpa only [Y, ρ, Equiv.permCongr_apply, finCongr_apply, finCongr_symm,
        hCast, Fin.cast_cast] using hF (Fin.cast (hLen e).symm i)
    · change (Equiv.Perm.sign ((finCongr h).permCongr σ) : ℂ) = _
      rw [Equiv.Perm.sign_permCongr]
      exact hS
  choose P hP hFast hSign using hLift
  rw [printedPreparedBare_sum_by_retainedEmbedding_of_lift P hP W, Finset.mul_sum]
  apply Fintype.sum_equiv B
  intro e
  let fast := planeInternalSlots (A e)
  let Q (u : Equiv.Perm (Fin (m + m))) :=
    let b (i : Fin m) := fast.get (Fin.cast (hLen e).symm (u (Fin.castAdd m i)))
    let w (j : Fin m) := fast.get (Fin.cast (hLen e).symm (u (Fin.natAdd m j)))
    (Matrix.of fun i j : Fin m =>
      if polarity (x (b i)) = 0 ∧ polarity (x (w j)) = 1 then C (b i) (w j) else 0).det
  have hW (u : Equiv.Perm (Fin (m + m))) : W (P e * extendBareFastOrder u) =
      Q u * ∏ i, G i ((A e).external i) := by
    let σ : Equiv.Perm (Fin (m + m + n)) := P e * extendBareFastOrder u
    change W σ = _
    have hR (i : Fin n) : Y (σ (Fin.natAdd (m + m) i)) = (A e).external i := by
      dsimp only [σ]
      rw [Equiv.Perm.mul_apply, extendBareFastOrder_external, hP, hA]
    have hF (i : Fin (m + m)) : Y (σ (Fin.castAdd n i)) =
        fast.get (Fin.cast (hLen e).symm (u i)) := by
      dsimp only [σ]
      rw [Equiv.Perm.mul_apply, extendBareFastOrder_fast, hFast]
    simp only [W, hR, hF, Q]
    rfl
  change (pairNormalization m / (m.factorial : ℂ)^2) *
      ((Equiv.Perm.sign (P e) : ℂ) *
        ∑ u, (Equiv.Perm.sign u : ℂ) * W (P e * extendBareFastOrder u)) = _
  simp_rw [hW, ← mul_assoc (Equiv.Perm.sign _ : ℂ)]
  rw [← Finset.sum_mul, hSign]
  have hPf := polarizedFastOrbit_eq_pfaffian polarity L hskew hsame hpolarity x fast (planeInternalSlots_nodup (A e)) (hLen e)
  change (pairNormalization m / (m.factorial : ℂ)^2) *
    (∑ u, (Equiv.Perm.sign u : ℂ) * Q u) = planePfaffian C fast.length fast at hPf
  change _ = planeExternalSign (A e) * planePfaffian C fast.length fast *
    ∏ i, G i ((A e).external i)
  rw [← hPf]
  ring

/-- At a placement with the fast slots already split by physical parity,
each parity-preserving permutation has the same signed determinant.
Their multiplicity is exactly the product of the two fast factorials. -/
theorem contour_orderedFastPermutations_sum {m : ℕ}
    (L : Position → Position → ℂ) (b w : Fin m → Position) (hb : ∀ i, chartSiteParity (b i) = 0)
    (hw : ∀ i, chartSiteParity (w i) = 1) :
    let y : Fin m ⊕ Fin m → Position := Sum.elim b w
    (∑ σ : Equiv.Perm (Fin m ⊕ Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (Matrix.of fun i j => if chartSiteParity (y (σ (.inl i))) = 0 ∧
        chartSiteParity (y (σ (.inr j))) = 1
        then L (y (σ (.inl i))) (y (σ (.inr j))) else 0).det) =
      ((m.factorial : ℂ)^2) * (Matrix.of fun i j => L (b i) (w j)).det := by
  exact polarizedFastPermutations_sum chartSiteParity L b w hb hw

/-- On an ordered bare contour the sum over fast permutations, after
dividing by the two fast factorials, is the original signed Pfaffian.
The sign of the actual reordering remains with the full contour. -/
theorem contour_orderedFastPermutations_eq_pfaffian {ι : Type*} [Fintype ι]
    {m : ℕ} (L : Position → Position → ℂ) (hskew : ∀ a b, L a b = -L b a)
    (hsame : ∀ a b, chartSiteParity a = chartSiteParity b → L a b = 0)
    (x : ι → Position) (fast : List ι) (b w : Fin m → ι)
    (τ : Equiv.Perm (Fin fast.length))
    (hτ : List.ofFn (fast.get ∘ τ) = List.ofFn b ++ List.ofFn w)
    (hb : ∀ i, chartSiteParity (x (b i)) = 0) (hw : ∀ i, chartSiteParity (x (w i)) = 1) :
    let y : Fin m ⊕ Fin m → Position := Sum.elim (x ∘ b) (x ∘ w)
    let f (σ : Equiv.Perm (Fin m ⊕ Fin m)) :=
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (Matrix.of fun i j => if chartSiteParity (y (σ (.inl i))) = 0 ∧
          chartSiteParity (y (σ (.inr j))) = 1
          then L (y (σ (.inl i))) (y (σ (.inr j))) else 0).det
    (pairNormalization m / (m.factorial : ℂ)^2) * ∑ σ, f σ =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        planePfaffian (fun i j => L (x i) (x j)) fast.length fast := by
  exact polarizedFastPermutations_eq_pfaffian chartSiteParity L hskew hsame x fast b w τ hτ hb hw

/-- Averaging the physical determinant over orders of the actual fast
complement recovers its Pfaffian in the printed order. The imbalance
case vanishes on both sides before any retained packet is summed. -/
theorem contour_fastOrbit_eq_pfaffian {ι : Type*} [Fintype ι]
    {m : ℕ} (L : Position → Position → ℂ) (hskew : ∀ a b, L a b = -L b a)
    (hsame : ∀ a b, chartSiteParity a = chartSiteParity b → L a b = 0)
    (x : ι → Position) (fast : List ι) (hNodup : fast.Nodup)
    (hLen : fast.length = m + m) :
    let y (i : Fin (m + m)) := x (fast.get (Fin.cast hLen.symm i))
    let F (u : Equiv.Perm (Fin (m + m))) :=
      (Matrix.of fun i j : Fin m => if
        chartSiteParity (y (u (Fin.castAdd m i))) = 0 ∧
        chartSiteParity (y (u (Fin.natAdd m j))) = 1
        then L (y (u (Fin.castAdd m i))) (y (u (Fin.natAdd m j))) else 0).det
    (pairNormalization m / (m.factorial : ℂ)^2) *
      ∑ u, (Equiv.Perm.sign u : ℂ) * F u =
      planePfaffian (fun i j => L (x i) (x j)) fast.length fast := by
  exact polarizedFastOrbit_eq_pfaffian chartSiteParity L hskew hsame (fun x => by
    unfold chartSiteParity
    omega) x fast hNodup hLen

/-- At one placement, group the fast-first orders of the original word
by the actual retained embedding. The signed determinant becomes the
printed Pfaffian on that embedding's original fast complement. -/
theorem printedPreparedContour_physicalDet_eq_orderedSelection {s d m : ℕ}
    (L : Position → Position → ℂ) (hskew : ∀ a b, L a b = -L b a)
    (hsame : ∀ a b, chartSiteParity a = chartSiteParity b → L a b = 0)
    (degree : Fin s → ℕ)
    (hl : (planeSlots degree).length = m + m + 2 * (d + 1))
    (x : PlaneSlot degree → Position) (G : Fin (2 * (d + 1)) → PlaneSlot degree → ℂ) :
    let n := 2 * (d + 1)
    let l := planeSlots degree
    let Y (i : Fin (m + m + n)) := l.get (Fin.cast hl.symm i)
    let C (a b : PlaneSlot degree) := L (x a) (x b)
    let W (σ : Equiv.Perm (Fin (m + m + n))) :=
      (Matrix.of fun i j : Fin m =>
        let a := Y (σ (Fin.castAdd n (Fin.castAdd m i)))
        let b := Y (σ (Fin.castAdd n (Fin.natAdd m j)))
        if chartSiteParity (x a) = 0 ∧ chartSiteParity (x b) = 1 then C a b else 0).det *
      ∏ i : Fin n, G i (Y (σ (Fin.natAdd (m + m) i)))
    (pairNormalization m / (m.factorial : ℂ)^2) *
      (∑ σ, (Equiv.Perm.sign σ : ℂ) * W σ) =
      ∑ e : Fin n ↪ PlaneSlot degree,
        let A : PlaneWickDatum s d := ⟨degree, e, fun _ => (0, 0)⟩
        let fast := planeInternalSlots A
        planeExternalSign A * planePfaffian C fast.length fast * ∏ i, G i (e i) := by
  exact printedPrepared_polarizedDet_eq_orderedSelection chartSiteParity L hskew hsame
    (fun x => by
      unfold chartSiteParity
      omega) degree hl x G

end TiltedIsing.Impl.Reference.GMT17Printed
