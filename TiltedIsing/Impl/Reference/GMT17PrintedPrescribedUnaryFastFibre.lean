-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedUnaryFourierProduct
public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedUnaryConservingCarry
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementPairings
import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentRegrouping
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondResolveParent
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedUnaryFastReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingContractCongr
import Mathlib.Tactic

/-! # Summing prepared unary fast tests on an inherited placement series -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory

private def unarySlotsEquiv (m : ℕ) : PlaneSlot (fun _ : Fin 1 => m) ≃ Fin (2 * (m + 1)) where
  toFun b := b.2
  invFun i := ⟨0, i⟩
  left_inv b := by
    obtain ⟨i, j⟩ := b
    rw [Fin.eq_zero i]
  right_inv _ := rfl

private theorem unaryOrderedSymbol_point_eq_sum {d J : ℕ}
    (z : ℝ) (D : PlaneWickDatum 1 d)
    (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1))
    (u : PlaneSlot D.degree → Leg) :
    let k := torusConservingMomenta c p
    let I := Fin (pfaffianTerms (planeInternalSlots D).length (planeInternalSlots D)).length
    let T (i : I) := (pfaffianTerms (planeInternalSlots D).length (planeInternalSlots D)).get i
    parentOrderedSymbol (dressedLine J z) (planeFieldAt ∘ u) D.external c k =
      ∑ i : I, (by
        classical
        exact if (planeInternalSlots D).isEmpty ∨ (pairingGraph Sigma.fst (T i).2).reachableSetoid ≠ ⊤
          then 0 else
          (((T i).2.map fun e => dressedLine J z (u e.1) (u e.2)).prod *
            ∏ a, fieldSymbol (c a) (k a) (planeFieldAt (u (D.external a)))) * (planeExternalSign D * (T i).1)) := by
  classical
  intro k I T
  let W (b : PlaneSlot D.degree) := planeFieldAt (u b)
  change (if (planeInternalSlots D).isEmpty then 0 else planeExternalSign D *
    planeGroupedConnectedPfaffian (dressedLine J z) Sigma.fst (planeInternalSlots D) W *
      ∏ a, fieldSymbol (c a) (k a) (W (D.external a))) = _
  by_cases hEmpty : (planeInternalSlots D).isEmpty
  · simp [hEmpty]
  simp only [ite_eq_right hEmpty, planeGroupedConnectedPfaffian_eq_connected_terms, W, planeFieldCovariance_at]
  let L := pfaffianTerms (planeInternalSlots D).length (planeInternalSlots D)
  let f (t : ℂ × List (PlaneSlot D.degree × PlaneSlot D.degree)) :=
    if (pairingGraph Sigma.fst t.2).reachableSetoid = ⊤ then
      t.1 * (t.2.map fun e => dressedLine J z (u e.1) (u e.2)).prod
    else 0
  have hs : (L.map f).sum = ∑ i : I, f (T i) := by
    calc
      _ = ((List.ofFn L.get).map f).sum := congrArg (fun ll => (ll.map f).sum) (List.ofFn_get L).symm
      _ = _ := by rw [List.map_ofFn, List.sum_ofFn]; rfl
  rw [hs]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (pairingGraph Sigma.fst (T i).2).reachableSetoid = ⊤
  · simp [f, h, hEmpty]
    ring
  · simp [f, h, hEmpty]

private theorem unary_response_alt_sum {I : Type} {C : I → Type} [∀ i, Fintype (C i)]
    {m : ℕ} (S : Finset I)
    (A : ∀ i, C i → MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ) (W : TreeWords) :
    W.response m (∑ i ∈ S, ∑ a, A i a :
      MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ).alternatization.toMultilinearMap =
      ∑ i ∈ S, ∑ a, W.response m (A i a).alternatization.toMultilinearMap := by
  classical
  let B (i : I) (a : C i) := (A i a).alternatization.toMultilinearMap
  have hMap : (∑ i ∈ S, ∑ a, A i a :
      MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ).alternatization.toMultilinearMap =
      ∑ i ∈ S, ∑ a, B i a := by
    apply MultilinearMap.ext
    intro V
    simp only [map_sum, AlternatingMap.coe_multilinearMap, sum_apply, B]
  rw [hMap]
  calc
    _ = ∑ i ∈ S, W.response m (∑ a, B i a :
        MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ) := by
      simpa only [one_mul, one_smul] using branch_response_sum S (fun _ => (1 : ℂ))
        (fun i => ∑ a, B i a) W
    _ = _ := Finset.sum_congr rfl fun i _ => by
      simpa only [one_mul, one_smul, B] using branch_response_sum (Finset.univ : Finset (C i))
        (fun _ => (1 : ℂ)) (B i) W

/-- At fixed valence and retained embedding the alternate unary test
has a common sum on two prepared placement series. Each signed
Pfaffian term uses its own conserving Fourier product. -/
private theorem printedPreparedUnaryOrdered_hasSum_of_childSymbols {ι : Type} [Countable ι]
    {w : ι → ℝ} {P Q : Position → ι → TreeWords} {N j d m : ℕ}
    (hP : PlacedWordControl w P N) (hQ : PlacedWordControl w Q N)
    (hw : Summable fun i => (w i ^ 4)⁻¹) (Echart : TiltedIsing.Impl.RG.InfraredShellData)
    (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (hEq : ∀ (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)),
      let k := torusConservingMomenta c p
      (∀ i, k i ∈ allowedModes (j + 1)) →
      (∑' i, (P 0 i).symbol d c k) = ∑' i, (Q 0 i).symbol d c k)
    (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1))
    (hk : ∀ i, torusConservingMomenta c p i ∈ allowedModes (j + 1))
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => m)) :
    let R := MultilinearMap.domDomCongr (unarySlotsEquiv m)
      (parentOrderedMultilinear (dressedLine (j + 1) z) e c (torusConservingMomenta c p))
    ∃ b : ℂ,
      HasSum (fun i => TreeWords.response ((P 0 i).flatMap (prepareWord z)) m
        R.alternatization.toMultilinearMap) b ∧
      HasSum (fun i => TreeWords.response ((Q 0 i).flatMap (prepareWord z)) m
        R.alternatization.toMultilinearMap) b := by
  classical
  intro R
  let degree (_ : Fin 1) := m
  let D : PlaneWickDatum 1 d := ⟨degree, e, fun _ => (0, 0)⟩
  let fast := planeInternalSlots D
  let L := pfaffianTerms fast.length fast
  let I := Fin L.length
  let t (i : I) := L.get i
  let active (i : I) : Prop := ¬ (fast.isEmpty ∨ (pairingGraph Sigma.fst (t i).2).reachableSetoid ≠ ⊤)
  let E (i : I) : (Fin (t i).2.length × Fin 2 ⊕ Fin (2 * (d + 1))) ≃ Fin (2 * (m + 1)) :=
    (Equiv.ofBijective _ (printedBranchPairingOccurrences_bijective D (t i) (List.get_mem L i))).trans
      (unarySlotsEquiv m)
  let color (i : I) (a : Fin (t i).2.length → Fin 4) (r : Fin (2 * (m + 1))) :=
    Sum.elim (fun u : Fin (t i).2.length × Fin 2 => a u.1) c ((E i).symm r)
  let k := torusConservingMomenta c p
  choose K g hK hg hs hmap using fun i : I =>
    printedUnaryPairing_point_fourierMaps (Nat.succ_pos j) z hz (E i) c p hk (planeExternalSign D * (t i).1)
  let A (i : I) (a : Fin (t i).2.length → Fin 4) :=
    printedBranchFourierResponse volume (color i a) (torusConservingMomenta (color i a) ∘ K i a)
      ((printedBranchConservingTuple_measurable (color i a)).comp (hK i a)) (g i a) (hg i a)
  let S := Finset.univ.filter active
  have hR : R = ∑ i ∈ S, ∑ a, A i a := by
    rw [Finset.sum_filter]
    apply Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne)
    intro u
    change parentOrderedSymbol (dressedLine (j + 1) z)
      (planeFieldAt ∘ (u ∘ unarySlotsEquiv m)) e c k = _
    rw [unaryOrderedSymbol_point_eq_sum (J := j + 1) z D c p (u ∘ unarySlotsEquiv m)]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : active i
    · rw [ite_eq_right hi, ite_eq_left hi]
      have hpairs : ((t i).2.map (fun a => dressedLine (j + 1) z
          (u (unarySlotsEquiv m a.1)) (u (unarySlotsEquiv m a.2)))).prod =
          ∏ l : Fin (t i).2.length, dressedLine (j + 1) z
            (u (E i (.inl (l, 0)))) (u (E i (.inl (l, 1)))) := by
        let f (a : PlaneSlot degree × PlaneSlot degree) :=
          dressedLine (j + 1) z (u (unarySlotsEquiv m a.1)) (u (unarySlotsEquiv m a.2))
        calc
          _ = ((List.ofFn (t i).2.get).map f).prod :=
            congrArg (fun L => (L.map f).prod) (List.ofFn_get (t i).2).symm
          _ = (List.ofFn (fun l => f ((t i).2.get l))).prod := by rw [List.map_ofFn]; rfl
          _ = _ := List.prod_ofFn
      change (((t i).2.map (fun a => dressedLine (j + 1) z
          (u (unarySlotsEquiv m a.1)) (u (unarySlotsEquiv m a.2)))).prod *
          ∏ a, fieldSymbol (c a) (k a) (planeFieldAt (u (E i (.inr a))))) *
          (planeExternalSign D * (t i).1) = (∑ a, A i a) (planeFieldAt ∘ u)
      rw [hpairs, sum_apply]
      exact hmap i u
    · have hi' : fast.isEmpty ∨ (pairingGraph Sigma.fst (t i).2).reachableSetoid ≠ ⊤ :=
        Classical.not_not.mp hi
      simp only [fast, L, t] at hi'
      simp only [hi', ite_true]
      change 0 = (if active i then ∑ a, A i a else 0) (planeFieldAt ∘ u)
      rw [ite_eq_right hi, zero_apply]
  have hSlice (i : I) (a : Fin (t i).2.length → Fin 4) :=
    printedPreparedBranch_fourierResponse_hasSum_of_conserving volume hP hQ hw Echart z
      hEq m (color i a) (K i a) (hK i a) (g i a) (hg i a) (hs i a)
  choose b hLeft hRight using hSlice
  have hEval (W : TreeWords) :
      W.response m R.alternatization.toMultilinearMap =
        ∑ i ∈ S, ∑ a, W.response m (A i a).alternatization.toMultilinearMap := by
    rw [hR]
    exact unary_response_alt_sum S A W
  exact ⟨∑ i ∈ S, ∑ a, b i a,
    (hasSum_sum (s := S) fun i _ => hasSum_sum (s := Finset.univ) fun a _ => hLeft i a).congr_fun
      (fun _ => hEval _),
    (hasSum_sum (s := S) fun i _ => hasSum_sum (s := Finset.univ) fun a _ => hRight i a).congr_fun
      (fun _ => hEval _)⟩

/-- Restore all retained embeddings, then account for the incoming
alternating permutation factorial on the complete unary fast map. -/
private theorem printedPreparedUnaryFastDegree_hasSum_of_childSymbols {ι : Type} [Countable ι]
    {w : ι → ℝ} {P Q : Position → ι → TreeWords} {N j d m : ℕ}
    (hP : PlacedWordControl w P N) (hQ : PlacedWordControl w Q N)
    (hw : Summable fun i => (w i ^ 4)⁻¹) (Echart : TiltedIsing.Impl.RG.InfraredShellData)
    (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (hEq : ∀ (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)),
      let k := torusConservingMomenta c p
      (∀ i, k i ∈ allowedModes (j + 1)) →
      (∑' i, (P 0 i).symbol d c k) = ∑' i, (Q 0 i).symbol d c k)
    (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1))
    (hk : ∀ i, torusConservingMomenta c p i ∈ allowedModes (j + 1)) :
    let R := unaryFastTest (j + 1) z hz m (wordSymbolMap c (torusConservingMomenta c p))
    ∃ b : ℂ,
      HasSum (fun i => TreeWords.response ((P 0 i).flatMap (prepareWord z)) m R.toMultilinearMap) b ∧
      HasSum (fun i => TreeWords.response ((Q 0 i).flatMap (prepareWord z)) m R.toMultilinearMap) b := by
  classical
  intro R
  let I := Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => m)
  let k := torusConservingMomenta c p
  let L (e : I) := (parentOrderedMultilinear (dressedLine (j + 1) z) e c k).domDomCongr (unarySlotsEquiv m)
  choose b hL hR using fun e : I =>
    printedPreparedUnaryOrdered_hasSum_of_childSymbols hP hQ hw Echart z hz hEq c p hk e
  have hr : R.toMultilinearMap = ∑ e : I, L e := by
    apply MultilinearMap.ext
    intro V
    let W : TreeWords := [⟨m, ⟨1, V⟩⟩]
    have hRead := unaryFast_response_read (j + 1) z hz W (wordSymbolMap c k)
    have hLeft : (contractFastChildren (j + 1) z (s := 0) (fun _ => W)).symbol d c k =
        R V := by
      change (contractFastChildren (j + 1) z (s := 0) (fun _ => W)).response d
        (wordSymbolMap c k).toMultilinearMap = R V
      refine hRead.trans ?_
      simp only [W, TreeWords.read, TreeWords.sumWords, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, one_mul, wordShape]
      rfl
    change R V = _
    rw [← hLeft, contractFastChildren_symbol_ordered]
    simp [W, L, MultilinearMap.domDomCongr_apply, unarySlotsEquiv, parentOrderedMultilinear]
    rfl
  let a : ℂ := (Nat.factorial (2 * (m + 1)) : ℂ)
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ht : a • R.toMultilinearMap = ∑ e : I, (L e).alternatization.toMultilinearMap := by
    have hh := congrArg (fun M : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ =>
      M.alternatization) hr
    rw [AlternatingMap.coe_alternatization, map_sum] at hh
    apply MultilinearMap.ext
    intro W
    have hW := congrArg (fun M : PlaneField [⋀^Fin (2 * (m + 1))]→ₗ[ℂ] ℂ => M W) hh
    simpa only [sum_apply, smul_apply, AlternatingMap.coe_multilinearMap, Fintype.card_fin,
      nsmul_eq_mul, smul_eq_mul, a] using hW
  have hTest (W : TreeWords) :
      W.response m R.toMultilinearMap = a⁻¹ * ∑ e : I, W.response m (L e).alternatization.toMultilinearMap := by
    have hh : W.response m (a • R.toMultilinearMap :
        MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ) =
        a * W.response m R.toMultilinearMap := by
      simpa only [Finset.sum_singleton] using branch_response_sum ({()} : Finset Unit)
        (fun _ => a) (fun _ => R.toMultilinearMap) W
    have hSum : W.response m (∑ e : I, (L e).alternatization.toMultilinearMap :
        MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ) =
        ∑ e : I, W.response m (L e).alternatization.toMultilinearMap := by
      simpa only [one_mul, one_smul] using branch_response_sum Finset.univ (fun _ : I => (1 : ℂ))
        (fun e : I => (L e).alternatization.toMultilinearMap) W
    rw [← hSum, ← ht, hh, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  exact ⟨_, ((hasSum_sum (s := Finset.univ) fun e _ => hL e).mul_left a⁻¹).congr_fun (fun _ => hTest _),
    ((hasSum_sum (s := Finset.univ) fun e _ => hR e).mul_left a⁻¹).congr_fun (fun _ => hTest _)⟩

/-- The prepared fast unary contraction preserves equality of the summed
active conserving child symbols. Only finitely many input degrees occur
in the fixed inherited tree. -/
theorem printedPreparedUnaryFast_conserving_hasSum_of_childSymbols {ι : Type} [Countable ι]
    {w : ι → ℝ} {P Q : Position → ι → TreeWords} {N j d : ℕ}
    (hP : PlacedWordControl w P N) (hQ : PlacedWordControl w Q N)
    (hw : Summable fun i => (w i ^ 4)⁻¹) (Echart : TiltedIsing.Impl.RG.InfraredShellData)
    (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (hEq : ∀ (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)),
      let k := torusConservingMomenta c p
      (∀ i, k i ∈ allowedModes (j + 1)) →
      (∑' i, (P 0 i).symbol d c k) = ∑' i, (Q 0 i).symbol d c k)
    (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1))
    (hk : ∀ i, torusConservingMomenta c p i ∈ allowedModes (j + 1)) :
    let k := torusConservingMomenta c p
    let f (H : Position → ι → TreeWords) (i : ι) :=
      (contractFastChildren (j + 1) z (s := 0) (fun _ => (H 0 i).flatMap (prepareWord z))).symbol d c k
    ∃ b : ℂ, HasSum (f P) b ∧ HasSum (f Q) b := by
  classical
  intro k f
  let R (m : ℕ) := unaryFastTest (j + 1) z hz m (wordSymbolMap c k)
  choose b hFS hGS using fun m : ℕ =>
    printedPreparedUnaryFastDegree_hasSum_of_childSymbols (m := m) hP hQ hw Echart z hz hEq c p hk
  let S := Finset.range N
  have heval (H : Position → ι → TreeWords) (hH : PlacedWordControl w H N) (i : ι) :
      f H i = ∑ m ∈ S, TreeWords.response ((H 0 i).flatMap (prepareWord z)) m (R m).toMultilinearMap := by
    let W : TreeWords := (H 0 i).flatMap (prepareWord z)
    have hCap (M : WeightedWord) (hM : M ∈ W) : M.1 ∈ S :=
      Finset.mem_range.mpr (Nat.lt_of_succ_le ((hH.prepare z).valence 0 i M hM))
    change (contractFastChildren (j + 1) z (s := 0) (fun _ => W)).response d
      (wordSymbolMap c k).toMultilinearMap = _
    rw [unaryFast_response_read (j + 1) z hz]
    exact read_eq_sum_response W S hCap (fun m => (R m).toMultilinearMap)
  exact ⟨_, (hasSum_sum (s := S) fun m _ => hFS m).congr_fun (heval P hP),
    (hasSum_sum (s := S) fun m _ => hGS m).congr_fun (heval Q hQ)⟩

end TiltedIsing.Impl.Reference.GMT17Printed
