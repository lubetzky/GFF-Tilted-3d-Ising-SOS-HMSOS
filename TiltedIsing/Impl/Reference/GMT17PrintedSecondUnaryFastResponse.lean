-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentResponse
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentRegrouping
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondResolveParent
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondSinglePlaquette
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondEndpointResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopChargedSelection
import Mathlib.Tactic

/-! # Fast unary second vertices on the original printed children -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The signed response to the complete ordered input of a unary vertex. -/
noncomputable def secondUnaryFastResponse (z : ℝ) (m : ℕ) {d : ℕ}
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ :=
  secondParentChildResponse (degree := fun _ : Fin 1 => m)
    (dressedLine 1 z) c k 0 (fun _ => 0)

theorem secondUnaryFastResponse_apply (z : ℝ) (m : ℕ) {d : ℕ}
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (V : Fin (2 * (m + 1)) → PlaneField) :
    secondUnaryFastResponse z m c k V =
      ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => m),
        parentOrderedSymbol (dressedLine 1 z) (fun b => V b.2) e c k := by
  rw [secondUnaryFastResponse, secondParentChildResponse_apply]
  rw [secondParentMultilinear_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  funext b
  obtain ⟨i, j⟩ := b
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

private theorem secondUnaryFastResponse_of_le (z : ℝ) {m d : ℕ} (hm : m ≤ d)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (V : Fin (2 * (m + 1)) → PlaneField) :
    secondUnaryFastResponse z m c k V = 0 := by
  rw [secondUnaryFastResponse_apply]
  apply Finset.sum_eq_zero
  intro e _
  let D : PlaneWickDatum 1 d := ⟨fun _ => m, e, fun _ => (0, 0)⟩
  have h := selection_fast_length e
  change (planeInternalSlots D).length + 2 * (d + 1) = 2 * (∑ _i : Fin 1, (m + 1)) at h
  rw [Fin.sum_univ_one] at h
  have he : (planeInternalSlots D).isEmpty = true :=
    List.isEmpty_iff_length_eq_zero.mpr (by omega)
  unfold parentOrderedSymbol
  exact ite_eq_left he

private theorem secondUnaryFastResponse_onsite (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (m : ℕ)
    {d : ℕ} (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (x : Position) (γ : Fin (2 * (m + 1)) → Fin 4) :
    secondUnaryFastResponse z m c k (fun i => planeFieldAt (x, γ i)) = 0 := by
  rw [secondUnaryFastResponse_apply]
  apply Finset.sum_eq_zero
  intro e _
  let D : PlaneWickDatum 1 d := ⟨fun _ => m, e, fun _ => (0, 0)⟩
  unfold parentOrderedSymbol
  change (if (planeInternalSlots D).isEmpty then 0 else _) = 0
  split
  · rfl
  · rename_i hne
    have hf : planeInternalSlots D ≠ [] := fun h => hne (by simp [h])
    rw [sameSite_connectedPfaffian_eq_zero 1 hz Sigma.fst (planeInternalSlots D) hf x
      (fun b => γ b.2), mul_zero, zero_mul]

private theorem unary_symbol_eq_sum_response (z : ℝ) (P : TreeWords) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    (contractFastChildren 1 z (s := 0) (fun _ => P)).symbol d c k =
      (P.map fun M => M.2.weight * secondUnaryFastResponse z M.1 c k M.2.field).sum := by
  classical
  let W (M : WeightedWord) : ℂ := M.2.weight * secondUnaryFastResponse z M.1 c k M.2.field
  have h (f : Fin 1 → Fin P.length) :
      (contractFastWords 1 z (fun i => P.get (f i))).symbol d c k = W (P.get (f 0)) := by
    have hf : (fun i : Fin 1 => P.get (f i)) = fun _ => P.get (f 0) :=
      funext fun i => congrArg (P.get ∘ f) (Fin.eq_zero i)
    rw [hf, contractFastWords_symbol_ordered]
    simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      W, secondUnaryFastResponse_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
  have ht : (contractFastChildren 1 z (s := 0) (fun _ => P)).symbol d c k =
      ∑ f : Fin 1 → Fin P.length, (contractFastWords 1 z (fun i => P.get (f i))).symbol d c k := by
    simp only [TreeWords.symbol, contractFastChildren, list_sum_map_flatMap, Finset.sum_map_toList]
  rw [ht]
  simp only [h]
  have hs := Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin P.length))
    (fun f => W (P.get (f 0))) (fun i => W (P.get i)) (fun _ => rfl)
  exact hs.trans (P.sumWords_eq_sum_get W).symm

private theorem secondUnary_fast_remainder_response (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    {m d : ℕ} (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (A : ℂ) (u : Fin (2 * (m + 1)) → Leg) :
    (remainderAt m A u).response m (secondUnaryFastResponse z m c k) =
      A * secondUnaryFastResponse z m c k (fun i => planeFieldAt (u i)) := by
  classical
  have h := secondParentChildResponse_remainder (degree := fun _ : Fin 1 => m)
    (dressedLine 1 z) c k 0 (fun _ => 0) A u
  change _ = _ at h
  change (remainderAt m A u).response m (secondUnaryFastResponse z m c k) =
    A * ∑ j, secondRemainderTermWeight m u j *
      secondUnaryFastResponse z m c k (fun i => planeFieldAt (secondRemainderTermWord m u j i))
    at h
  rw [h]
  let R := secondUnaryFastResponse z m c k
  change A * (∑ j, secondRemainderTermWeight m u j *
    R (fun i => planeFieldAt (secondRemainderTermWord m u j i))) = A * R _
  apply congrArg (A * ·)
  dsimp only [R]
  rcases m with _ | _ | m
  · simp only [secondUnaryFastResponse_of_le z (Nat.zero_le d) c k, mul_zero, Finset.sum_const_zero]
  · change (∑ j : Fin 2, secondRemainderTermWeight 1 u j *
      secondUnaryFastResponse z 1 c k
        (fun i => planeFieldAt (secondRemainderTermWord 1 u j i))) = _
    rw [Fin.sum_univ_two]
    change 1 * secondUnaryFastResponse z 1 c k (fun i => planeFieldAt (u i)) +
      (-1) * secondUnaryFastResponse z 1 c k (fun i => planeFieldAt ((u 0).1, (u i).2)) = _
    rw [secondUnaryFastResponse_onsite z hz, mul_zero, add_zero, one_mul]
  · change (∑ _j : Fin 1, 1 * secondUnaryFastResponse z (m + 2) c k
      (fun i => planeFieldAt (u i))) = _
    rw [Fin.sum_univ_one, one_mul]

private theorem secondUnaryFast_response_prepare (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) {d : ℕ}
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (M : WeightedWord) :
    ((prepareWord z M).map fun N =>
      N.2.weight * secondUnaryFastResponse z N.1 c k N.2.field).sum =
      rescaleEven z M.1 * M.2.weight * secondUnaryFastResponse z M.1 c k M.2.field := by
  classical
  obtain ⟨m, M⟩ := M
  let R := secondUnaryFastResponse z m c k
  have hrewrite : ((prepareWord z ⟨m, M⟩).map fun N =>
      N.2.weight * secondUnaryFastResponse z N.1 c k N.2.field).sum =
      (prepareWord z ⟨m, M⟩).response m R := by
    unfold TreeWords.response
    congr 1
    apply List.map_congr_left
    intro N hN
    have he := prepareWord_mem_degree hN
    obtain ⟨n, N⟩ := N
    change n = m at he
    subst n
    simp [R]
  rw [hrewrite]
  have hR : R M.field = ∑ u ∈ Fintype.piFinset (fun i => (M.field i).support),
      (∏ i, M.field i (u i)) * R (fun i => planeFieldAt (u i)) := by
    have h (i) : M.field i = ∑ b ∈ (M.field i).support, M.field i b • planeFieldAt b := by
      simpa only [Finsupp.sum, planeFieldAt, Finsupp.smul_single, smul_eq_mul, mul_one] using
        (Finsupp.sum_single (M.field i)).symm
    calc
      _ = R (fun i => ∑ b ∈ (M.field i).support, M.field i b • planeFieldAt b) :=
        congrArg R (funext h)
      _ = _ := by rw [R.map_sum_finset]; simp only [R.map_smul_univ, smul_eq_mul]
  rcases m with _ | _ | m
  · have hprep : (prepareWord z ⟨0, M⟩).response 0 R =
        ∑ u ∈ Fintype.piFinset (fun i => (M.field i).support),
          (remainderAt 0 (rescaleEven z 0 * M.weight * ∏ i, M.field i (u i)) u).response 0 R := by
      rw [prepareWord, TreeWords.response, list_sum_map_flatMap, Finset.sum_map_toList]
      rfl
    rw [hprep, hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [R]
    rw [secondUnary_fast_remainder_response z hz, mul_assoc]
  · have hprep : (prepareWord z ⟨1, M⟩).response 1 R =
        ∑ u ∈ Fintype.piFinset (fun i => (M.field i).support),
          (remainderAt 1 (rescaleEven z 1 * M.weight * ∏ i, M.field i (u i)) u).response 1 R := by
      rw [prepareWord, TreeWords.response, list_sum_map_flatMap, Finset.sum_map_toList]
      rfl
    rw [hprep, hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [R]
    rw [secondUnary_fast_remainder_response z hz, mul_assoc]
  · simp [prepareWord, TreeWords.response, R]

/-- For a printed unary second vertex, the fast contraction of each inherited
word is its rescaled unprojected contraction. In degree two the fast complement
leaves no positive external degree. For a quartic word the collapsed projection
has zero fast contraction because both ends of every fast line are onsite. -/
theorem secondUnaryFast_symbol_eq_unprojected (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (P : TreeWords) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    (contractFastChildren 1 z (s := 0) (fun _ => P.flatMap (prepareWord z))).symbol d c k =
      (P.map fun M => rescaleEven z M.1 * M.2.weight *
        secondUnaryFastResponse z M.1 c k M.2.field).sum := by
  rw [unary_symbol_eq_sum_response, list_sum_map_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro M _
  exact secondUnaryFast_response_prepare z hz c k M

/-- At each original top placement, the inherited fast word evaluated by the
unary second vertex has all retained permutations and their translated phases.
Both fast contractions remain signed. -/
theorem secondUnaryFast_topChild_response_eq_endpointCoords
    (a z : ℝ) (hz : ‖(z : ℂ)‖ < 1) {s m d : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint)
    (p : ShellTree.Positions 0 ⟨s, endpoints⟩)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let t := topPlacementEquiv endpoints p
    (topFastChildWords a endpoints p).response m (secondUnaryFastResponse z m c k) =
      ∑ e : Fin (2 * (m + 1)) ↪ PlaneSlot (fun i => (endpoints i).degree),
        ∑ color : PlaneSlot (fun i => (endpoints i).degree) → Fin 4,
          let u : TopCanonicalPlacement m := ⟨⟨s, endpoints⟩, e, color, t⟩
          let word := (topContourPlacementDatum endpoints u.2).1.val
          let x := Fin.cases 0 t (e 0).1 + (endpoints (e 0).1).sites (e 0).2
          topPlacedCoefficient a u * (∏ i, fermiPhase (word i).2 x) *
            secondUnaryFastResponse z m c k
              (fun i => planeFieldAt (translateResolvedWord word x i)) := by
  apply topFastChild_response_eq_endpointCoords
  intro W σ
  let D : Fin 1 → ℕ := fun _ => m
  let F (b : PlaneSlot D) := W b.2
  have hC : ∀ u v, dressedLine 1 z u v = -dressedLine 1 z v u :=
    planeCovariance_skew_of_norm_lt_one 1 hz
  have h := secondParentMultilinear_permute (dressedLine 1 z) hC F (fun _ => σ) c k
  rw [secondUnaryFastResponse_apply, secondUnaryFastResponse_apply]
  simp only [secondParentMultilinear_apply] at h
  change (∑ e, parentOrderedSymbol (dressedLine 1 z) (fun b : PlaneSlot D => W (σ b.2)) e c k) =
    (∏ _i : Fin 1, ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
      ∑ e, parentOrderedSymbol (dressedLine 1 z) (fun b : PlaneSlot D => W b.2) e c k at h
  rw [Fin.prod_univ_one] at h
  exact h

/-- At the actual unary printed plaquette, the full fast quadratic response
is the signed sum over bare colors and the resolved parent selections.
The local subtraction vanishes in this fast test. -/
theorem secondTreeFast_unary_plaquette_quadratic_symbol_eq (a w z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (p : ShellTree.Positions 0 (GN.bareEndpoint 1 .plaquette))
    (c : Fin 2 → Fin 4) (k : Fin 2 → Momentum) :
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    (secondTreeFastWords a s (.inl (GN.bareEndpoint 1 .plaquette)) 0 p).symbol 0 c k =
      ∑ γ : Fin 4 → Fin 4, ∑ e : Fin 2 ↪ PlaneSlot (fun _ : Fin 1 => 1),
        secondCompleteRelativeSymbol a w z
          (⟨fun _ => 1, e, Fin.elim0, fun _ => Sum.inl ((⟨0, by change 0 < 1; decide⟩, γ), ⟨0, by change 0 < 2; decide⟩)⟩ :
            SecondCompleteRelativeIndex 0 0) c k := by
  classical
  intro s
  let τ : ShellTree 0 := GN.bareEndpoint 1 .plaquette
  let P := ShellTree.words a 0 (s ∘ Fin.castSucc) τ 0 p
  change (contractFastChildren 1 z (s := 0) (fun _ => P.flatMap (prepareWord z))).symbol 0 c k = _
  rw [secondUnaryFast_symbol_eq_unprojected z hz]
  let f (M : WeightedWord) :=
    rescaleEven z M.1 * M.2.weight * secondUnaryFastResponse z M.1 (d := 0) c k M.2.field
  have hs : (s ∘ Fin.castSucc) = fun _ : Fin 1 => (bareCoordinate a, 0) := by
    funext j
    rw [Fin.eq_zero j]
    rfl
  have hP : P = BareEndpoint.plaquette.words a 0 ++ topFastChildWords a τ.2 p := by
    unfold P
    rw [hs]
    simpa only [τ, GN.bareEndpoint, ite_eq_left rfl, ite_true] using
      topChild_words_eq_carry_append_fast a (bareCoordinate a)
        (fun _ : Fin 1 => BareEndpoint.plaquette) p
  change (P.map f).sum = _
  rw [hP, List.map_append, List.sum_append]
  have hf : ((topFastChildWords a τ.2 p).map f).sum = 0 := by
    apply List.sum_eq_zero
    intro b hb
    obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hb
    unfold topFastChildWords at hM
    have hm := contractFastWord_unary_degree_lt 0 0 _ hM
    have hzero : M.1 = 0 := by change M.1 < 1 at hm; omega
    obtain ⟨m, M⟩ := M
    change m = 0 at hzero
    subst m
    simp only [f, secondUnaryFastResponse_of_le z (d := 0) (Nat.le_refl 0) c k, mul_zero]
  rw [hf, add_zero]
  let R := secondUnaryFastResponse z 1 (d := 0) c k
  let x : Fin 4 → Position := plaquetteOffset
  simp only [BareEndpoint.words, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change rescaleEven z 1 * BareEndpoint.plaquette.activity a * R (fun i => bareFieldAt (0 + x i)) = _
  simp only [zero_add, bareFieldAt]
  rw [R.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [R.map_smul_univ, smul_eq_mul]
  change (rescaleEven z 1 * BareEndpoint.plaquette.activity a) *
    ((∏ i, fermiPrefactor (γ i) * fermiPhase (γ i) (x i)) *
      secondUnaryFastResponse z 1 (d := 0) c k (fun i => planeFieldAt (x i, γ i))) = _
  rw [secondUnaryFastResponse_apply, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  let A : SecondCompleteRelativeIndex 0 0 :=
    ⟨fun _ => 1, e, Fin.elim0, fun _ => Sum.inl ((⟨0, by change 0 < 1; decide⟩, γ), ⟨0, by change 0 < 2; decide⟩)⟩
  have hx (i : Fin 1) : Fin.cases (motive := fun _ => Position) 0 A.2.2.1 i = 0 := by
    rw [Fin.eq_zero i, Fin.cases_zero]
  have hword (i : Fin 1) (j : Fin 4) :
      secondCompleteChildWord (A.1 i) (A.2.2.2 i) j = (x j, γ j) := by
    rfl
  have hleg (b : PlaneSlot A.1) : secondCompleteRelativeLegs A b = (x b.2, γ b.2) := by
    change ((secondCompleteChildWord (A.1 b.1) (A.2.2.2 b.1) b.2).1 +
      Fin.cases (motive := fun _ => Position) 0 A.2.2.1 b.1, (secondCompleteChildWord (A.1 b.1) (A.2.2.2 b.1) b.2).2) = _
    rw [hword, hx, add_zero]
  have hwgt (i : Fin 1) : secondCompleteChildCoefficient a w z (A.1 i) (A.2.2.2 i) =
      rescaleEven z 1 * (BareEndpoint.plaquette.activity a *
        (∏ j, fermiPrefactor (γ j) * fermiPhase (γ j) (x j)) * 1) := by
    rfl
  change _ = secondCompleteRelativeSymbol a w z A c k
  unfold secondCompleteRelativeSymbol
  have hphase (b : Fin 4) : fermiPhase (γ b) (0 : Position) = 1 := by
    simp [fermiPhase, positionCharacter]
  have he : A.2.1 = e := rfl
  simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, hwgt, hword, hx,
    hphase, Finset.prod_const_one, mul_one, hleg, he]
  rw [show (∏ _i : Fin 1, rescaleEven z 1 * (BareEndpoint.plaquette.activity a *
      ∏ j, fermiPrefactor (γ j) * fermiPhase (γ j) (x j))) = _ from Fin.prod_univ_one _]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
