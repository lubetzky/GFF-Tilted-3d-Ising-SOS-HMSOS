-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairMasks
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairAddress
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairCoefficient
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairTopSupport
import Mathlib.Tactic

/-! # The two successive raw one-pair sectors of the chart -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private def PairIndex (N : ℕ) :=
  {i : JetKernelOneStepCanonicalSelfIndex // i.1 = N ∧ i.2.1.val = 0}

private abbrev PairSelections (N : ℕ) :=
  JetKernelOneStepSelections (fun _ : Fin 1 => N + 2) (fun _ => N)

private abbrev PairColours (N : ℕ) (S : PairSelections N) :=
  JetKernelOneStepColorFiber (fun _ : Fin 1 => N) (fun _ => N) S

private noncomputable def pairIndexEquiv (N : ℕ) :
    (Σ S : PairSelections N, PairColours N S) ≃ PairIndex N := by
  let c : {c // c ∈ Finset.range (N + 1)} := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  let f (u : Σ S : PairSelections N, PairColours N S) : PairIndex N :=
    ⟨⟨N, c, u⟩, rfl, rfl⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq
      (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2)).2
  · rintro ⟨⟨n, b, u⟩, hn, hb⟩
    change n = N at hn
    subst n
    have hbc : b = c := Subtype.ext hb
    subst b
    exact ⟨u, rfl⟩

private theorem pairIndexEquiv_datum (N : ℕ) (u : Σ S : PairSelections N, PairColours N S) :
    ((pairIndexEquiv N) u).val.datum =
      jetKernelOneStepDatumOfFiber (by decide : 0 < 1) _ _ u.1 u.2 := rfl

private noncomputable instance pairIndexFintype (N : ℕ) : Fintype (PairIndex N) :=
  Fintype.ofEquiv _ (pairIndexEquiv N)

private theorem pairIndex_external (N : ℕ) (i : PairIndex N) : i.val.datum.external = N := by
  have h := i.val.datum.external_eq
  rw [Fin.sum_univ_one] at h
  change i.val.datum.external = i.val.1 - i.val.2.1.val at h
  have h₁ := i.property.1
  have h₂ := i.property.2
  omega

private theorem pairIndex_total (N : ℕ) (i : PairIndex N) :
    i.val.datum.pairs + i.val.datum.pairs + i.val.datum.external = 1 + 1 + N := by
  rw [← i.val.datum.total_degree, Fin.sum_univ_one]
  change i.val.1 + 2 = 1 + 1 + N
  rw [i.property.1]
  omega

private theorem pairIndex_pinnedAt {N : ℕ}
    (g : JetKernelOneStepPairingData chartCellFermi) (i : PairIndex N)
    (a : ℝ) (e : BareEndpoint) (hN : 1 + 1 + N = 2 * (e.degree + 1)) :
    let K := JetKernel.oneStepCanonicalSelf g i.val (printedPreparedBareTerm a e)
    ∀ (j : Fin N) (x : Position), {v : Fin N → JetLeg × Position |
      (v j).2 = x ∧ K.value N (fun l => (v l).1) (fun l => (v l).2) ≠ 0}.Finite := by
  let t := i.val
  let K := JetKernel.oneStepCanonicalSelf g t (printedPreparedBareTerm a e)
  have hTotal : t.datum.pairs + t.datum.pairs + t.datum.external = 2 * (e.degree + 1) :=
    (pairIndex_total N i).trans hN
  have hPinned : ∀ (j : Fin t.datum.external) (x : Position),
      {v : Fin t.datum.external → JetLeg × Position |
        (v j).2 = x ∧ K.value t.datum.external (fun l => (v l).1) (fun l => (v l).2) ≠ 0}.Finite :=
    printedPreparedBareTopTerm_finite_fixedSlot g a e t hTotal
  exact Eq.mp (congrArg (fun n => ∀ (j : Fin n) (x : Position),
      {v : Fin n → JetLeg × Position |
        (v j).2 = x ∧ K.value n (fun l => (v l).1) (fun l => (v l).2) ≠ 0}.Finite)
    (pairIndex_external N i)) hPinned

private theorem pairIndex_sum_value {N : ℕ} (hN : 2 ≤ N) (he : Even (N + 2))
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    (v : Fin N → JetLeg × Position)
    (hK : ∀ (j : Fin (1 + 1 + N)) (x : Position), {u : Fin (1 + 1 + N) → JetLeg × Position |
      (u j).2 = x ∧ K.value _ (fun l => (u l).1) (fun l => (u l).2) ≠ 0}.Finite) :
    (∑ i : PairIndex N, (JetKernel.oneStepCanonicalSelf g i.val K).value N
      (fun j => (v j).1) (fun j => (v j).2)) =
        ∑' z, printedPreparedUnaryDirectedRow (m := 1) g K v z := by
  classical
  let S := PairSelections N
  let C := PairColours N
  let U (i : PairIndex N) :=
    (JetKernel.oneStepCanonicalSelf g i.val K).value N (fun j => (v j).1) (fun j => (v j).2)
  let V (s : S) (b : C s) :=
    (JetKernel.oneStepColorContraction g 1 (jetKernelOneStepDatumOfFiber
      (by decide) _ _ s b) (fun _ => K)).value N (fun j => (v j).1) (fun j => (v j).2)
  change (∑ i, U i) = _
  calc
    _ = ∑ u : Σ s : S, C s, V u.1 u.2 := by
      refine Fintype.sum_equiv (pairIndexEquiv N).symm _ _ ?_
      intro i
      have hd := pairIndexEquiv_datum N ((pairIndexEquiv N).symm i)
      rw [Equiv.apply_symm_apply] at hd
      change (JetKernel.oneStepColorContraction g 1 i.val.datum (fun _ => K)).value N _ _ = _
      unfold V
      rw [hd]
    _ = ∑ s : S, ∑ b : C s, V s b := Fintype.sum_sigma _
    _ = _ := by
      have hh := printedPreparedUnary_sum_masks_value (f := N) (m := 1)
        (by omega : N + 2 = 1 + 1 + N) hN he g K v hK
      simpa only [pairNormalization, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
        Nat.reduceDiv, pow_zero, Nat.factorial_one, Nat.cast_one, one_pow, div_one, one_mul] using hh

/-- The fixed-site coefficient of the two raw one-pair chart sectors is
a joint sum carrying one directed covariance from each shell. Both
blocks of fast occurrences are still attached to the original contour. -/
private theorem raw_twoPair_value {N : ℕ} (hN : 2 ≤ N) (he : Even N)
    (g₀ g₁ : JetKernelOneStepPairingData chartCellFermi) (a : ℝ) (e : BareEndpoint)
    (hVal : 1 + 1 + (1 + 1 + N) = 2 * (e.degree + 1)) (v : Fin N → JetLeg × Position) :
    let B := printedPreparedBareTerm a e
    let K (j : PairIndex (1 + 1 + N)) := JetKernel.oneStepCanonicalSelf g₀ j.val B
    let r (z : Fin (1 + 1) → JetLeg × Position) :=
      if PrintedPreparedBareOrdered (m := 1) (Fin.append z v)
      then (jetKernelOneStepCovariance g₁.value z).det else 0
    (∑ j : PairIndex (1 + 1 + N), ∑ i : PairIndex N,
      (JetKernel.oneStepCanonicalSelf g₁ i.val (K j)).value N
        (fun k => (v k).1) (fun k => (v k).2)) =
      ∑' u : (Fin (1 + 1) → JetLeg × Position) × (Fin (1 + 1) → JetLeg × Position),
        printedPreparedUnaryDirectedRow (m := 1) g₀ B (Fin.append u.2 v) u.1 * r u.2 := by
  classical
  intro B K r
  let M := 1 + 1 + N
  let A (j : PairIndex M) (z : Fin (1 + 1) → JetLeg × Position) :=
    printedPreparedUnaryDirectedRow (m := 1) g₁ (K j) v z
  let F (u : (Fin (1 + 1) → JetLeg × Position) × (Fin (1 + 1) → JetLeg × Position)) :=
    printedPreparedUnaryDirectedRow (m := 1) g₀ B (Fin.append u.2 v) u.1 * r u.2
  have hK := fun j : PairIndex M => pairIndex_pinnedAt g₀ j a e hVal
  have hB : ∀ (j : Fin (1 + 1 + M)) (x : Position), {u : Fin (1 + 1 + M) → JetLeg × Position |
      (u j).2 = x ∧ B.value _ (fun l => (u l).1) (fun l => (u l).2) ≠ 0}.Finite :=
    printedPreparedBareTerm_finite_fixedSlot_at a e (1 + 1 + M) hVal
  have hEven : Even (N + 2) := he.add (by decide)
  have hEven' : Even (M + 2) := (show Even M from (by decide : Even (1 + 1)).add he).add (by decide)
  have hA (j : PairIndex M) : Summable (A j) :=
    unaryFixedSiteRow_withMask_summable g₁ (K j) ⟨0, by omega⟩ v (hK j)
      (fun z => PrintedPreparedBareOrdered (m := 1) (Fin.append z v))
  have hJ (z : Fin (1 + 1) → JetLeg × Position) :
      (∑ j : PairIndex M, A j z) = ∑' y, F (y, z) := by
    let w : Fin M → JetLeg × Position := Fin.append z v
    have hTop := pairIndex_sum_value (N := M) (by dsimp [M]; omega) hEven' g₀ B w hB
    have hMul (j : PairIndex M) : A j z = (K j).value M (fun l => (w l).1) (fun l => (w l).2) * r z := by
      let c := (K j).value M (fun l => (w l).1) (fun l => (w l).2)
      let b := (jetKernelOneStepCovariance (q := 1) g₁.value z).det
      change (if PrintedPreparedBareOrdered (m := 1) w then c * b else 0) =
        c * (if PrintedPreparedBareOrdered (m := 1) w then b else 0)
      split_ifs <;> first | rfl | exact (mul_zero _).symm
    simp_rw [hMul]
    rw [← Finset.sum_mul, hTop, ← tsum_mul_right]
  have hF : Summable F := by
    have HH := printedPreparedBareNested_summable a e hVal
      (Equiv.refl (Fin M)) (Equiv.refl (Fin N)) ⟨0, by omega⟩ v
      (fun u =>
        let w : Fin M → JetLeg × Position := Fin.append u.2 v
        let W : Fin (1 + 1 + M) → JetLeg × Position := Fin.append u.1 w
        (if PrintedPreparedBareOrdered (m := 1) W
          then (jetKernelOneStepCovariance g₀.value u.1).det else 0) * r u.2)
    refine HH.congr fun u => ?_
    let w : Fin M → JetLeg × Position := Fin.append u.2 v
    let W : Fin (1 + 1 + M) → JetLeg × Position := Fin.append u.1 w
    have hW : printedPreparedNestedOccurrences (Equiv.refl (Fin M)) (Equiv.refl (Fin N)) v u = W := by
      simp only [printedPreparedNestedOccurrences, Equiv.refl, Equiv.coe_fn_mk, Function.comp_id, W, w]
    change B.value _ (fun l => (printedPreparedNestedOccurrences
      (Equiv.refl (Fin M)) (Equiv.refl (Fin N)) v u l).1)
      (fun l => (printedPreparedNestedOccurrences (Equiv.refl (Fin M)) (Equiv.refl (Fin N)) v u l).2) *
        ((if PrintedPreparedBareOrdered (m := 1) W
        then (jetKernelOneStepCovariance g₀.value u.1).det else 0) * r u.2) = F u
    rw [hW]
    let c := B.value (1 + 1 + M) (fun l => (W l).1) (fun l => (W l).2)
    let b := (jetKernelOneStepCovariance (q := 1) g₀.value u.1).det
    change c * ((if PrintedPreparedBareOrdered (m := 1) W then b else 0) * r u.2) =
      (if PrintedPreparedBareOrdered (m := 1) W then c * b else 0) * r u.2
    split_ifs <;> simp only [mul_assoc, mul_zero, zero_mul]
  have hRows :
      (∑ j : PairIndex M, ∑ i : PairIndex N,
        (JetKernel.oneStepCanonicalSelf g₁ i.val (K j)).value N
          (fun k => (v k).1) (fun k => (v k).2)) =
        ∑ j : PairIndex M, ∑' z, A j z :=
    Finset.sum_congr rfl fun j _ => pairIndex_sum_value hN hEven g₁ (K j) v (hK j)
  refine hRows.trans ?_
  change (∑ j : PairIndex M, ∑' z, A j z) = ∑' u, F u
  rw [← Summable.tsum_finsetSum (fun j _ => hA j)]
  simp_rw [hJ]
  have hf := hF.prod_symm
  exact (hf.tsum_prod' hf.prod_factor).symm.trans ((Equiv.prodComm _ _).tsum_eq F)

private theorem sum_twoPair_addresses (e : BareEndpoint) (d : ℕ) (hd : d + 2 = e.degree)
    (U : JetKernelOneStepCanonicalSelfIndex → JetKernelOneStepCanonicalSelfIndex → ℂ) :
    let N := 2 * (d + 1)
    let M := 1 + 1 + N
    (∑ j : PrintedPreparedBareUnarySector e (d + 1),
      ∑ i : PrintedPreparedContourReceivingOnePair d, U j.val i.val) =
      ∑ j : PairIndex M, ∑ i : PairIndex N, U j.val i.val := by
  intro N M
  let E : PrintedPreparedBareUnarySector e (d + 1) ≃ PairIndex M :=
    Equiv.subtypeEquivRight fun j => by
      have hM : 2 * e.degree = M := by dsimp [M, N]; omega
      rw [hM]
      have hc : 2 * (e.degree - (d + 1 + 1)) = 0 := by omega
      rw [hc]
  let H : PrintedPreparedContourReceivingOnePair d ≃ PairIndex N :=
    Equiv.subtypeEquivRight fun _ => Iff.rfl
  refine Fintype.sum_equiv E
    (fun j => ∑ i : PrintedPreparedContourReceivingOnePair d, U j.val i.val)
    (fun j => ∑ i : PairIndex N, U j.val i.val) fun j => ?_
  change (∑ i : PrintedPreparedContourReceivingOnePair d, U j.val i.val) =
    ∑ i : PairIndex N, U j.val i.val
  exact Fintype.sum_equiv H (fun i => U j.val i.val) (fun i => U j.val i.val) fun _ => rfl

private theorem printedPreparedTopOutput_unaryTerm (D : InfraredShellData)
    (a : ℝ) (j : JetKernelOneStepCanonicalSelfIndex) (e : BareEndpoint) :
    let g := (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
    (printedPreparedTopOutput D a).term (.inr (.inl (j, e))) =
      JetKernel.oneStepCanonicalSelf g j (printedPreparedBareTerm a e) := by
  rfl

/-- For the actual raw mixed contour addresses, the outgoing coefficient
is the joint two-pair sum at the original sites. The normalization of
the prepared child is handled separately by the receiving comparison. -/
theorem printedPreparedContour_mixedTwoPair_value_joint (D : InfraredShellData)
    (a w z : ℝ) (e : BareEndpoint) (d : ℕ) (hd : d + 2 = e.degree)
    (v : Fin (2 * (d + 1)) → JetLeg × Position) :
    let N := 2 * (d + 1)
    let O := printedPreparedTopOutput D a
    let g₀ := (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let g₁ := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    (∑ j : PrintedPreparedBareUnarySector e (d + 1), ∑ i : PrintedPreparedContourReceivingOnePair d,
      (JetKernel.oneStepCanonicalSelf g₁ i.val (O.term (.inr (.inl (j.val, e))))).value N
        (fun k => (v k).1) (fun k => (v k).2)) =
      ∑' u : (Fin 2 → JetLeg × Position) × (Fin 2 → JetLeg × Position),
        printedPreparedUnaryDirectedRow (m := 1) g₀ (printedPreparedBareTerm a e)
          (Fin.append u.2 v) u.1 *
        (if PrintedPreparedBareOrdered (m := 1) (Fin.append u.2 v)
          then (jetKernelOneStepCovariance (q := 1) g₁.value u.2).det else 0) := by
  intro N O g₀ s g₁
  let M := 1 + 1 + N
  let B := printedPreparedBareTerm a e
  let U (j i : JetKernelOneStepCanonicalSelfIndex) :=
    (JetKernel.oneStepCanonicalSelf g₁ i (JetKernel.oneStepCanonicalSelf g₀ j B)).value N
      (fun k => (v k).1) (fun k => (v k).2)
  have hN : 2 ≤ N := by dsimp [N]; omega
  have he : Even N := ⟨d + 1, by dsimp [N]; omega⟩
  have hVal : 1 + 1 + M = 2 * (e.degree + 1) := by dsimp [M, N]; omega
  calc
    _ = ∑ j : PrintedPreparedBareUnarySector e (d + 1),
        ∑ i : PrintedPreparedContourReceivingOnePair d, U j.val i.val := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have ht : O.term (.inr (.inl (j.val, e))) = JetKernel.oneStepCanonicalSelf g₀ j.val B :=
        printedPreparedTopOutput_unaryTerm D a j.val e
      rw [ht]
    _ = ∑ j : PairIndex M, ∑ i : PairIndex N, U j.val i.val :=
      sum_twoPair_addresses e d hd U
    _ = _ := raw_twoPair_value (N := N) hN he g₀ g₁ a e hVal v

end TiltedIsing.Impl.Reference.GMT17Printed
