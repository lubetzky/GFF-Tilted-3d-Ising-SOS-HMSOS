-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairMasks
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairJoint
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairCoefficient
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairTopSupport
import Mathlib.Tactic

/-! # Nested chart coefficients at arbitrary fast valences -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The chart's unary addresses with the given incoming degree minus
two and the given retained degree. -/
abbrev PrintedPreparedUnaryValences (f N : ℕ) :=
  {i : JetKernelOneStepCanonicalSelfIndex // i.1 = f ∧ i.2.1.val = f - N}

/-- Reindex the unary masks at the chosen pair of valences. -/
noncomputable def printedPreparedUnaryValences_maskEquiv (f N : ℕ) :
    (Σ S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - (f - N)),
      JetKernelOneStepColorFiber (fun _ : Fin 1 => f) (fun _ => f - (f - N)) S) ≃
      PrintedPreparedUnaryValences f N := by
  let c : {c // c ∈ Finset.range (f + 1)} :=
    ⟨f - N, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le f N))⟩
  let A := Σ S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val),
    JetKernelOneStepColorFiber (fun _ : Fin 1 => f) (fun _ => f - c.val) S
  let F (u : A) : PrintedPreparedUnaryValences f N := ⟨⟨f, c, u⟩, rfl, rfl⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro x y h
    exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq
      (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2)).2
  · rintro ⟨⟨n, k, u⟩, hn, hk⟩
    change n = f at hn
    subst n
    have he : k = c := Subtype.ext hk
    subst k
    exact ⟨u, rfl⟩

noncomputable instance printedPreparedUnaryValencesFintype (f N : ℕ) :
    Fintype (PrintedPreparedUnaryValences f N) :=
  Fintype.ofEquiv _ (printedPreparedUnaryValences_maskEquiv f N)

private theorem unaryValences_sum_eq_fiber (f N : ℕ) (hN : N ≤ f)
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    (v : Fin N → JetLeg × Position) :
    (∑ i : PrintedPreparedUnaryValences f N,
      (JetKernel.oneStepCanonicalSelf g i.val K).value N (fun j => (v j).1) (fun j => (v j).2)) =
      ∑ S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => N),
        ∑ b : JetKernelOneStepColorFiber (fun _ : Fin 1 => f) (fun _ => N) S,
        (JetKernel.oneStepColorContraction g 1 (jetKernelOneStepDatumOfFiber
          (by decide) _ _ S b) (fun _ => K)).value N (fun j => (v j).1) (fun j => (v j).2) := by
  classical
  let F (N' : ℕ) :=
    Σ S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => N'),
      JetKernelOneStepColorFiber (fun _ : Fin 1 => f) (fun _ => N') S
  have h : N = f - (f - N) := by omega
  let E : F N ≃ F (f - (f - N)) := Equiv.cast (congrArg F h)
  let H := E.trans (printedPreparedUnaryValences_maskEquiv f N)
  let D (n : ℕ) (b : F n) := jetKernelOneStepDatumOfFiber
    (by decide : 0 < 1) (fun _ => f) (fun _ => n) b.1 b.2
  let G (u : F N) := (JetKernel.oneStepColorContraction g 1 (D N u) (fun _ => K)).value N
    (fun j => (v j).1) (fun j => (v j).2)
  calc
    _ = ∑ u : F N, G u := by
      symm
      refine Fintype.sum_equiv H _ _ fun u => ?_
      have hD (n k : ℕ) (e : n = k) (b : F n) :
          D k (Equiv.cast (congrArg F e) b) = D n b := by subst k; rfl
      have he : (H u).val.datum = D N u := by
        change D (f - (f - N)) (E u) = D N u
        exact hD _ _ h u
      change (JetKernel.oneStepColorContraction g 1 (D N u) (fun _ => K)).value N _ _ =
        (JetKernel.oneStepColorContraction g 1 (H u).val.datum (fun _ => K)).value N _ _
      rw [he]
    _ = _ := Fintype.sum_sigma G

/-- Sum the actual unary chart addresses with prescribed valences,
retaining the determinant with its two fast ordering factorials. -/
theorem printedPreparedUnaryValences_sum_value {p N : ℕ} (hp : 0 < p)
    (hN : 2 ≤ N) (he : Even N)
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    (v : Fin N → JetLeg × Position)
    (hK : ∀ (j : Fin (p + p + N)) (x : Position), {u : Fin (p + p + N) → JetLeg × Position |
      (u j).2 = x ∧ K.value _ (fun l => (u l).1) (fun l => (u l).2) ≠ 0}.Finite) :
    let f := p + p + N - 2
    (∑ i : PrintedPreparedUnaryValences f N, (JetKernel.oneStepCanonicalSelf g i.val K).value N
      (fun j => (v j).1) (fun j => (v j).2)) =
      (pairNormalization p / (p.factorial : ℂ)^2) *
        ∑' z, printedPreparedUnaryDirectedRow (m := p) g K v z := by
  intro f
  have hf : f + 2 = p + p + N := by dsimp only [f]; omega
  have hEven : Even (f + 2) := hf.symm ▸ (show Even (p + p) from ⟨p, rfl⟩).add he
  change (∑ i : PrintedPreparedUnaryValences f N, (JetKernel.oneStepCanonicalSelf g i.val K).value N
    (fun j => (v j).1) (fun j => (v j).2)) = _
  rw [unaryValences_sum_eq_fiber f N (by dsimp only [f]; omega)]
  exact printedPreparedUnary_sum_masks_value hf hN hEven g K v hK

/-- A finite pinned input support remains finite at each retained slot
after contraction on an address with the stated valences. -/
theorem printedPreparedUnaryValences_finite_fixedSlot {p N : ℕ} (hp : 0 < p)
    (hN : 2 ≤ N) (g : JetKernelOneStepPairingData chartCellFermi)
    (i : PrintedPreparedUnaryValences (p + p + N - 2) N) (K : JetKernel chartCellFermi)
    (hK : ∀ (j : Fin (p + p + N)) (x : Position), {u : Fin (p + p + N) → JetLeg × Position |
      (u j).2 = x ∧ K.value _ (fun l => (u l).1) (fun l => (u l).2) ≠ 0}.Finite) :
    let W := JetKernel.oneStepCanonicalSelf g i.val K
    ∀ (j : Fin N) (x : Position), {u : Fin N → JetLeg × Position |
      (u j).2 = x ∧ W.value N (fun l => (u l).1) (fun l => (u l).2) ≠ 0}.Finite := by
  intro W
  let t := i.val
  have hExt : t.datum.external = N := by
    have he := t.datum.external_eq
    rw [Fin.sum_univ_one] at he
    change t.datum.external = t.1 - t.2.1.val at he
    have hf : t.1 = p + p + N - 2 := i.property.1
    have hc : t.2.1.val = p + p + N - 2 - N := i.property.2
    omega
  have ht : t.datum.pairs + t.datum.pairs + t.datum.external = p + p + N := by
    rw [← t.datum.total_degree, Fin.sum_univ_one]
    change t.1 + 2 = p + p + N
    rw [i.property.1]
    omega
  let P (n : ℕ) (V : JetKernel chartCellFermi) :=
    ∀ (j : Fin n) (x : Position), {u : Fin n → JetLeg × Position |
      (u j).2 = x ∧ V.value n (fun l => (u l).1) (fun l => (u l).2) ≠ 0}.Finite
  have hIn : P (t.datum.pairs + t.datum.pairs + t.datum.external) K := ht.symm ▸ hK
  have hOut : P t.datum.external W := fun j x =>
    printedPreparedUnary_finite_fixedSlot g t K hIn j x
  exact hExt ▸ hOut

/-- Summing both raw chart sectors at a fixed final tuple keeps the two
large determinants inside the joint sum. The pinned bare coefficient
supplies summability of this joint sum for arbitrary positive fast valences. -/
theorem printedPreparedContour_nestedFast_value_joint {p q N : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hN : 2 ≤ N) (he : Even N)
    (g₀ g₁ : JetKernelOneStepPairingData chartCellFermi) (a : ℝ) (e : BareEndpoint)
    (hVal : p + p + (q + q + N) = 2 * (e.degree + 1)) (v : Fin N → JetLeg × Position) :
    let M := q + q + N
    let B := printedPreparedBareTerm a e
    let K (j : PrintedPreparedUnaryValences (p + p + M - 2) M) :=
      JetKernel.oneStepCanonicalSelf g₀ j.val B
    let r (z : Fin (q + q) → JetLeg × Position) :=
      if PrintedPreparedBareOrdered (m := q) (Fin.append z v)
      then (jetKernelOneStepCovariance g₁.value z).det else 0
    let c₀ := pairNormalization p / (p.factorial : ℂ)^2
    let c₁ := pairNormalization q / (q.factorial : ℂ)^2
    (∑ j : PrintedPreparedUnaryValences (p + p + M - 2) M,
      ∑ i : PrintedPreparedUnaryValences (M - 2) N,
        (JetKernel.oneStepCanonicalSelf g₁ i.val (K j)).value N
          (fun k => (v k).1) (fun k => (v k).2)) =
      c₁ * c₀ * ∑' u : (Fin (p + p) → JetLeg × Position) × (Fin (q + q) → JetLeg × Position),
        printedPreparedUnaryDirectedRow (m := p) g₀ B (Fin.append u.2 v) u.1 * r u.2 := by
  classical
  intro M B K r c₀ c₁
  let J := PrintedPreparedUnaryValences (p + p + M - 2) M
  let I := PrintedPreparedUnaryValences (M - 2) N
  let A (j : J) (z : Fin (q + q) → JetLeg × Position) :=
    printedPreparedUnaryDirectedRow (m := q) g₁ (K j) v z
  let F (u : (Fin (p + p) → JetLeg × Position) × (Fin (q + q) → JetLeg × Position)) :=
    printedPreparedUnaryDirectedRow (m := p) g₀ B (Fin.append u.2 v) u.1 * r u.2
  have hM : 2 ≤ M := by dsimp only [M]; omega
  have hEven : Even M := (show Even (q + q) from ⟨q, rfl⟩).add he
  have hB : ∀ (j : Fin (p + p + M)) (x : Position), {u : Fin (p + p + M) → JetLeg × Position |
      (u j).2 = x ∧ B.value _ (fun l => (u l).1) (fun l => (u l).2) ≠ 0}.Finite :=
    printedPreparedBareTerm_finite_fixedSlot_at a e (p + p + M) hVal
  have hK := fun j : J => printedPreparedUnaryValences_finite_fixedSlot hp hM g₀ j B hB
  have hA (j : J) : Summable (A j) :=
    unaryFixedSiteRow_withMask_summable g₁ (K j) ⟨0, by omega⟩ v (hK j)
      (fun z => PrintedPreparedBareOrdered (m := q) (Fin.append z v))
  have hJ (z : Fin (q + q) → JetLeg × Position) :
      (∑ j : J, A j z) = c₀ * ∑' y, F (y, z) := by
    let w : Fin M → JetLeg × Position := Fin.append z v
    have hTop := printedPreparedUnaryValences_sum_value hp hM hEven g₀ B w hB
    have hMul (j : J) : A j z =
        (K j).value M (fun l => (w l).1) (fun l => (w l).2) * r z := by
      let c := (K j).value M (fun l => (w l).1) (fun l => (w l).2)
      let b := (jetKernelOneStepCovariance (q := q) g₁.value z).det
      change (if PrintedPreparedBareOrdered (m := q) w then c * b else 0) =
        c * (if PrintedPreparedBareOrdered (m := q) w then b else 0)
      split_ifs <;> first | rfl | exact (mul_zero _).symm
    simp_rw [hMul]
    rw [← Finset.sum_mul, hTop, mul_assoc, ← tsum_mul_right]
  have hF : Summable F := by
    have HH := printedPreparedBareNested_summable a e (by omega :
      p + p + (q + q + N) = 2 * (e.degree + 1))
      (Equiv.refl (Fin M)) (Equiv.refl (Fin N)) ⟨0, by omega⟩ v
      (fun u =>
        let w : Fin M → JetLeg × Position := Fin.append u.2 v
        let W : Fin (p + p + M) → JetLeg × Position := Fin.append u.1 w
        (if PrintedPreparedBareOrdered (m := p) W
          then (jetKernelOneStepCovariance g₀.value u.1).det else 0) * r u.2)
    refine HH.congr fun u => ?_
    let w : Fin M → JetLeg × Position := Fin.append u.2 v
    let W : Fin (p + p + M) → JetLeg × Position := Fin.append u.1 w
    let c := B.value (p + p + M) (fun l => (W l).1) (fun l => (W l).2)
    let b := (jetKernelOneStepCovariance (q := p) g₀.value u.1).det
    change c * ((if PrintedPreparedBareOrdered (m := p) W then b else 0) * r u.2) =
      (if PrintedPreparedBareOrdered (m := p) W then c * b else 0) * r u.2
    split_ifs <;> simp only [mul_assoc, mul_zero, zero_mul]
  change (∑ j : J, ∑ i : I, (JetKernel.oneStepCanonicalSelf g₁ i.val (K j)).value N
    (fun k => (v k).1) (fun k => (v k).2)) = c₁ * c₀ * ∑' u, F u
  have hRows :
      (∑ j : J, ∑ i : I, (JetKernel.oneStepCanonicalSelf g₁ i.val (K j)).value N
        (fun k => (v k).1) (fun k => (v k).2)) =
        ∑ j : J, c₁ * ∑' z, A j z :=
    Finset.sum_congr rfl fun j _ => printedPreparedUnaryValences_sum_value hq hN he g₁ (K j) v (hK j)
  rw [hRows, ← Finset.mul_sum, ← Summable.tsum_finsetSum (fun j _ => hA j)]
  simp_rw [hJ]
  rw [tsum_mul_left, mul_assoc]
  apply congrArg (c₁ * ·)
  apply congrArg (c₀ * ·)
  have hf := hF.prod_symm
  exact (hf.tsum_prod' hf.prod_factor).symm.trans ((Equiv.prodComm _ _).tsum_eq F)

end TiltedIsing.Impl.Reference.GMT17Printed
