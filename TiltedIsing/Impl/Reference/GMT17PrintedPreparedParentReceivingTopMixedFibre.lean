-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedDegreeMatch
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedGuarded
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedActualBranch
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildKernel
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedValences
import Mathlib.Tactic

/-! # Assemble the signed shell-one branch across its finite valence box -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem sampledChild_value_zero_above_cap
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j) (w z : ℝ)
    (t : Unit ⊕ ShellTree j) (n : ℕ) (h : 2 * branchPointValenceCap t < n)
    (α : Fin n → JetLeg) (x : Fin n → Position) :
    (printedPreparedSampledChildKernel D a j s w z t).value n α x = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    change jetAntisymmetrize
      (jetRestoreRelative chartCellFermi (printedPreparedSampledChildRelative D a j s w z t))
      (n + 1) α x = 0
    have hzero (π : Equiv.Perm (Fin (n + 1))) :
        jetRestoreRelative chartCellFermi (printedPreparedSampledChildRelative D a j s w z t)
          (n + 1) (α ∘ π) (x ∘ π) = 0 := by
      simp only [jetRestoreRelative,
        sampledChildRelative_zero_of_valence D a j s w z t n h, zero_mul, ite_self]
    simp only [jetAntisymmetrize, hzero, mul_zero, Finset.sum_const_zero]

private theorem sampledBranch_value_zero_of_valence
    {r j : ℕ} (D : InfraredShellData) (a : ℝ) (s : ShellHistory j) (w z : ℝ)
    (trees : Fin r → Unit ⊕ ShellTree j) (g : JetKernelOneStepPairingData chartCellFermi)
    (A : JetKernelOneStepColorDatum r) (i : Fin r)
    (hi : 2 * branchPointValenceCap (trees i) < A.degree i + 2)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Position) :
    (JetKernel.oneStepColorContraction g r A
      (fun i => printedPreparedSampledChildKernel D a j s w z (trees i))).value n α x = 0 := by
  let K (i : Fin r) := printedPreparedSampledChildKernel D a j s w z (trees i)
  by_cases he : n = A.external
  · subst n
    have hprod (v) : jetKernelOneStepInputProduct A.family
        (jetKernelOneStepMaskedInput A.family A.mask K) v = 0 := by
      unfold jetKernelOneStepInputProduct
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      unfold jetKernelOneStepMaskedInput
      have hn : 2 * branchPointValenceCap (trees i) < (A.family.words i).length := by
        rw [A.length]
        exact hi
      simp only [K, sampledChild_value_zero_above_cap D a j s w z (trees i) _ hn, ite_self]
    change (JetKernel.oneStepColorContraction g r A K).value A.external α x = 0
    rw [JetKernel.oneStepColorContraction_value]
    simp only [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
      jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, hprod,
      zero_mul, tsum_zero, mul_zero, Finset.sum_const_zero]
  · unfold JetKernel.oneStepColorContraction JetKernel.oneStepMaskedContraction
    simp only [JetKernel.oneStepSector]
    exact dite_eq_right he

private abbrev preparedBranchDegreeBox {r j : ℕ} (trees : Fin r → Unit ⊕ ShellTree j) :=
  ∀ i, Fin (branchPointValenceCap (trees i))

private theorem sampledBranchValue_zero_off_valenceBox
    {r d j : ℕ} (D : InfraredShellData) (a w z : ℝ) (s : ShellHistory j)
    (trees : Fin r → Unit ⊕ ShellTree j) (g : JetKernelOneStepPairingData chartCellFermi)
    (A : JetKernelOneStepColorDatum r)
    (hA : ¬ ((∀ i, A.degree i + 2 ≤ 2 * branchPointValenceCap (trees i)) ∧ A.external = 2 * d + 2))
    (α : Fin (2 * d + 2) → JetLeg) (x : Fin (2 * d + 2) → Position) :
    (JetKernel.oneStepColorContraction g r A
      (fun i => printedPreparedSampledChildKernel D a j s w z (trees i))).value
        (2 * d + 2) α x = 0 := by
  by_cases he : A.external = 2 * d + 2
  · have hn : ¬ ∀ i, A.degree i + 2 ≤ 2 * branchPointValenceCap (trees i) := fun h => hA ⟨h, he⟩
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact sampledBranch_value_zero_of_valence D a s w z trees g A i (lt_of_not_ge hi)
      (2 * d + 2) α x
  · unfold JetKernel.oneStepColorContraction JetKernel.oneStepMaskedContraction
    simp only [JetKernel.oneStepSector]
    exact dite_eq_right (Ne.symm he)

private noncomputable def preparedBranch_chartDegreeEquiv {r d j : ℕ}
    (trees : Fin r → Unit ⊕ ShellTree j) :
    (Σ k : preparedBranchDegreeBox trees, PrintedPreparedBranchSector (fun i => (k i).val) d) ≃
    {A : JetKernelOneStepColorDatum r //
      (∀ i, A.degree i + 2 ≤ 2 * branchPointValenceCap (trees i)) ∧ A.external = 2 * d + 2} := by
  let C := {A : JetKernelOneStepColorDatum r //
      (∀ i, A.degree i + 2 ≤ 2 * branchPointValenceCap (trees i)) ∧ A.external = 2 * d + 2}
  have hEven (A : JetKernelOneStepColorDatum r) (i : Fin r) :
      A.degree i = 2 * (A.degree i / 2) := by
    obtain ⟨m, hm⟩ := A.even i
    omega
  let key (A : C) : preparedBranchDegreeBox trees := fun i => ⟨A.val.degree i / 2, by
    have hc := A.property.1 i
    omega⟩
  let E (k : preparedBranchDegreeBox trees) :
      PrintedPreparedBranchSector (fun i => (k i).val) d ≃ {A : C // key A = k} := by
    refine ⟨fun A => ⟨⟨A.val, ⟨fun i => ?_, A.property.2⟩⟩, ?_⟩,
      fun A => ⟨A.val.val, ⟨?_, A.val.property.2⟩⟩, ?_, ?_⟩
    · rw [A.property.1]
      have h := (k i).isLt
      change 2 * (k i).val + 2 ≤ 2 * branchPointValenceCap (trees i)
      omega
    · funext i
      apply Fin.ext
      change A.val.degree i / 2 = (k i).val
      rw [A.property.1]
      simp
    · funext i
      have H := hEven A.val.val i
      have hkey := congrArg (fun l : preparedBranchDegreeBox trees => (l i).val) A.property
      change A.val.val.degree i / 2 = (k i).val at hkey
      change A.val.val.degree i = 2 * (k i).val
      rw [← hkey]
      exact H
    · intro A
      rfl
    · intro A
      exact Subtype.ext (Subtype.ext rfl)
  exact (Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv key)

/-- The chart datum sum groups by the finite valence box of the original
prepared trees. Coefficients outside this box vanish before contraction. -/
private theorem printedPrepared_chartTsum_eq_degreeSums {r d j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j) (w z : ℝ) (h : Hist (j + 1))
    (trees : Fin (r + 2) → Unit ⊕ ShellTree j) (q : Probe (j + 2) (2 * (d + 1))) :
    let L (i : Fin (r + 2)) := printedPreparedSampledChildKernel D a j s w z (trees i)
    let g : JetKernelOneStepPairingData chartCellFermi := (chartTwoStartUnitCandidate D).pair h
    let row (A : JetKernelOneStepColorDatum (r + 2)) :=
      ((JetKernel.oneStepColorContraction g (r + 2) A L).smul
        ((r + 2).factorial : ℂ)⁻¹).lowForm (2 * d) (preparedParentCellProbe D q)
    let boxFintype : Fintype (preparedBranchDegreeBox trees) := inferInstanceAs (Fintype (∀ i,
      Fin (branchPointValenceCap (trees i))))
    (∑' A, row A) = ∑ k : preparedBranchDegreeBox trees,
      let sectorFintype := printedPreparedBranchSectorFintype (by omega : 0 < r + 2)
        (fun i => (k i).val) d
      ∑ A : PrintedPreparedBranchSector (fun i => (k i).val) d, row A.val := by
  classical
  intro L g row boxFintype
  let K := preparedBranchDegreeBox trees
  let X (k : K) := PrintedPreparedBranchSector (fun i => (k i).val) d
  let (k : K) : Fintype (X k) := printedPreparedBranchSectorFintype (by omega : 0 < r + 2)
    (fun i => (k i).val) d
  let C := {A : JetKernelOneStepColorDatum (r + 2) //
    (∀ i, A.degree i + 2 ≤ 2 * branchPointValenceCap (trees i)) ∧ A.external = 2 * d + 2}
  let E : (Σ k : K, X k) ≃ C := preparedBranch_chartDegreeEquiv trees
  have hz (A : JetKernelOneStepColorDatum (r + 2)) (hA : ¬
      ((∀ i, A.degree i + 2 ≤ 2 * branchPointValenceCap (trees i)) ∧ A.external = 2 * d + 2)) :
      row A = 0 := by
    have hv := sampledBranchValue_zero_off_valenceBox D a w z s trees g A hA
    unfold row JetKernel.lowForm
    simp only [JetKernel.smul, L, hv, mul_zero, zero_mul, tsum_zero, Finset.sum_const_zero]
  have hsubset : Function.support row ⊆ {A | (∀ i,
      A.degree i + 2 ≤ 2 * branchPointValenceCap (trees i)) ∧ A.external = 2 * d + 2} := by
    intro A hA
    by_contra H
    exact hA (hz A H)
  calc
    _ = ∑' A : C, row A.val := (tsum_subtype_eq_of_support_subset hsubset).symm
    _ = ∑' A : Σ k : K, X k, row (E A).val := (E.tsum_eq (fun A : C => row A.val)).symm
    _ = _ := by
      rw [tsum_fintype, Fintype.sum_sigma]
      rfl

private theorem planeSlot_cast_snd_eq {r : ℕ} {degree degree' : Fin r → ℕ}
    (h : degree = degree') {E : Type*} (f : PlaneSlot degree → E)
    (i : Fin r) (k : Fin (2 * (degree' i + 1))) :
    (h ▸ f) ⟨i, k⟩ = f ⟨i, Fin.cast (congrArg (fun n => 2 * (n i + 1)) h.symm) k⟩ := by
  subst degree'
  rfl

private theorem printedPointForestRow_sector_repack {r d j l : ℕ}
    (D : InfraredShellData) (a w z : ℝ) (s : ShellHistory j)
    (trees : Fin (r + 2) → Unit ⊕ ShellTree j) (degree : Fin (r + 2) → ℕ)
    (p : ∀ i, PrintedPreparedChildSector a j s w z (trees i) (2 * degree i + 1))
    (q : Probe l (2 * (d + 1))) (c : ℂ) (x : Fin (r + 2) → Position) :
    let deg (i : Fin (r + 2)) := branchPointDegree (p i).val
    let leg (u : PlaneSlot deg) := branchPointLeg (p u.1).val u.2
    let leg' (u : PlaneSlot degree) := branchPointLeg (p u.1).val (Fin.cast (p u.1).property.symm u.2)
    printedPreparedPointForestRowOn (j := j + 1) D (z : ℂ) deg (fun i => (leg i).2) (fun i => (leg i).1) q c x =
      printedPreparedPointForestRowOn (j := j + 1) D (z : ℂ) degree (fun i => (leg' i).2) (fun i => (leg' i).1) q c x := by
  intro deg leg leg'
  have hD : deg = degree := by
    funext i
    have h := (p i).property
    change branchPointDegree (p i).val = degree i
    omega
  have H := printedPreparedPointForestRowOn_cast_degree (j := j + 1) D (z : ℂ) hD
    (fun i => (leg i).2) (fun i => (leg i).1) q c x
  have hm : (hD ▸ fun i => (leg i).2) = fun i => (leg' i).2 := by
    funext i
    rcases i with ⟨i, j⟩
    rw [planeSlot_cast_snd_eq]
  have ho : (hD ▸ fun i => (leg i).1) = fun i => (leg' i).1 := by
    funext i
    rcases i with ⟨i, j⟩
    rw [planeSlot_cast_snd_eq]
  rw [hm, ho] at H
  exact H.symm

/-- The printed point sum groups over the same finite valence box as the
chart. This rearrangement uses the signed D4 point majorant on the
original physical placements. -/
private theorem printedPrepared_evenBranchSum_eq_degreeSums_of_packet_le {r d j l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (trees : Fin (r + 2) → Unit ⊕ ShellTree j) (hjl : j + 1 ≤ l) (q : Probe l (2 * (d + 1))) :
    let _boxFintype : Fintype (preparedBranchDegreeBox trees) := inferInstanceAs
      (Fintype (∀ i, Fin (branchPointValenceCap (trees i))))
    printedPreparedEvenBranchSumOn D a s w z trees q =
      ∑ k : preparedBranchDegreeBox trees,
        printedPreparedDegreePointSumOn D a s w z trees (fun i => (k i).val) q := by
  classical
  intro _boxFintype
  let K := preparedBranchDegreeBox trees
  let P (i : Fin (r + 2)) := PrintedPreparedBranchPoint a j s w z (trees i)
  let V := Fin (r + 2) → Position
  let X := (∀ i, P i) × V
  let degree (p : ∀ i, P i) (i : Fin (r + 2)) := branchPointDegree (p i)
  let F (p : ∀ i, P i) (u : PlaneSlot (degree p)) := branchPointLeg (p u.1) u.2
  let C (p : ∀ i, P i) := (((r + 2).factorial : ℂ)⁻¹) * ∏ i, (p i).2.coefficient
  let row (p : ∀ i, P i) (x : V) :=
    printedPreparedPointForestRowOn (j := j + 1) D (z : ℂ) (degree p) (fun u => (F p u).2) (fun u => (F p u).1) q (C p) x
  let fresh := Finset.univ.filter (fun i : Fin (r + 2) => (trees i).isLeft)
  let ev (x : V) (i : Fin (r + 2)) := if i ∈ fresh then chartCellDisplacement (x i) else x i
  let W := (2 : ℂ) ^ fresh.card
  let term (u : X) := W * row u.1 (ev u.2)
  let key (u : X) : K := fun i => ⟨degree u.1 i, branchPoint_lt_valenceCap (u.1 i)⟩
  let A (k : K) := {u : X // key u = k}
  let B (k : K) := ∀ i, PrintedPreparedChildSector a j s w z (trees i) (2 * (k i).val + 1) × Position
  have hd (k : K) (u : A k) : degree u.val.1 = fun i => (k i).val :=
    congrArg (fun k : K => fun i => (k i).val) u.property
  let E (k : K) : A k ≃ B k := by
    refine ⟨fun u i => (⟨u.val.1 i, ?_⟩, u.val.2 i),
      fun p => ⟨(fun i => (p i).1.val, fun i => (p i).2), ?_⟩, ?_, ?_⟩
    · have H := congrFun (hd k u) i
      change branchPointDegree (u.val.1 i) = (k i).val at H
      rw [H, Nat.mul_add, Nat.mul_one]
    · funext i
      apply Fin.ext
      have H := (p i).1.property
      change branchPointDegree (p i).1.val = (k i).val
      omega
    · intro u
      exact Subtype.ext rfl
    · intro p
      rfl
  have hp : Summable (fun p : ∀ i, P i => ‖C p‖) := by
    simp only [C, norm_mul, norm_prod]
    exact (printedPreparedBranch_pointCoefficient_summable a j s
      hZ hD w z trees).mul_left _
  have hrow : Summable (fun u : X => ‖row u.1 u.2‖) :=
    printedPreparedPointForest_summable_of_valenceCap_of_packet_le D (Nat.succ_pos j) (z : ℂ) hz
      degree (fun i => branchPointValenceCap (trees i)) (fun p i => branchPoint_lt_valenceCap (p i))
      (fun p u => (F p u).2) (fun p u => (F p u).1) hjl q C hp
  have hi : Function.Injective ev := by
    intro x y H
    funext i
    by_cases h : i ∈ fresh
    · exact chartCellDisplacement_injective (by simpa only [ev, ite_eq_left h] using congrFun H i)
    · simpa only [ev, ite_eq_right h] using congrFun H i
  have hs : Summable term :=
    ((hrow.of_norm.comp_injective (Function.Injective.prodMap (fun _ _ h => h) hi)).mul_left W)
  let e := Equiv.sigmaFiberEquiv key
  have hsig : Summable (fun p : Σ k : K, A k => term (e p)) :=
    hs.comp_injective e.injective
  have hw : (∏ i : Fin (r + 2), if (trees i).isLeft then (2 : ℂ) else 1) = W := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hsum (k : K) :
      (∑' u : A k, term u.val) =
        printedPreparedDegreePointSumOn D a s w z trees (fun i => (k i).val) q := by
    rw [← (E k).symm.tsum_eq (fun u : A k => term u.val)]
    unfold printedPreparedDegreePointSumOn
    apply tsum_congr
    intro p
    let u := (E k).symm p
    have hu : u.val = (fun i => (p i).1.val, fun i => (p i).2) := rfl
    let x (i : Fin (r + 2)) := if (trees i).isLeft then chartCellDisplacement (p i).2 else (p i).2
    have hx : ev (fun i => (p i).2) = x := by
      funext i
      simp only [ev, fresh, Finset.mem_filter, Finset.mem_univ, true_and, x]
    change term u.val = _
    rw [hu, hw]
    change W * row (fun i => (p i).1.val) (ev (fun i => (p i).2)) = _
    rw [hx]
    apply congrArg (W * ·)
    exact printedPointForestRow_sector_repack D a w z s trees
      (fun i => (k i).val) (fun i => (p i).1) q (C (fun i => (p i).1.val)) x
  calc
    _ = ∑' u : X, term u := tsum_mul_left.symm
    _ = ∑' p : Σ k : K, A k, term (e p) := (e.tsum_eq term).symm
    _ = ∑ k : K, ∑' u : A k, term u.val := by
      rw [hsig.tsum_sigma, tsum_fintype]
      rfl
    _ = _ := Finset.sum_congr rfl fun k _ => hsum k

/-- The printed point sum groups over the same finite valence box as the
chart. This rearrangement uses the signed D4 point majorant on the
original physical placements. -/
private theorem printedPrepared_evenBranchSum_eq_degreeSums {r d j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (trees : Fin (r + 2) → Unit ⊕ ShellTree j) (q : Probe (j + 2) (2 * (d + 1))) :
    let _boxFintype : Fintype (preparedBranchDegreeBox trees) := inferInstanceAs
      (Fintype (∀ i, Fin (branchPointValenceCap (trees i))))
    printedPreparedEvenBranchSum D a s w z trees q =
      ∑ k : preparedBranchDegreeBox trees,
        printedPreparedDegreePointSum D a s w z trees (fun i => (k i).val) q :=
  printedPrepared_evenBranchSum_eq_degreeSums_of_packet_le D a s hZ hD w z hz trees (Nat.le_succ _) q

/-- The actual colour sum equals the complete original printed fibre
once the incoming children have their full signed coefficients. The
finite valence box and the fixed-tree majorant are inherited from the
same prepared placements. -/
theorem printedPrepared_branchColorSum_eq_printed_of_coefficients {r d j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (trees : Fin (r + 2) → Unit ⊕ ShellTree j) (q : Probe (j + 2) (2 * (d + 1)))
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
      (preparedParentCellFiniteHistory s)) Q.κ Q.s c₁ cΓ) (hκ : Q.κ = 0)
    (hFull : ∀ i, PrintedPreparedSampledChildFullCoefficient D a j (s ∘ Fin.castSucc)
      (s (Fin.last (j + 1))).1 (s (Fin.last (j + 1))).2 (trees i)) :
    let past := s ∘ Fin.castSucc
    let here := s (Fin.last (j + 1))
    let L (i : Fin (r + 2)) := printedPreparedSampledChildKernel D a j past here.1 here.2 (trees i)
    let g : JetKernelOneStepPairingData chartCellFermi :=
      (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    (∑' A : JetKernelOneStepColorDatum (r + 2),
      ((JetKernel.oneStepColorContraction g (r + 2) A L).smul
        ((r + 2).factorial : ℂ)⁻¹).lowForm (2 * d) (preparedParentCellProbe D q)) =
      printedPreparedFibreFactor (2 * (d + 1)) *
        preparedParentSampledForestFibre D a j s d q (.inr (.inr ⟨r, trees⟩)) := by
  intro past here L g
  let h := preparedParentCellFiniteHistory s
  have hz' : ‖KernelChart.z h‖ < 1 := hz
  have hpZ (i : Fin (j + 1)) : 1 + (past i).2 ≠ 0 := hZ i.castSucc
  have hpD (i : Fin (j + 1)) : dressingDefined i.val (past i).2 := hD i.castSucc
  rw [show (∑' A : JetKernelOneStepColorDatum (r + 2),
    ((JetKernel.oneStepColorContraction g (r + 2) A L).smul
      ((r + 2).factorial : ℂ)⁻¹).lowForm (2 * d) (preparedParentCellProbe D q)) = _ from
    printedPrepared_chartTsum_eq_degreeSums D a past here.1 here.2 h trees q,
    printedPreparedBranch_sampledFibre_eq_evenStarts D a s hZ hD hz trees q]
  change _ = printedPreparedFibreFactor (2 * (d + 1)) *
    printedPreparedEvenBranchSum D a past here.1 here.2 trees q
  rw [printedPrepared_evenBranchSum_eq_degreeSums D a past hpZ hpD here.1 here.2 hz trees q,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ =>
    printedPrepared_degreeLowForms_eq_printedPoints_of_coefficients D a past hpZ hpD
      here.1 here.2 h hz' rfl Q S hκ trees hFull (fun i => (k i).val) q

private theorem printedPreparedShellOne_guardedBranchSums {r d : ℕ}
    (D : InfraredShellData) (a w z : ℝ) (hz : |z| ≤ 1 / 96)
    (trees : Fin (r + 2) → Unit ⊕ ShellTree 0) (q : Probe 2 (2 * (d + 1))) :
    let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let L (i : Fin (r + 2)) := printedPreparedSampledChildKernel D a 0 past w z (trees i)
    let g : JetKernelOneStepPairingData chartCellFermi :=
      (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    (∑' A : JetKernelOneStepColorDatum (r + 2),
      ((JetKernel.oneStepColorContraction g (r + 2) A L).smul
        ((r + 2).factorial : ℂ)⁻¹).lowForm (2 * d) (preparedParentCellProbe D q)) =
      printedPreparedFibreFactor (2 * (d + 1)) *
        preparedParentSampledForestFibre D a 0 s d q (.inr (.inr ⟨r, trees⟩)) := by
  intro past s L g
  let h := preparedParentCellFiniteHistory s
  have hz' : ‖(z : ℂ)‖ ≤ 1 / 96 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hz
  have hz₁ : ‖KernelChart.z h‖ < 1 := hz'.trans_lt (by norm_num)
  have hzh : KernelChart.z h = z := rfl
  have hZ : ∀ i : Fin 2, 1 + (s i).2 ≠ 0 := by
    intro i
    fin_cases i
    · norm_num [s]
    · change 1 + z ≠ 0
      linarith [(abs_le.mp hz).1]
  have hD : ∀ i : Fin 2, dressingDefined i.val (s i).2 := by
    intro i
    fin_cases i
    · simp [s, dressingDefined]
    · intro p _ hz₀
      change 1 + z * cutoffLift 1 p = 0 at hz₀
      have hc : 1 + (z : ℂ) * (cutoffLift 1 p : ℂ) = 0 := by exact_mod_cast hz₀
      have h := chartDressing_norm_lower (hz'.trans (by norm_num : (1 / 96 : ℝ) ≤ 1 / 2)) 1 p
      rw [hc, norm_zero] at h
      norm_num at h
  have hpast : s ∘ Fin.castSucc = past := by
    funext i
    fin_cases i
    rfl
  obtain ⟨c₁, cΓ, cap, _, _, hcap, Hshell⟩ := printedPreparedPositiveShellControl D
  let W (i : ℕ) := if i = 0 then bareCoordinate a else w
  let Z (i : ℕ) := if i = 0 then 0 else z
  have hzB (i : ℕ) : |Z i| ≤ 1 / 96 := by
    by_cases hi : i = 0
    · simp [Z, hi]
    · simpa only [Z, ite_eq_right hi] using hz
  have hH : (fun i : Fin 2 => (W i.val, Z i.val)) = s := by
    funext i
    fin_cases i <;> simp [W, Z, s]
  obtain ⟨S⟩ := Hshell 0 le_rfl hcap.le W Z hzB 0
  let Q : JetKernelTreeNormParameters :=
    ⟨0, 1, infraredScale D 1, zero_lt_one, div_pos D.dStar.property (by positivity)⟩
  have hS : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ := by
    rw [hH, zero_mul] at S
    exact S
  have hFull (i : Fin (r + 2)) :
      PrintedPreparedSampledChildFullCoefficient D a 0 (s ∘ Fin.castSucc) w z (trees i) := by
    rw [hpast]
    exact printedPreparedSampledTopChild_fullCoefficient D a w z (trees i)
  exact printedPrepared_branchColorSum_eq_printed_of_coefficients D a s hZ hD hz₁ trees q
    Q hS rfl hFull

/-- At the first positive shell, every ordered mixed branching tag has
the full printed signed output on the common slow packets. This includes
the independent prescribed first quartic and the outgoing low-form
factorial at all positive even degrees. -/
theorem printedPreparedShellOne_mixedBranch_hasSum_printed (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |w| < r → |z| ≤ 1 / 96 →
      ∀ {k : ℕ} (trees : Fin (k + 2) → Unit ⊕ ShellTree 0) (d : ℕ)
        (q : Probe 2 (2 * (d + 1))),
      let R := printedPreparedShellOneSeed D a z
      let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
      let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
      let O := (R.insert (preparedParentPrintedQuarticKernel D 1 (w : ℂ))).contract g
      HasSum (fun v : {v : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) v =
          .inr (.inr ⟨k, trees⟩)} =>
        (O.term v.val).lowForm (2 * d) (preparedParentCellProbe D q))
        (printedPreparedFibreFactor (2 * (d + 1)) *
          preparedParentSampledForestFibre D a 0 s d q (.inr (.inr ⟨k, trees⟩))) := by
  obtain ⟨r, hr, H⟩ := printedPreparedShellOne_mixedBranch_hasSum D
  refine ⟨r, hr, ?_⟩
  intro a w z ha hw hz k trees d q R s g O
  exact (printedPreparedShellOne_guardedBranchSums D a w z hz trees q) ▸ H a w z ha hw hz trees d q

end TiltedIsing.Impl.Reference.GMT17Printed
