-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchPlacementSeries
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePreparedQuarticSymbol
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementD4
import all TiltedIsing.Impl.Reference.GMT17PrintedTreeValue
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuarticCollapse
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchSector
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareSector
import Mathlib.Tactic

/-! # The four-leg subtraction under the signed shell-zero branching placement sum -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 MeasureTheory Filter
open scoped ENNReal Topology

private theorem barePrepared_quartic_pairing (D : InfraredShellData) (z : ℝ)
    (P : TreeWords) (q : Probe 1 4) :
    torusPairing q (TreeWords.symbol (P.flatMap (prepareWord z)) 1 q.color) =
      rescaleEven z 1 * (torusPairing q (P.symbol 1 q.color) -
        P.symbol 1 id 0 * localQuartic 1 1 1 q) := by
  let F := P.symbol 1 q.color
  let U := localQuarticSymbol 1 q.color
  let V (k : Fin 4 → Momentum) := P.symbol 1 id 0 * U k
  have h : torusPairing q (TreeWords.symbol (P.flatMap (prepareWord z)) 1 q.color) =
      torusPairing q (fun k => rescaleEven z 1 * (F k - V k)) := by
    unfold torusPairing
    congr 1
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun p => ?_
    change (TreeWords.symbol (P.flatMap (prepareWord z)) 1 q.color
      (torusConservingMomenta q.color p)) * _ = _
    rw [barePrepared_quarticSymbol D z P q.color p]
  rw [h, torusPairing_const_mul]
  apply congrArg (rescaleEven z 1 * ·)
  have hF : Continuous F := P.continuous_symbol 1 q.color
  have hV : Continuous V := by
    change Continuous (fun _ : Fin 4 → Momentum => P.symbol 1 id 0 * U 0)
    exact continuous_const
  have hLocal : torusPairing q V = P.symbol 1 id 0 * localQuartic 1 1 1 q :=
    torusPairing_const_mul q (P.symbol 1 id 0) U
  rw [← hLocal]
  let k := torusConservingMomenta q.color
  let W (p : FreeMomenta 3) := ∏ i, (q.packet i).density (k p i)
  let c : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ (2 * 3 : ℕ))⁻¹
  change c * (∫ p : FreeMomenta 3, (F (k p) - V (k p)) * W p) =
    c * (∫ p : FreeMomenta 3, F (k p) * W p) - c * (∫ p : FreeMomenta 3, V (k p) * W p)
  simp_rw [sub_mul]
  rw [integral_sub (integrable_torusTest_of_continuous q hF) (integrable_torusTest_of_continuous q hV),
    mul_sub]

/-- The placement-summed printed branch loses exactly its summed
four-leg zero mode times the onsite unit, tested on the same probe.
The D4 symbol-mass bound controls the zero-mode series and the
unprepared tested series simultaneously. -/
theorem printedPreparedBareBranch_preparedQuartic_hasSum (D : InfraredShellData)
    (a z : ℝ) (k : ℕ) (children : Fin (k + 2) → BareEndpoint) (q : Probe 1 4) :
    let τ : ShellTree 0 := ⟨k + 1, children⟩
    let p₀ : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    let P := τ.words a 0 p₀ 0
    HasSum (fun p : τ.Positions 0 => torusPairing q (TreeWords.symbol ((P p).flatMap (prepareWord z)) 1 q.color))
      (rescaleEven z 1 *
        (torusPairing q (fun x => ∑' p, (P p).symbol 1 q.color x) -
          (∑' p, (P p).symbol 1 id 0) * localQuartic 1 1 1 q)) := by
  intro τ p₀ P
  let countPositions : Countable (τ.Positions 0) := τ.countable_positions 0
  obtain ⟨C, _, hM⟩ := τ.symbolMass_placement_bound a 0 p₀ (fun _ => by norm_num [p₀])
    (fun i => dressingDefined_zero i.val) 1
  have hbound : Summable (fun p : τ.Positions 0 => (P p).symbolMass 1) :=
    τ.summable_symbolMass_of_placement_bound a 0 p₀ 0 1 (hM 0)
  have hzero : Summable (fun p : τ.Positions 0 => (P p).symbol 1 id 0) :=
    (hbound.of_nonneg_of_le (fun _ => norm_nonneg _) fun p =>
      norm_treeWords_symbol_le (P p) 1 id 0).of_norm
  have htest := treeWords_hasSum_torusPairing_of_symbolMass P q hbound
  refine ((htest.sub (hzero.hasSum.mul_right (localQuartic 1 1 1 q))).mul_left
    (rescaleEven z 1)).congr_fun fun p => ?_
  exact barePrepared_quartic_pairing D z (P p) q

/-- No derivative labels are introduced at a retained bare occurrence by
the raw shell-zero contraction. -/
private theorem branchColor_value_zero_of_jet
    (D : InfraredShellData) (a : ℝ) {r : ℕ} (children : Fin r → BareEndpoint)
    (A : JetKernelOneStepColorDatum r) (α : Fin A.external → JetLeg)
    (x : Fin A.external → Position) (j : Fin A.external)
    (hj : (α j).2 ≠ JetMultiIndex.zero) :
    (JetKernel.oneStepColorContraction
      ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))) r A
      (fun i => printedPreparedBareTerm a (children i))).value A.external α x = 0 := by
  classical
  let g : JetKernelOneStepPairingData chartCellFermi :=
    (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
  change (JetKernel.oneStepColorContraction g r A
    (fun i => printedPreparedBareTerm a (children i))).value A.external α x = 0
  rw [JetKernel.oneStepColorContraction_value g r A _ α x]
  unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun π₀ _ => ?_
  let π : Equiv.Perm (Fin A.external) := π₀
  change (Equiv.Perm.sign π : ℂ) * jetKernelOneStepNormalizedContraction A.family g.value
    (jetKernelOneStepMaskedInput A.family A.mask (fun i => printedPreparedBareTerm a (children i)))
    (α ∘ π) (x ∘ π) = 0
  apply mul_eq_zero_of_right
  unfold jetKernelOneStepNormalizedContraction jetKernelOneStepContraction
  apply mul_eq_zero_of_right
  let f := A.pairs + A.pairs
  let u : Fin (f + A.external) := Fin.natAdd f (π.symm j)
  let i := A.family.owner u
  let l := A.family.wordSlot u
  have hl : (A.family.words i).get l = u := A.family.get_wordSlot u
  have hz (z : Fin f → JetLeg × Position) :
      let v := jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)
      jetKernelOneStepInputProduct A.family (jetKernelOneStepMaskedInput A.family A.mask
        (fun i => printedPreparedBareTerm a (children i))) v = 0 := by
    intro v
    unfold jetKernelOneStepInputProduct
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold jetKernelOneStepMaskedInput
    split
    · apply bareTerm_value_eq_zero_of_derivative a (children i) _ _ l
      change (v ((A.family.words i).get l)).1.2 ≠ JetMultiIndex.zero
      rw [hl]
      change (Fin.append z (fun j => ((α ∘ π) j, (x ∘ π) j)) (Fin.natAdd f (π.symm j))).1.2 ≠ _
      rw [Fin.append_right]
      change (α (π (π.symm j))).2 ≠ _
      rw [Equiv.apply_symm_apply]
      exact hj
    · rfl
  exact (tsum_congr fun z => mul_eq_zero_of_left (hz z) _).trans tsum_zero

/-- Every retained derivative label vanishes on the raw four-leg
output of the original shell-zero branch. -/
theorem printedPreparedBareBranch_quartic_value_zero_of_jet
    (D : InfraredShellData) (a : ℝ) (k : ℕ) (children : Fin (k + 2) → BareEndpoint)
    (S : PrintedPreparedBareBranchSector children 1)
    (m : Fin 4 → JetMultiIndex) (hm : m ≠ fun _ => JetMultiIndex.zero) (x : Fin 4 → Position) :
    ((printedPreparedTopOutput D a).term (.inr (.inr ⟨k, S.val, children⟩))).value 4
      (fun j => (j, m j)) x = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hm
  let A := S.val
  let g := (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
  let K := JetKernel.oneStepColorContraction g (k + 2) A
    (fun i => printedPreparedBareTerm a (children i))
  let h : A.external = 4 := S.property.2
  have hcast : ∀ (n : ℕ) (e : n = 4),
      K.value n (fun l => (Fin.cast e l, m (Fin.cast e l))) (fun l => x (Fin.cast e l)) =
        K.value 4 (fun l => (l, m l)) x := by
    intro n e
    subst n
    rfl
  change ((K.smul ((k + 2).factorial : ℂ)⁻¹).value 4 (fun l => (l, m l)) x) = 0
  change ((k + 2).factorial : ℂ)⁻¹ * K.value 4 (fun l => (l, m l)) x = 0
  refine mul_eq_zero_of_right _ ?_
  rw [← hcast _ h]
  have hzero : m (Fin.cast h (Fin.cast h.symm j)) ≠ JetMultiIndex.zero := by
    simpa only [Fin.cast_cast, Fin.cast_eq_self] using hj
  exact branchColor_value_zero_of_jet D a children A _ _ (Fin.cast h.symm j) hzero

/-- Preparation keeps the branch in its complete input degree sectors
and can be performed inside the finite sum on the receiving test. -/
theorem printedPreparedShellOneBareBranchFibre_hasSum_sector
    (D : InfraredShellData) (a z : ℝ) (k : ℕ) (children : Fin (k + 2) → BareEndpoint)
    (d : ℕ) (q : Probe 1 (2 * (d + 1))) :
    let S := printedPreparedShellOneSeed D a z
    let τ : ShellTree 0 := ⟨k + 1, children⟩
    let φ := preparedParentCellProbe D q
    letI branchSectorFintype := printedPreparedBareBranchSectorFintype (by omega : 0 < k + 2) children d
    HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
      (S.term i.val).lowForm (2 * d) φ)
      (∑ A : PrintedPreparedBareBranchSector children d,
        (S.term (.inr (.inr ⟨k, A.val, children⟩))).lowForm (2 * d) φ) := by
  classical
  intro S τ φ
  let branchSectorFintype := printedPreparedBareBranchSectorFintype (by omega : 0 < k + 2) children d
  let F (i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ}) := (S.term i.val).lowForm (2 * d) φ
  let f (A : PrintedPreparedBareBranchSector children d) :
      {i : S.Ix // printedPreparedShellOneTree D a z i = τ} :=
    ⟨.inr (.inr ⟨k, A.val, children⟩), rfl⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    have h' := Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h))
    have hpair : (i.val, children) = (j.val, children) := Sigma.mk.inj_iff.mp h' |>.2.eq
    exact congrArg Prod.fst hpair
  have hz (i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ})
      (hi : i ∉ Set.range f) : F i = 0 := by
    rcases i with ⟨e | ⟨A, e⟩ | ⟨l, A, es⟩, h⟩
    · have he : 0 = k + 1 := congrArg Sigma.fst h
      omega
    · have he : 0 = k + 1 := congrArg Sigma.fst h
      omega
    · have hl : l + 1 = k + 1 := congrArg Sigma.fst h
      have hl' : l = k := by omega
      subst l
      have hc : es = children := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      subst es
      have hA : ¬ (A.degree = (fun i => 2 * (children i).degree) ∧ A.external = 2 * d + 2) :=
        fun h => hi ⟨⟨A, h⟩, rfl⟩
      let g : JetKernelOneStepPairingData chartCellFermi :=
        (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
      let K := JetKernel.oneStepColorContraction g (k + 2) A
        (fun i => printedPreparedBareTerm a (children i))
      let V := (K.smul ((k + 2).factorial : ℂ)⁻¹).normalize (1 + (z : ℂ))
      change (printedPreparedReceivingRepresentative D 1 V).lowForm (2 * d) φ = 0
      have hv : K.value (2 * d + 2) = 0 := bareBranch_value_zero_off_sector g a children d A hA
      have hv' : K.value (2 * (d + 1)) = 0 := hv
      have hV : V.value (2 * (d + 1)) = 0 := by
        funext α x
        simp only [V, JetKernel.normalize, JetKernel.smul, hv', Pi.zero_apply, mul_zero]
      have hR := receiving_value_zero_of_sector_zero D 1 V d hV
      have hR' : (printedPreparedReceivingRepresentative D 1 V).value (2 * d + 2) = 0 := hR
      simp only [JetKernel.lowForm, hR', Pi.zero_apply, zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero]
  exact (hf.hasSum_iff hz).mp (hasSum_fintype (F ∘ f))

end TiltedIsing.Impl.Reference.GMT17Printed
