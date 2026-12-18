-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareOrderedRows
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareOrderedMasks
import Mathlib.Tactic

/-! # Removing the canonical masks inside the signed unary contour test -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private abbrev UnarySelectionData (f N : ℕ) :=
  Σ S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => N),
    JetKernelOneStepColorFiber (fun _ : Fin 1 => f) (fun _ => N) S

private theorem unarySelection_datum {f N : ℕ} (c : {c // c ∈ Finset.range (f + 1)})
    (hN : f - c.val = N) (x : UnarySelectionData f N) :
    let E := Equiv.cast (congrArg (UnarySelectionData f) hN)
    JetKernelOneStepCanonicalSelfIndex.datum ⟨f, c, E.symm x⟩ =
      jetKernelOneStepDatumOfFiber (by decide : 0 < 1) _ _ x.1 x.2 := by
  subst N
  rfl

private noncomputable def unarySectorEquiv (e : BareEndpoint) (d : ℕ) (hd : d < e.degree) :
    UnarySelectionData (2 * e.degree) (2 * d + 2) ≃ PrintedPreparedBareUnarySector e d := by
  let f := 2 * e.degree
  let c : {c // c ∈ Finset.range (f + 1)} :=
    ⟨2 * (e.degree - (d + 1)), Finset.mem_range.mpr (by dsimp [f]; omega)⟩
  have hc : f - c.val = 2 * d + 2 := by dsimp [f, c]; omega
  let E := Equiv.cast (congrArg (UnarySelectionData f) hc)
  let F (x : UnarySelectionData f (2 * d + 2)) : PrintedPreparedBareUnarySector e d :=
    ⟨⟨f, c, E.symm x⟩, rfl, rfl⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro x y h
    have h' := congrArg Subtype.val h
    exact E.symm.injective (eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h').2)).2)
  · rintro ⟨⟨f', c', i⟩, hf, hx⟩
    change f' = f at hf
    subst f'
    have hcc : c' = c := Subtype.ext hx
    subst c'
    refine ⟨E i, Subtype.ext ?_⟩
    change (⟨f, c, E.symm (E i)⟩ : JetKernelOneStepCanonicalSelfIndex) = ⟨f, c, i⟩
    rw [E.symm_apply_apply]

private theorem unarySectorEquiv_datum (e : BareEndpoint) (d : ℕ) (hd : d < e.degree)
    (x : UnarySelectionData (2 * e.degree) (2 * d + 2)) :
    ((unarySectorEquiv e d hd) x).val.datum =
      jetKernelOneStepDatumOfFiber (by decide : 0 < 1) _ _ x.1 x.2 :=
  unarySelection_datum _ (by
    change 2 * e.degree - 2 * (e.degree - (d + 1)) = 2 * d + 2
    omega) x

private theorem bareMaskedRow_datum_congr {m N : ℕ}
    (d d' : JetKernelOneStepColorDatum 1) (h : d = d')
    (hc : d.pairs + d.pairs + d.external = m + m + N)
    (hc' : d'.pairs + d'.pairs + d'.external = m + m + N)
    (F : (Fin (m + m + N) → JetLeg × Position) → ℂ) (v : Fin (m + m + N) → JetLeg × Position) :
    printedPreparedBareMaskedRow d hc F v = printedPreparedBareMaskedRow d' hc' F v := by
  subst d'
  rfl

/-- The fast colours of a complete ordered tuple agree with the black
and white blocks of the determinant. -/
abbrev PrintedPreparedBareOrdered {m N : ℕ} (v : Fin (m + m + N) → JetLeg × Position) : Prop :=
  (∀ k : Fin m, (v (Fin.castAdd N (Fin.castAdd m k))).1.1.val % 2 = 0) ∧
  (∀ k : Fin m, (v (Fin.castAdd N (Fin.natAdd m k))).1.1.val % 2 ≠ 0)

/-- The actual lower-valence unary contour sector sums to a single
ordered determinant and the signed retained packet assignments. Both
finite multiplicities arise on the common tuple, with its absolute
summability supplied by the pinned product-top bound. -/
theorem printedPreparedBare_sum_lowerSector_lowForm (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ), |a| < r →
      ∀ (e : BareEndpoint) (d : ℕ), d < e.degree → ∀ (q : Probe 1 (2 * d + 2)),
      let φ := preparedParentCellProbe D q
      let m := e.degree - d
      let N := 2 * d + 2
      let f := m + m + N
      let F (π : Equiv.Perm (Fin N)) (v : Fin f → JetLeg × Position) :=
        if PrintedPreparedBareOrdered v then printedPreparedBareOrderedRow D a e φ π v else 0
      (∀ π : Equiv.Perm (Fin N), Summable (F π)) ∧
      (∑ i : PrintedPreparedBareUnarySector e d,
        ((printedPreparedTopOutput D a).term (.inr (.inl (i.val, e)))).lowForm (2 * d) φ) =
        (printedPreparedFibreFactor N * printedPreparedFibreFactor f * pairNormalization m *
          (f.choose N : ℂ) * ((m + m).choose m : ℂ)) *
          ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' v, F π v := by
  obtain ⟨r₁, hr₁, H₁⟩ := printedPreparedBare_lowForm_eq_maskedRows D
  obtain ⟨r₂, hr₂, H₂⟩ := printedPreparedBare_maskedRow_summable D
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro a ha e d hd q φ m N f F
  let S := JetKernelOneStepSelections (fun _ : Fin 1 => 2 * e.degree + 2) (fun _ => N)
  let I (s : S) := JetKernelOneStepColorFiber (fun _ : Fin 1 => 2 * e.degree) (fun _ => N) s
  let E := unarySectorEquiv e d hd
  let i (s : S) (b : I s) := E ⟨s, b⟩
  let C := printedPreparedFibreFactor N * printedPreparedFibreFactor f * pairNormalization m
  have hf : 2 * e.degree + 2 = f := by dsimp [f, m, N]; omega
  have hN : 2 ≤ N := by dsimp [N]; omega
  have he : Even (2 * e.degree + 2) := ⟨e.degree + 1, by omega⟩
  have hdeg (s : S) (b : I s) := (i s b).degrees hd
  have hc (s : S) (b : I s) : (i s b).val.datum.pairs + (i s b).val.datum.pairs +
      (i s b).val.datum.external = f := by rw [(hdeg s b).1, (hdeg s b).2]
  let M (s : S) (b : I s) (π : Equiv.Perm (Fin N)) :=
    printedPreparedBareMaskedRow (i s b).val.datum (hc s b) (printedPreparedBareOrderedRow D a e φ π)
  have htest (s : S) (b : I s) :
      ((printedPreparedTopOutput D a).term (.inr (.inl ((i s b).val, e)))).lowForm (2 * d) φ =
      C * ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' v, M s b π v :=
    H₁ a (ha.trans_le (min_le_left _ _)) e (i s b).val m (2 * d) (hdeg s b).2 (hdeg s b).1 q
  have hM (s : S) (b : I s) (π : Equiv.Perm (Fin N)) : Summable (M s b π) :=
    H₂ a (ha.trans_le (min_le_right _ _)) e (i s b).val m (2 * d) (hdeg s b).2 (hdeg s b).1 q π
  have hmask (s : S) (π : Equiv.Perm (Fin N)) (v : Fin f → JetLeg × Position) :
      (∑ b : I s, M s b π v) = ((m + m).choose m : ℂ) * F π v := by
    let db (b : I s) := jetKernelOneStepDatumOfFiber (by decide : 0 < 1)
      (fun _ => 2 * e.degree) (fun _ => N) s b
    have hdb (b : I s) : (db b).pairs + (db b).pairs + (db b).external = f := by
      have H := unarySectorEquiv_datum e d hd ⟨s, b⟩
      exact (congrArg (fun k : JetKernelOneStepColorDatum 1 => k.pairs + k.pairs + k.external) H.symm).trans
        (hc s b)
    calc
      _ = ∑ b : I s, printedPreparedBareMaskedRow (db b) (hdb b)
          (printedPreparedBareOrderedRow D a e φ π) v :=
        Finset.sum_congr rfl fun b _ => bareMaskedRow_datum_congr _ _
          (unarySectorEquiv_datum e d hd ⟨s, b⟩) _ _ _ _
      _ = if PrintedPreparedBareOrdered v then
          ((m + m).choose m : ℂ) * printedPreparedBareOrderedRow D a e φ π v else 0 := by
        have H := printedPreparedBare_sum_orderedMasks s hf hN he (fun j => (v j).1)
          (printedPreparedBareOrderedRow D a e φ π v)
        simpa only [printedPreparedBareMaskedRow, PrintedPreparedBareOrdered, db] using H
      _ = _ := by unfold F; split_ifs <;> simp
  have hcard : Fintype.card S = f.choose N := by
    unfold S
    rw [jetKernelOneStepSelections_card, Fin.prod_univ_one]
    rw [hf]
  obtain ⟨s₀⟩ := Fintype.card_pos_iff.mp (hcard ▸ Nat.choose_pos (by dsimp [f]; omega))
  have hC : ((m + m).choose m : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show m ≤ m + m by omega)).ne'
  refine ⟨fun π => ?_, ?_⟩
  · have hFinite : Summable (fun v => ∑ b : I s₀, M s₀ b π v) :=
      summable_sum fun b _ => hM s₀ b π
    refine (hFinite.mul_left (((m + m).choose m : ℂ)⁻¹)).congr fun v => ?_
    rw [hmask, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
  have hsum (s : S) :
      (∑ b : I s, ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' v, M s b π v) =
        ((m + m).choose m : ℂ) * ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' v, F π v := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun b _ => hM s b π)]
    simp_rw [hmask, tsum_mul_left]
    ring
  rw [← E.sum_comp, Fintype.sum_sigma]
  change (∑ s : S, ∑ b : I s,
    ((printedPreparedTopOutput D a).term (.inr (.inl ((i s b).val, e)))).lowForm (2 * d) φ) = _
  calc
    _ = ∑ s : S, C * (((m + m).choose m : ℂ) *
        ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' v, F π v) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      calc
        _ = ∑ b : I s, C * ∑ π : Equiv.Perm (Fin N),
            (Equiv.Perm.sign π : ℂ) * ∑' v, M s b π v :=
          Finset.sum_congr rfl fun b _ => htest s b
        _ = _ := by rw [← Finset.mul_sum, hsum]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      dsimp only [C]
      ring

/-- The retained-selection and fast-mask multiplicities cancel the
input factorial. The two remaining retained factorials are the packet
normalization and the ordered retained extraction. -/
theorem printedPreparedBare_orderedCoefficient (m N : ℕ) :
    let f := m + m + N
    printedPreparedFibreFactor N * printedPreparedFibreFactor f * pairNormalization m *
      (f.choose N : ℂ) * ((m + m).choose m : ℂ) =
        pairNormalization m / (((N.factorial : ℂ) ^ 2) * ((m.factorial : ℂ) ^ 2)) := by
  intro f
  have h₁ : (f.choose N : ℂ) * ((m + m).factorial : ℂ) * (N.factorial : ℂ) =
      (f.factorial : ℂ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial (m + m) N
  have h₂ : ((m + m).choose m : ℂ) * (m.factorial : ℂ) * (m.factorial : ℂ) =
      ((m + m).factorial : ℂ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m m
  have hN : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hf : (f.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero f
  have h : (f.choose N : ℂ) * ((m + m).choose m : ℂ) * (m.factorial : ℂ)^2 *
      (N.factorial : ℂ) = (f.factorial : ℂ) := by
    calc
      _ = (f.choose N : ℂ) *
          (((m + m).choose m : ℂ) * (m.factorial : ℂ) * (m.factorial : ℂ)) * (N.factorial : ℂ) := by
            ring
      _ = _ := by rw [h₂, h₁]
  unfold printedPreparedFibreFactor
  field_simp
  linear_combination pairNormalization m * h

/-- In the degrees above the receiving subtraction, the actual
normalized lower-valence unary contour fibre is the summed ordered
determinant row with the retained packet normalization. -/
theorem printedPreparedShellOneBareFibre_hasSum_orderedHigh (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z : ℝ), |a| < r →
      ∀ (e : BareEndpoint) (d : ℕ), d < e.degree → 2 ≤ d → ∀ (q : Probe 1 (2 * (d + 1))),
      let S := printedPreparedShellOneSeed D a z
      let τ : ShellTree 0 := ⟨0, fun _ => e⟩
      let φ := preparedParentCellProbe D q
      let m := e.degree - d
      let N := 2 * d + 2
      let F (π : Equiv.Perm (Fin N)) (v : Fin (m + m + N) → JetLeg × Position) :=
        if PrintedPreparedBareOrdered v then
          printedPreparedBareOrderedRow D a e φ π v
        else 0
      HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
        (S.term i.val).lowForm (2 * d) φ)
        (rescaleEven z d *
          (pairNormalization m / (((N.factorial : ℂ) ^ 2) * ((m.factorial : ℂ) ^ 2)) *
            ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' v, F π v)) := by
  obtain ⟨r, hr, H⟩ := printedPreparedBare_sum_lowerSector_lowForm D
  refine ⟨r, hr, ?_⟩
  intro a z ha e d hd hHigh q S τ φ m N F
  have h := printedPreparedShellOneBareFibre_hasSum_lowerHighSector D a z e d hd hHigh q
  have ht := (H a ha e d hd q).2
  rw [printedPreparedBare_orderedCoefficient] at ht
  change HasSum _ (∑ i : PrintedPreparedBareUnarySector e d, rescaleEven z d *
    ((printedPreparedTopOutput D a).term (.inr (.inl (i.val, e)))).lowForm (2 * d) φ) at h
  rw [← Finset.mul_sum, ht] at h
  exact h

end TiltedIsing.Impl.Reference.GMT17Printed
