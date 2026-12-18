-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedConservingTreeTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchQuadraticSeries
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePreparedHigh
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTreeQuartic
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedMomentum
import Mathlib.Tactic

/-! # Conserving symbol tests through inherited preparation -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native Filter
open scoped Topology

/-- D4's bounds also control the symbol of a prepared or reflected
family at its fixed anchor, with the same placement weight. -/
theorem PlacedWordControl.summable_symbolMass {ι : Type} {w : ι → ℝ}
    {P : Position → ι → TreeWords} {N : ℕ} (h : PlacedWordControl w P N)
    (hw : Summable fun i => (w i ^ 4)⁻¹) (x : Position) (d : ℕ) :
    Summable (fun i => (P x i).symbolMass d) := by
  obtain ⟨K, hK, hF⟩ := h.fields
  let n := 2 * (d + 1)
  obtain ⟨C, _, hC⟩ := h.moments (n + 4)
  apply (hw.mul_left (((n.factorial : ℝ) * K ^ n) * C)).of_nonneg_of_le
  · exact fun i => TreeWords.symbolMass_nonneg (P x i) d
  · intro i
    have hp : 0 < w i := zero_lt_one.trans_le (h.weight_ge_one i)
    refine (TreeWords.symbolMass_le_weightMass_of_field_bound (P x i) d (K * w i)
      (mul_nonneg (zero_le_one.trans hK) hp.le) (fun M hM v => (hF x i M hM v).2)).trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hp 4)]
    calc
      _ = ((n.factorial : ℝ) * K ^ n) * ((P x i).weightMass * w i ^ (n + 4)) := by
        change (P x i).weightMass * ((n.factorial : ℝ) * (K * w i) ^ n) * w i ^ 4 = _
        rw [mul_pow, pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC x i) (by positivity)

private theorem diagonalSineJet_tsum {ι : Type*} {u : ι → ℝ} (hu : Summable u)
    (f : ι → Momentum → ℂ) (hd : ∀ i p,
      DifferentiableAt ℝ (f i) p ∧ ‖fderiv ℝ (f i) p‖ ≤ u i)
    (hzero : Summable fun i => f i 0) (p : Momentum) :
    Summable (fun i => printedQuadraticSineJet (f i) p) ∧
      printedQuadraticSineJet (fun q => ∑' i, f i q) p =
        ∑' i, printedQuadraticSineJet (f i) p := by
  let F (q : Momentum) := ∑' i, f i q
  have ha (p : Momentum) : HasFDerivAt F (∑' k, fderiv ℝ (f k) p) p :=
    hasFDerivAt_tsum hu (fun k p => (hd k p).1.hasFDerivAt)
      (fun k p => (hd k p).2) hzero p
  have hfd : Summable (fun k => fderiv ℝ (f k) (0 : Momentum)) :=
    (hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => (hd k 0).2)).of_norm
  have hAxis (g : Momentum → ℂ) (L : Momentum →L[ℝ] ℂ) (hg : HasFDerivAt g L 0)
      (v : Momentum) : deriv (fun t : ℝ => g (t • v)) 0 = L v := by
    have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact (hg.comp_hasDerivAt_of_eq 0 hv (by simp)).deriv
  let J (p : Momentum) (L : Momentum →L[ℝ] ℂ) :=
    L (1, 0) * (Real.sin p.1 : ℂ) + L (0, 1) * (Real.sin p.2 : ℂ)
  have hJ (g : Momentum → ℂ) (L : Momentum →L[ℝ] ℂ) (hg : HasFDerivAt g L 0) (p : Momentum) :
      printedQuadraticSineJet g p = J p L := by
    unfold printedQuadraticSineJet J
    have hx : deriv (fun t : ℝ => g (t, 0)) 0 = L (1, 0) := by
      simpa only [Prod.smul_def, smul_eq_mul, mul_one, mul_zero] using hAxis g L hg ((1, 0) : Momentum)
    have hy : deriv (fun t : ℝ => g (0, t)) 0 = L (0, 1) := by
      simpa only [Prod.smul_def, smul_eq_mul, mul_one, mul_zero] using hAxis g L hg ((0, 1) : Momentum)
    rw [hx, hy]
  let A := (Real.sin p.1 : ℂ) • ContinuousLinearMap.apply ℝ ℂ ((1, 0) : Momentum)
  let B := (Real.sin p.2 : ℂ) • ContinuousLinearMap.apply ℝ ℂ ((0, 1) : Momentum)
  have hlin (L : Momentum →L[ℝ] ℂ) : (A + B) L = J p L := by
    simp only [A, B, J, add_apply, smul_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul, mul_comm (Real.sin p.1 : ℂ), mul_comm (Real.sin p.2 : ℂ)]
  have hval (i : ι) : printedQuadraticSineJet (f i) p = (A + B) (fderiv ℝ (f i) 0) :=
    (hJ (f i) _ (hd i 0).1.hasFDerivAt p).trans (hlin _).symm
  have hsum : printedQuadraticSineJet F p = (A + B) (∑' i, fderiv ℝ (f i) 0) :=
    (hJ F _ (ha 0) p).trans (hlin _).symm
  change _ ∧ printedQuadraticSineJet F p = _
  simp_rw [hval, hsum]
  exact ⟨(A + B).summable hfd, (A + B).map_tsum hfd⟩

/-- The D4 first moment allows the same-colour sine subtraction to be
computed from the summed child symbol. This applies equally to a
reflected child, using `PlacedWordControl.horizontal`. -/
theorem PlacedWordControl.prepared_diagonal_hasSum {ι : Type} {w : ι → ℝ}
    {P : Position → ι → TreeWords} {N : ℕ} (h : PlacedWordControl w P N)
    (hw : Summable fun i => (w i ^ 4)⁻¹) (z : ℝ) (c : Fin 4) (p : Momentum) :
    let F (q : Momentum) := ∑' i, (P 0 i).symbol 0 (fun _ => c) ![-q, q]
    HasSum (fun i =>
      TreeWords.symbol ((P 0 i).flatMap (prepareWord z)) 0 (fun _ => c) ![-p, p])
      (rescaleEven z 0 * (F p - printedQuadraticSineJet F p)) := by
  intro F
  let f (i : ι) (q : Momentum) := (P 0 i).symbol 0 (fun _ => c) ![-q, q]
  obtain ⟨K, hK, hF⟩ := h.fields
  obtain ⟨C, _, hC⟩ := h.moments 7
  let u (i : ι) := (8 * K ^ 3 * C) * (w i ^ 4)⁻¹
  have hd (i : ι) (q : Momentum) : DifferentiableAt ℝ (f i) q ∧
      ‖fderiv ℝ (f i) q‖ ≤ u i := by
    have hp : 0 < w i := zero_lt_one.trans_le (h.weight_ge_one i)
    have hKR := mul_nonneg (zero_le_one.trans hK) hp.le
    obtain ⟨L, hL, hN⟩ := diagonalSymbol_hasFDerivAt_bound (P 0 i) c q hKR (hF 0 i)
    refine ⟨hL.differentiableAt, ?_⟩
    have hm : (P 0 i).weightMass * w i ^ 3 ≤ C * (w i ^ 4)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hp 4), mul_assoc, ← pow_add]
      exact hC 0 i
    rw [hL.fderiv]
    calc
      _ ≤ _ := hN
      _ = (8 * K ^ 3) * ((P 0 i).weightMass * w i ^ 3) := by ring
      _ ≤ (8 * K ^ 3) * (C * (w i ^ 4)⁻¹) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = u i := by dsimp [u]; ring
  have hs (q : Momentum) : Summable (fun i => f i q) :=
    ((h.summable_symbolMass hw 0 0).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => norm_treeWords_symbol_le (P 0 i) 0 _ _)).of_norm
  obtain ⟨hJ, hEq⟩ := diagonalSineJet_tsum (hw.mul_left (8 * K ^ 3 * C)) f hd (hs 0) p
  rw [show printedQuadraticSineJet F p = _ from hEq]
  exact (((hs p).hasSum.sub hJ.hasSum).mul_left (rescaleEven z 0)).congr_fun
    (fun i => printedPreparedWordsQuadratic_symbol z (P 0 i) c p)

private theorem diagonal_torusMomenta_of_active {J : ℕ} (c : Fin 4) (p : Momentum)
    (hp : p ∈ allowedModes (J + 1)) :
    torusConservingMomenta (fun _ : Fin 2 => c) (fun _ => p) = ![-p, p] := by
  obtain ⟨a, ha⟩ := diagonalQuadratic_fermi_sum c
  obtain ⟨hx, hy⟩ := inner_allowedModes_abs_lt J hp
  have hb : conservingMomenta (fun _ : Fin 1 => p) 0 ∈ centralCell := by
    rw [show conservingMomenta (fun _ : Fin 1 => p) 0 = -p by simp [conservingMomenta]]
    rcases abs_lt.mp hx with ⟨hx₁, hx₂⟩
    rcases abs_lt.mp hy with ⟨hy₁, hy₂⟩
    change -p ∈ Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi
    simp only [Set.mem_prod, Set.mem_Ioc, Prod.fst_neg, Prod.snd_neg]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [Real.pi_pos]
  rw [torusConservingMomenta_eq_of_mem ha hb]
  funext i
  fin_cases i <;> simp [conservingMomenta]

private theorem preparedDiagonalSymbol_eq_of_conserving {ι : Type} {w : ι → ℝ}
    {P Q : Position → ι → TreeWords} {N J : ℕ}
    (hP : PlacedWordControl w P N) (hQ : PlacedWordControl w Q N)
    (hw : Summable fun i => (w i ^ 4)⁻¹)
    (z : ℝ)
    (hEq : ∀ (c : Fin 2 → Fin 4) (p : FreeMomenta 1),
      let k := torusConservingMomenta c p
      (∀ i, k i ∈ allowedModes (J + 1)) →
      (∑' i, (P 0 i).symbol 0 c k) = ∑' i, (Q 0 i).symbol 0 c k)
    (c : Fin 2 → Fin 4) (p : FreeMomenta 1) (hc₀ : c 0 = c 1) :
    let k := torusConservingMomenta c p
    (∀ i, k i ∈ allowedModes (J + 1)) →
    (∑' i, TreeWords.symbol ((P 0 i).flatMap (prepareWord z)) 0 c k) =
      ∑' i, TreeWords.symbol ((Q 0 i).flatMap (prepareWord z)) 0 c k := by
  intro k hk
  have hconst : c = fun _ => c 0 := by
    funext i
    fin_cases i
    · rfl
    · exact hc₀.symm
  let α := c 0
  have hc' : c = fun _ => α := hconst
  let F (v : Momentum) := ∑' i, (P 0 i).symbol 0 (fun _ => α) ![-v, v]
  let G (v : Momentum) := ∑' i, (Q 0 i).symbol 0 (fun _ => α) ![-v, v]
  have hnear (v : Momentum) (hv : v ∈ allowedModes (J + 1))
      (hn : -v ∈ allowedModes (J + 1)) : F v = G v := by
    let t := torusConservingMomenta (fun _ : Fin 2 => α) (fun _ => v)
    have ht : t = ![-v, v] := diagonal_torusMomenta_of_active α v hv
    have hactive (i : Fin 2) : t i ∈ allowedModes (J + 1) := by
      rw [ht]
      fin_cases i
      · exact hn
      · exact hv
    have he : (∑' i, (P 0 i).symbol 0 (fun _ => α) t) =
        ∑' i, (Q 0 i).symbol 0 (fun _ => α) t := hEq (fun _ => α) (fun _ => v) hactive
    simpa only [ht, F, G] using he
  have hFG : F =ᶠ[𝓝 0] G := by
    have h0 : ∀ᶠ v : Momentum in 𝓝 0, v ∈ allowedModes (J + 1) :=
      (isOpen_allowedModes (J + 1)).mem_nhds (zero_mem_allowedModes (J + 1))
    have ht : Tendsto (fun v : Momentum => -v) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun v : Momentum => -v) := continuous_neg
      simpa only [neg_zero] using hc.continuousAt.tendsto (x := (0 : Momentum))
    have hn : ∀ᶠ v : Momentum in 𝓝 0, -v ∈ allowedModes (J + 1) := ht.eventually h0
    exact (h0.and hn).mono fun v hv => hnear v hv.1 hv.2
  have hAxis (v : Momentum) : (fun t : ℝ => F (t • v)) =ᶠ[𝓝 0] fun t => G (t • v) :=
    hFG.comp_tendsto (by
      have h : Continuous (fun t : ℝ => t • v) := by fun_prop
      simpa only [zero_smul] using h.continuousAt.tendsto (x := (0 : ℝ)))
  have hx : deriv (fun t : ℝ => F (t, 0)) 0 = deriv (fun t : ℝ => G (t, 0)) 0 := by
    simpa only [Prod.smul_def, smul_eq_mul, mul_one, mul_zero] using (hAxis (1, 0)).deriv_eq
  have hy : deriv (fun t : ℝ => F (0, t)) 0 = deriv (fun t : ℝ => G (0, t)) 0 := by
    simpa only [Prod.smul_def, smul_eq_mul, mul_one, mul_zero] using (hAxis (0, 1)).deriv_eq
  have hs : printedQuadraticSineJet F (p 0) = printedQuadraticSineJet G (p 0) := by
    unfold printedQuadraticSineJet
    rw [hx, hy]
  have hp : p 0 ∈ allowedModes (J + 1) := hk 1
  have hk' : k = ![-p 0, p 0] := by
    dsimp only [k]
    rw [hc', show p = fun _ => p 0 from funext fun i => congrArg p (Fin.eq_zero i)]
    exact diagonal_torusMomenta_of_active α (p 0) hp
  have hF : F (p 0) = G (p 0) := hnear (p 0) hp (by simpa only [hk', Matrix.cons_val_zero] using hk 0)
  rw [hc', hk', (hP.prepared_diagonal_hasSum hw z α (p 0)).tsum_eq,
    (hQ.prepared_diagonal_hasSum hw z α (p 0)).tsum_eq]
  exact congrArg (rescaleEven z 0 * ·) (congrArg₂ Sub.sub hF hs)

private theorem preparedQuarticSymbol_eq_of_conserving {ι : Type} {w : ι → ℝ}
    {P Q : Position → ι → TreeWords} {N J : ℕ}
    (hP : PlacedWordControl w P N) (hQ : PlacedWordControl w Q N)
    (hw : Summable fun i => (w i ^ 4)⁻¹)
    (D : TiltedIsing.Impl.RG.InfraredShellData) (z : ℝ)
    (hEq : ∀ (c : Fin 4 → Fin 4) (p : FreeMomenta 3),
      let k := torusConservingMomenta c p
      (∀ i, k i ∈ allowedModes (J + 1)) →
      (∑' i, (P 0 i).symbol 1 c k) = ∑' i, (Q 0 i).symbol 1 c k)
    (c : Fin 4 → Fin 4) (p : FreeMomenta 3) :
    let k := torusConservingMomenta c p
    (∀ i, k i ∈ allowedModes (J + 1)) →
    (∑' i, TreeWords.symbol ((P 0 i).flatMap (prepareWord z)) 1 c k) =
      ∑' i, TreeWords.symbol ((Q 0 i).flatMap (prepareWord z)) 1 c k := by
  intro k hk
  have hZeroTuple : torusConservingMomenta (id : Fin 4 → Fin 4) (0 : FreeMomenta 3) = 0 := by
    rw [torusConservingMomenta_eq_of_mem (m := (1, 1))]
    · exact conservingMomenta_zero 3
    · exact sum_fermiPoint_quartic
    · rw [conservingMomenta_zero]; exact mem_of_mem_nhds centralCell_mem_nhds_zero
  have hzero := hEq id 0 (fun i => by rw [hZeroTuple]; exact zero_mem_allowedModes _)
  rw [hZeroTuple] at hzero
  have hs (R : Position → ι → TreeWords) (hR : PlacedWordControl w R N) (γ : Fin 4 → Fin 4)
      (v : Fin 4 → Momentum) : Summable (fun i => (R 0 i).symbol 1 γ v) :=
    ((hR.summable_symbolMass hw 0 1).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => norm_treeWords_symbol_le (R 0 i) 1 γ v)).of_norm
  simp only [k, preparedTreeWords_quarticSymbol D z, tsum_mul_left,
    (hs P hP _ _).tsum_sub ((hs P hP id 0).mul_right _),
    (hs Q hQ _ _).tsum_sub ((hs Q hQ id 0).mul_right _), tsum_mul_right, hEq c p hk, hzero]

/-- Equality of conserving raw placement symbols is preserved by the
inherited preparation on the tests that survive the parent translation.
In degree two the mixed-colour tests must be removed by that translation
before using this lemma. -/
theorem printedPreparedSymbol_eq_of_conserving {ι : Type} {w : ι → ℝ}
    {P Q : Position → ι → TreeWords} {N J : ℕ}
    (hP : PlacedWordControl w P N) (hQ : PlacedWordControl w Q N)
    (hw : Summable fun i => (w i ^ 4)⁻¹) (D : TiltedIsing.Impl.RG.InfraredShellData) (z : ℝ)
    (hEq : ∀ (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)),
      let k := torusConservingMomenta c p
      (∀ i, k i ∈ allowedModes (J + 1)) →
      (∑' i, (P 0 i).symbol d c k) = ∑' i, (Q 0 i).symbol d c k) :
    ∀ (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)),
      let k := torusConservingMomenta c p
      (0 < d ∨ c 0 = c 1) → (∀ i, k i ∈ allowedModes (J + 1)) →
      (∑' i, TreeWords.symbol ((P 0 i).flatMap (prepareWord z)) d c k) =
        ∑' i, TreeWords.symbol ((Q 0 i).flatMap (prepareWord z)) d c k := by
  intro d c p k hc hk
  rcases d with _ | _ | d
  · exact preparedDiagonalSymbol_eq_of_conserving hP hQ hw z (hEq 0) c p
      (hc.resolve_left (by omega)) hk
  · exact preparedQuarticSymbol_eq_of_conserving hP hQ hw D z (hEq 1) c p hk
  · simp only [barePrepared_highSymbol z _ (show 2 ≤ d + 2 by omega), tsum_mul_left]
    exact congrArg (rescaleEven z (d + 2) * ·) (hEq (d + 2) c p hk)

end TiltedIsing.Impl.Reference.GMT17Printed
