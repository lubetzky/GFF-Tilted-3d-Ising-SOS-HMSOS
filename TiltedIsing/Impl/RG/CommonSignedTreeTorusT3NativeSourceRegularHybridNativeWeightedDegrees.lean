-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningVacuumDegrees
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningVacuumDegrees
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkVacuumAllocation
import TiltedIsing.Impl.RG.CoefficientRgSourceAllocationFactorials
import TiltedIsing.Impl.Interface.InterfaceMarkedGasSelectionProduct
import Mathlib.Tactic

/-! # Complete-degree reserve in the compensated native vacuum

Port of `CoefficientRgSourceRunningVacuumWeightedDegrees.lean` to the native source field
`T.sourceField`: the fibre input `sourceRGRunningVacuumTaylorFiber_sum_le_of_fixedMarkBudgets` is
replaced by its native counterpart `runningVacuumTaylorFiber_sum_le_of_fixedMarkBudgets`; the
proof is otherwise verbatim. -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Classical Lozenge
open scoped ENNReal NNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The planar vacuum degree sum with a factor on every complete
incoming field. At a field-free output the factor charges contracted
fields as well. It leaves the ordinary degree norm and the number of
spatially pinned children unchanged (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem runningVacuumTaylorDegrees_weighted_le_of_fixedMarkBudgets
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (σ : NNReal) (hσ : 0 < σ)
    (hMarkedNorm : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt κ ρ (infraredScale T.native.shell j))
    (B : ℕ → ℕ → ℝ) (hB : ∀ f m, 0 ≤ B f m)
    (Bfix : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    {a : ℝ} (ha : 0 ≤ a)
    (hOrdinary : (4 * a) * Real.sqrt Cgram ≤ ρ)
    {Cmark R : ℝ} (hCmark : 0 ≤ Cmark) (hR : 0 ≤ R)
    (r : ℕ) (M : (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty)
    {E : Finset CoefficientRgEdge} {m : ℕ} (rootMark : Fin m) (e : Fin m → E)
    (hDegree : ∀ l : ℕ, l ≠ 0 → (M.val.card = 1 → l = m) →
      let a (n : ℕ) := ((8 * a) * Real.sqrt (Cgram * infraredScale T.native.shell j)) ^ (n + 2) * B (n + 2) l
      Summable a ∧ ∑' n, a n ≤ Cmark * R ^ l)
    (hCap : ∀ (f l : ℕ) (i : Fin l ↪ Fin m), 2 ≤ f → (M.val.card = 1 → l = m) →
      Bfix f l (fun k => (e (i k)).val) ≤ B f l) :
    let s := infraredScale T.native.shell j
    (∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0) →
    T.RunningVacuumFixedMarkBudget j κ Bfix →
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let b (d : SourceRGVacuumColorDatum (r + 1)) :=
      (∏ i, a ^ (d.degree i + 2)) * ∑' z, sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ) (Subtype.val ∘ e) *
        ‖coefficientRgSourceTaylorReadout
          (fun A => sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated
            T.sourceField j A ⟨r, d, M, z⟩) e‖
    Summable b ∧ ∑' d, b d ≤
      if M.val.card ≤ m then
        (Cpoint / Cgram) ^ (M.val.card - 1) *
        ((Cint / Cgram) * (U.normAt κ ρ s).toReal) ^ (r + 1 - M.val.card) *
        Cmark ^ M.val.card * R ^ m * (2 : ℝ) ^ (m + M.val.card - 1)
      else 0 := by
  intro s hAnalytic hMarked U b
  let S := Finset.univ.filter (fun owner : Fin m → Fin (r + 1) =>
    ∀ i, i ∈ M.val ↔ ∃ j, owner j = i)
  let count (o : S) (i : Fin (r + 1)) := Fintype.card {j : Fin m // o.val j = i}
  let alloc (o : S) := (∏ i, ((count o i).factorial : ℝ)) / (m.factorial : ℝ)
  let line := (Cpoint / Cgram) ^ (M.val.card - 1) * (Cint / Cgram) ^ (r + 1 - M.val.card)
  let mass (o : S) (i : Fin (r + 1)) (n : ℕ) :=
    if i ∈ M.val then ((8 * a) * Real.sqrt (Cgram * s)) ^ (n + 2) * B (n + 2) (count o i)
    else (ρ * Real.sqrt s) ^ (n + 2) * (U.degreeNorm κ s n).toReal / s ^ 2
  let cap (o : S) (i : Fin (r + 1)) :=
    if i ∈ M.val then Cmark * R ^ (count o i)
    else (U.normAt κ ρ s).toReal
  have hs := G.scale_pos
  have hCi := G.line_pos
  have hCg := G.gram_pos
  have hm : M.val.Nonempty := (Finset.mem_filter.mp M.property).2
  have hline : 0 ≤ line := by dsimp only [line]; positivity
  have halloc (o : S) : 0 ≤ alloc o := by dsimp only [alloc]; positivity
  have hmass (o : S) (i : Fin (r + 1)) (n : ℕ) : 0 ≤ mass o i n := by
    dsimp only [mass]
    split_ifs
    · exact mul_nonneg (by positivity) (hB _ _)
    · positivity
  have hcap (o : S) (i : Fin (r + 1)) : 0 ≤ cap o i := by
    dsimp only [cap]
    split_ifs <;> positivity
  have hsMass (o : S) (i : Fin (r + 1)) :
      Summable (mass o i) ∧ ∑' n, mass o i n ≤ cap o i := by
    by_cases hi : i ∈ M.val
    · have ho := (Finset.mem_filter.mp o.property).2
      obtain ⟨l, hl⟩ := (ho i).mp hi
      have hCount : count o i ≠ 0 := (Fintype.card_pos_iff.mpr ⟨⟨l, hl⟩⟩).ne'
      simpa only [mass, cap, hi, ite_true] using hDegree (count o i) hCount
        (sourceRGVacuum_sourceCount_eq_of_singleChild M.val o.val ho hi)
    · simpa only [mass, cap, hi, ite_false] using
        (hU.vacuumDegreeMass_sum_eq hρ hs).imp_right Eq.le
  let terms (degree : Fin (r + 1) → ℕ) :=
    ∑ d : {d : SourceRGVacuumColorDatum (r + 1) // d.degree = degree}, b d.val
  let envelope (degree : Fin (r + 1) → ℕ) :=
    line * ∑ o : S, alloc o * ∏ i, mass o i (degree i)
  have hEnv (degree : Fin (r + 1) → ℕ) : terms degree ≤ envelope degree := by
    by_cases hD : Nonempty {d : SourceRGVacuumColorDatum (r + 1) // d.degree = degree}
    · obtain ⟨d⟩ := hD
      let q := (∑ i, (degree i + 2)) / 2
      have heven : ∑ i, (degree i + 2) = q + q := by
        have he := d.val.sum_degree_eq
        dsimp only at he
        have hf : (∑ i, (d.val.degree i + 2)) = ∑ i, (degree i + 2) :=
          congrArg (fun f : Fin (r + 1) → ℕ => ∑ i, (f i + 2)) d.property
        dsimp only [q]
        omega
      have hq : r ≤ q := by
        have ht : (∑ _ : Fin (r + 1), (2 : ℕ)) ≤ ∑ i, (degree i + 2) :=
          Finset.sum_le_sum fun i _ => Nat.le_add_left 2 (degree i)
        have hf : (∑ _ : Fin (r + 1), (2 : ℕ)) = (r + 1) * 2 := by simp
        rw [hf, heven] at ht
        omega
      have hd := T.runningVacuumTaylorFiber_sum_le_of_fixedMarkBudgets j σ hσ hMarkedNorm hρ hCpoint G hpoint hU B hB Bfix r degree M rootMark e hCap hAnalytic hMarked
      have hsr : 0 < (s ^ 2) ^ r := by positivity
      dsimp only at hd
      let N (o : S) (i : Fin (r + 1)) :=
        if i ∈ M.val then (2 : ℝ) ^ (degree i + 2) * B (degree i + 2) (count o i)
        else (U.degreeNorm κ s (degree i)).toReal
      let A := (Cgram * s) ^ (q - r) *
        ((Cpoint * s ^ 3) ^ (M.val.card - 1) * (Cint * s) ^ (r + 1 - M.val.card))
      let weight := ∏ i, a ^ (degree i + 2)
      have hWeight : 0 ≤ weight := Finset.prod_nonneg fun i _ => pow_nonneg ha _
      let bare : ℝ :=
        ∑ d : {d : SourceRGVacuumColorDatum (r + 1) // d.degree = degree},
          ∑' z, sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ)
            (Subtype.val ∘ e) *
            ‖coefficientRgSourceTaylorReadout
              (fun t => sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated
                T.sourceField j t ⟨r, d.val, M, z⟩) e‖
      have hTerms : terms degree = weight * bare := by
        rw [show terms degree = ∑ d : {d : SourceRGVacuumColorDatum (r + 1) //
          d.degree = degree}, b d.val from rfl]
        unfold bare
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        dsimp only [b]
        exact congrArg (· * _) (congrArg
          (fun f : Fin (r + 1) → ℕ => ∏ i, a ^ (f i + 2)) d.property)
      have hBare : bare * (s ^ 2) ^ r ≤
          (A * ∏ i, (4 : ℝ) ^ (degree i + 2)) * ∑ o : S, alloc o * ∏ i, N o i := by
        unfold bare
        rw [mul_comm, Finset.mul_sum]
        simpa only [A, N, alloc, count, S, q, s, U, mul_assoc, tsum_mul_left] using hd
      have hd' : terms degree * (s ^ 2) ^ r ≤
          (A * ∏ i, (4 * a) ^ (degree i + 2)) * ∑ o : S, alloc o * ∏ i, N o i := by
        rw [hTerms, mul_assoc]
        refine (mul_le_mul_of_nonneg_left hBare hWeight).trans_eq ?_
        have hFactor : (∏ i, (4 * a) ^ (degree i + 2)) =
            (∏ i, (4 : ℝ) ^ (degree i + 2)) * weight := by
          simp only [mul_pow, ← Finset.prod_mul_distrib, weight]
        rw [hFactor]
        ring
      refine ((le_div_iff₀ hsr).mpr hd').trans ?_
      dsimp only [envelope]
      simp only [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_le_sum
      intro o _
      rw [show A * (∏ i, (4 * a) ^ (degree i + 2)) * (alloc o * ∏ i, N o i) / (s ^ 2) ^ r =
          alloc o * ((A * ∏ i, (4 * a) ^ (degree i + 2) * N o i) / (s ^ 2) ^ r) by
        rw [Finset.prod_mul_distrib]
        ring]
      have hPinned :
          (A * ∏ i, (4 * a) ^ (degree i + 2) * N o i) / (s ^ 2) ^ r =
            line * ∏ i, (((4 * a) * Real.sqrt (Cgram * s)) ^ (degree i + 2) * N o i) /
              (if i ∈ M.val then 1 else s ^ 2) := by
        conv_lhs => simp only [mul_pow, mul_assoc]
        change (A * ∏ i, (4 : ℝ) ^ (degree i + 2) * (a ^ (degree i + 2) * N o i)) /
          (s ^ 2) ^ r = _
        have hPin := sourceRGVacuum_pinnedScaleFactor_eq M.val hm hq _ heven hs hCg Cint Cpoint
          (fun i => a ^ (degree i + 2) * N o i)
        change _ = line * _ at hPin
        refine hPin.trans (congrArg (line * ·) ?_)
        apply Finset.prod_congr rfl
        intro i _
        congr 1
        simp only [mul_pow]
        ring
      rw [hPinned]
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hline
      apply mul_le_mul_of_nonneg_left _ (halloc o)
      apply Finset.prod_le_prod₀
      · intro i _
        have hn : 0 ≤ N o i := by
          dsimp only [N]
          split_ifs
          · exact mul_nonneg (by positivity) (hB _ _)
          · exact ENNReal.toReal_nonneg
        exact div_nonneg (mul_nonneg (by positivity) hn) (by split_ifs <;> positivity)
      · intro i _
        by_cases hi : i ∈ M.val
        · simp only [N, hi, ite_true, div_one, mass]
          rw [← mul_assoc, ← mul_pow, show (4 * a) * Real.sqrt (Cgram * s) * 2 =
            (8 * a) * Real.sqrt (Cgram * s) by ring]
        · simp only [N, hi, ite_false, mass]
          apply div_le_div_of_nonneg_right _ (sq_nonneg s)
          apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
          apply pow_le_pow_left₀ (by positivity)
          rw [Real.sqrt_mul hCg.le, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hOrdinary (Real.sqrt_nonneg s)
    · let := not_nonempty_iff.mp hD
      dsimp only [terms, envelope]
      rw [Finset.sum_of_isEmpty]
      exact mul_nonneg hline (Finset.sum_nonneg fun o _ =>
        mul_nonneg (halloc o) (Finset.prod_nonneg fun i _ => hmass o i _))
  have hProduct (o : S) := Interface.interfaceGas_tsum_finPi_prod (r + 1) (fun _ => ℕ) (mass o)
    (fun i => by simpa only [Real.norm_of_nonneg (hmass o i _)] using (hsMass o i).1)
  have hSumm (o : S) : Summable (fun degree : Fin (r + 1) → ℕ => ∏ i, mass o i (degree i)) := by
    simpa only [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hmass o i _)] using (hProduct o).1
  have hSumEnv : Summable envelope :=
    (summable_sum fun o _ => (hSumm o).mul_left (alloc o)).mul_left line
  have hb d : 0 ≤ b d := mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg ha _)
    (tsum_nonneg fun _ => by unfold sourceRGFixedMarkOutgoingWeight; positivity)
  have ht0 (degree) : 0 ≤ terms degree := Finset.sum_nonneg fun d _ => hb d.val
  have hSum := hSumEnv.of_nonneg_of_le ht0 hEnv
  let Edeg := Equiv.sigmaFiberEquiv (fun d : SourceRGVacuumColorDatum (r + 1) => d.degree)
  have hsumAll : Summable b := Edeg.summable_iff.mp ((summable_sigma_of_nonneg
    (fun a : Σ degree : Fin (r + 1) → ℕ, {d : SourceRGVacuumColorDatum (r + 1) // d.degree = degree}
      => hb a.2.val)).mpr ⟨fun _ => Summable.of_finite, by simpa only [tsum_fintype] using hSum⟩)
  refine ⟨hsumAll, ?_⟩
  calc
    _ = ∑' degree, terms degree := by
      rw [← Edeg.tsum_eq b]
      change (∑' a, (b ∘ Edeg) a) = _
      rw [(Edeg.summable_iff.mpr hsumAll).tsum_sigma]
      apply tsum_congr
      intro degree
      rw [tsum_fintype]
      rfl
    _ ≤ ∑' degree, envelope degree := hSum.tsum_le_tsum hEnv hSumEnv
    _ ≤ line * ∑ o : S, alloc o * ∏ i, cap o i := by
      dsimp only [envelope]
      rw [tsum_mul_left, Summable.tsum_finsetSum (fun o _ => (hSumm o).mul_left (alloc o))]
      apply mul_le_mul_of_nonneg_left _ hline
      apply Finset.sum_le_sum
      intro o _
      rw [tsum_mul_left, (hProduct o).2]
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun i _ => tsum_nonneg (hmass o i)) (fun i _ => (hsMass o i).2)) (halloc o)
    _ ≤ _ := by
      by_cases hkm : M.val.card ≤ m
      · rw [ite_eq_left hkm]
        let B₁ := Cmark ^ M.val.card * R ^ m *
          (U.normAt κ ρ s).toReal ^ (r + 1 - M.val.card)
        have hB₁ : 0 ≤ B₁ := by dsimp only [B₁]; positivity
        have hprod (o : S) : ∏ i, cap o i = B₁ := by
          dsimp only [cap, B₁]
          rw [Finset.prod_ite, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_notMem_eq_sdiff,
            Finset.card_sdiff_of_subset (Finset.subset_univ M.val), Finset.card_univ, Fintype.card_fin,
            Finset.prod_pow_eq_pow_sum]
          have hc : ∑ i ∈ M.val, count o i = m :=
            sum_sourceCount o.val M.val (Finset.mem_filter.mp o.property).2
          rw [hc]
        simp_rw [hprod]
        rw [← Finset.sum_mul]
        have hbound : (∑ o : S, alloc o) ≤ (2 : ℝ) ^ (m + M.val.card - 1) := by
          unfold alloc count
          convert sourceAllocation_sum_normalizedFiberFactorials_le M.val hm m using 1
          apply Fintype.sum_equiv (Equiv.subtypeEquivRight fun o => by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and])
          intro o
          congr 1
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbound hB₁) hline).trans_eq ?_
        dsimp only [line, B₁]
        rw [mul_pow]
        ring
      · rw [ite_eq_right hkm]
        have : IsEmpty S := ⟨fun o => hkm
          (card_marked_le_sourceOrder M.val o.val (Finset.mem_filter.mp o.property).2)⟩
        rw [Finset.sum_of_isEmpty, mul_zero]

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

end
