-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumFiber
public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumPower
import TiltedIsing.Impl.RG.CoefficientRgSourceAllocationFactorials
import TiltedIsing.Impl.Interface.InterfaceMarkedGasSelectionProduct
import Mathlib.Tactic

/-! # Summing the first vacuum shell over the complete child degrees -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal NNReal

private theorem card_marked_le_sourceOrder {I : Type*} [Fintype I] {m : ℕ}
    (M : Finset I) (o : Fin m → I) (ho : ∀ i, i ∈ M ↔ ∃ j, o j = i) :
    M.card ≤ m := by
  have hM : M = Finset.univ.image o := by
    ext i
    simpa only [Finset.mem_image, Finset.mem_univ, true_and] using ho i
  rw [hM]
  exact Finset.card_image_le.trans_eq (by simp)

private theorem sum_sourceCount {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ} (o : Fin m → I)
    (M : Finset I) (ho : ∀ i, i ∈ M ↔ ∃ j, o j = i) :
    ∑ i ∈ M, Fintype.card {j // o j = i} = m := by
  calc
    _ = ∑ i, Fintype.card {j // o j = i} :=
      Finset.sum_subset (Finset.subset_univ M) (fun i _ hi =>
        Fintype.card_eq_zero_iff.mpr ⟨fun j => hi ((ho i).mpr ⟨j, j.property⟩)⟩)
    _ = _ := by
      rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv o), Fintype.card_fin]

/-- All field degrees of the first running vacuum can be summed at a
specified set of marked input children. At a pinned merger the
scale powers remove one inverse area. The result retains the exact
ordinary input norm and the complete source factorials, without
using any one-source growth estimate (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem movingFirstStepVacuumTaylorDegrees_sum_le_of_budgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L₀ : ℕ+) (M₀ : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q Kf L₀ M₀ sites y)
      a₀ c ρm ≤ B)
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing D shells 0) κ
      (infraredScale D.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D shells 0).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hs₁ : infraredScale D.shell 0 ≤ 1)
    (hScale : κ * Real.sqrt (infraredScale D.shell 0) ≤ a₀.val)
    (hU : (sourceRGSampledSourceFreeInput D shells H V 0).FiniteAt κ ρ (infraredScale D.shell 0))
    (hOrdinary : 4 * Real.sqrt Cgram ≤ ρ)
    (hDegree : 16 * Real.sqrt (Cgram * infraredScale D.shell 0) / min 1 c.val ≤ 1 / 2)
    (r : ℕ) (M : (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty)
    {E : Finset CoefficientRgEdge} {m : ℕ} (rootMark : Fin m) (e : Fin m → E) :
    let s := infraredScale D.shell 0
    let w := movingFirstStepBulkKernel Q Kf L₀ M₀ sites y
    let U := sourceRGSampledSourceFreeInput D shells H V 0
    let b (d : SourceRGVacuumColorDatum (r + 1)) :=
      ∑' z, Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter (fun j => (e j).val))) *
        ‖coefficientRgSourceTaylorReadout
          (fun A => sourceRGRunningVacuumTerm D shells H V
            (coefficientRgFirstStepSourceField w D.shell.p) 0 A ⟨r, d, M, z⟩) e‖
    Summable b ∧ ∑' d, b d ≤
      if M.val.card ≤ m then
        (Cpoint / Cgram) ^ (M.val.card - 1) *
      ((Cint / Cgram) * (U.normAt κ ρ s).toReal) ^ (r + 1 - M.val.card) *
        (4 * B.toReal) ^ M.val.card * (ρm : ℝ)⁻¹ ^ m * (2 : ℝ) ^ (m + M.val.card - 1)
      else 0 := by
  intro s w U b
  let S := Finset.univ.filter (fun owner : Fin m → Fin (r + 1) =>
    ∀ i, i ∈ M.val ↔ ∃ j, owner j = i)
  let count (o : S) (i : Fin (r + 1)) := Fintype.card {j : Fin m // o.val j = i}
  let alloc (o : S) := (∏ i, ((count o i).factorial : ℝ)) / (m.factorial : ℝ)
  let line := (Cpoint / Cgram) ^ (M.val.card - 1) * (Cint / Cgram) ^ (r + 1 - M.val.card)
  let x := 16 * Real.sqrt (Cgram * s) / min 1 c.val
  let mass (o : S) (i : Fin (r + 1)) (n : ℕ) :=
    if i ∈ M.val then (4 * B.toReal * (ρm : ℝ)⁻¹ ^ (count o i)) * x ^ (n + 2)
    else (ρ * Real.sqrt s) ^ (n + 2) * (U.degreeNorm κ s n).toReal / s ^ 2
  let cap (o : S) (i : Fin (r + 1)) :=
    if i ∈ M.val then 4 * B.toReal * (ρm : ℝ)⁻¹ ^ (count o i)
    else (U.normAt κ ρ s).toReal
  have hs := G.scale_pos
  have hCi := G.line_pos
  have hCg := G.gram_pos
  have hm : M.val.Nonempty := (Finset.mem_filter.mp M.property).2
  have hline : 0 ≤ line := by dsimp only [line]; positivity
  have hx : 0 ≤ x := by
    dsimp only [x]
    exact div_nonneg (by positivity) (lt_min one_pos c.property).le
  have halloc (o : S) : 0 ≤ alloc o := by dsimp only [alloc]; positivity
  have hmass (o : S) (i : Fin (r + 1)) (n : ℕ) : 0 ≤ mass o i n := by
    dsimp only [mass]
    split_ifs <;> positivity
  have hcap (o : S) (i : Fin (r + 1)) : 0 ≤ cap o i := by
    dsimp only [cap]
    split_ifs <;> positivity
  have hsMass (o : S) (i : Fin (r + 1)) :
      Summable (mass o i) ∧ ∑' n, mass o i n ≤ cap o i := by
    by_cases hi : i ∈ M.val
    · have hpow (n : ℕ) : x ^ (n + 2) ≤ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ 2 := by
        rw [← pow_add]
        exact pow_le_pow_left₀ hx hDegree _
      have hsum := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_right ((1 / 2 : ℝ) ^ 2)
      have hb := hsum.of_nonneg_of_le (fun n => pow_nonneg hx _) hpow
      have hBnd := hb.tsum_le_tsum hpow hsum
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)] at hBnd
      simp only [mass, cap, hi, ite_true, tsum_mul_left]
      refine ⟨hb.mul_left _, mul_le_of_le_one_right (by positivity) ?_⟩
      linarith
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
      have hd := movingFirstStepVacuumTaylorFiber_sum_le_of_budgets Q Kf L₀ M₀ sites y
        a₀ c ρm hρm B hB hMarked D shells H V hρ hCpoint G hpoint hs₁ hScale hU r degree M rootMark e
      have hsr : 0 < (s ^ 2) ^ r := by positivity
      dsimp only at hd
      let N (o : S) (i : Fin (r + 1)) :=
        if i ∈ M.val then (2 : ℝ) ^ (degree i + 2) *
          (sourceRGInitialMarkedChildBudget c ρm B (degree i + 2) (count o i) / (degree i + 2).factorial)
        else (U.degreeNorm κ s (degree i)).toReal
      let A := (Cgram * s) ^ (q - r) *
        ((Cpoint * s ^ 3) ^ (M.val.card - 1) * (Cint * s) ^ (r + 1 - M.val.card))
      have hd' : terms degree * (s ^ 2) ^ r ≤
          (A * ∏ i, (4 : ℝ) ^ (degree i + 2)) * ∑ o : S, alloc o * ∏ i, N o i := by
        dsimp only [terms, b]
        rw [mul_comm, Finset.mul_sum]
        simpa only [A, N, alloc, count, S, q, s, w, U, mul_assoc, tsum_mul_left] using hd
      refine ((le_div_iff₀ hsr).mpr hd').trans ?_
      dsimp only [envelope]
      simp only [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_le_sum
      intro o _
      rw [show A * (∏ i, (4 : ℝ) ^ (degree i + 2)) * (alloc o * ∏ i, N o i) / (s ^ 2) ^ r =
          alloc o * ((A * ∏ i, (4 : ℝ) ^ (degree i + 2) * N o i) / (s ^ 2) ^ r) by
        rw [Finset.prod_mul_distrib]
        ring]
      rw [sourceRGVacuum_pinnedScaleFactor_eq M.val hm hq _ heven hs hCg Cint Cpoint]
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hline
      apply mul_le_mul_of_nonneg_left _ (halloc o)
      apply Finset.prod_le_prod₀
      · intro i _
        have hn : 0 ≤ N o i := by
          dsimp only [N]
          split_ifs
          · exact mul_nonneg (by positivity) (div_nonneg ENNReal.toReal_nonneg (by positivity))
          · exact ENNReal.toReal_nonneg
        exact div_nonneg (mul_nonneg (by positivity) hn) (by split_ifs <;> positivity)
      · intro i _
        by_cases hi : i ∈ M.val
        · simp only [N, hi, ite_true, div_one, mass]
          exact (sourceRGInitialMarkedChildBudget_vacuumDegree_eq c ρm hρm B _ _).le
        · simp only [N, hi, ite_false, mass]
          apply div_le_div_of_nonneg_right _ (sq_nonneg s)
          apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
          apply pow_le_pow_left₀ (by positivity)
          rw [Real.sqrt_mul hCg.le, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hOrdinary (Real.sqrt_nonneg s)
    · letI := not_nonempty_iff.mp hD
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
  have hb nonempty : 0 ≤ b nonempty := tsum_nonneg fun _ => by positivity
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
        let B₁ := (4 * B.toReal) ^ M.val.card * (ρm : ℝ)⁻¹ ^ m *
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
        haveI : IsEmpty S := ⟨fun o => hkm
          (card_marked_le_sourceOrder M.val o.val (Finset.mem_filter.mp o.property).2)⟩
        rw [Finset.sum_of_isEmpty, mul_zero]

end TiltedIsing.Impl.RG

end
