-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourNestedPrepared
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourNestedWordSplit
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourNestedAddresses
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourCap
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedPlaquette
import TiltedIsing.Impl.Reference.GMT17PrintedDressingDomain
import Mathlib.Tactic

/-! # The complete inherited unary contour fibre at shell one -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- At shell one the inherited unary fibre of a bare contour matches at
every degree below the bare cap. The proof sums the actual chart and
printed sectors over the same finite range of intermediate degrees. -/
theorem printedPreparedShellOneContour_output_hasSum_of_degree_lt (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (e : BareEndpoint) (d : ℕ), 1 < e.degree → d < e.degree → ∀ q : Probe 2 (2 * (d + 1)),
        let R := printedPreparedShellOneSeed D a z
        let τ : ShellTree 0 := ⟨0, fun _ => e⟩
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        let K := preparedParentPrintedQuarticKernel D 1 (w : ℂ)
        let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
        let O := (R.insert K).contract g
        HasSum (fun i :
          {i : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) i = .inr (.inl τ)} =>
            (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
          (printedPreparedFibreFactor (2 * (d + 1)) * preparedParentSampledForestFibre D a 0 s d q (.inr (.inl τ))) := by
  obtain ⟨r₀, hr₀, H⟩ := printedPreparedShellOneBareFibre_hasSum D
  obtain ⟨r₁, hr₁, HC⟩ := printedPreparedContour_nestedFast_preparedComparison D
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro a w z ha hz e d he hd q R τ s K g O
  have hZpos (i : Fin 2) : 0 < 1 + (s i).2 := by
    fin_cases i
    · change (0 : ℝ) < 1 + 0
      norm_num
    · change 0 < 1 + z
      linarith [(abs_le.mp hz).1]
  have hz₁ : ‖((s (Fin.last 1)).2 : ℂ)‖ < 1 := by
    change ‖(z : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hz.trans_lt (by norm_num)
  have hLast : (s (Fin.last 1)).2 = z := rfl
  have hHist : s ∘ Fin.castSucc = fun _ : Fin 1 => (bareCoordinate a, 0) := by
    funext i
    rw [Fin.eq_zero i]
    rfl
  have hcarry := printedPreparedOutputTree_inheritedCarry_hasSum_of_childFibre D a 0 s R
    (printedPreparedShellOneTree D a z) τ d q
    (by simpa only [hHist, hLast] using H a z (ha.trans_le (min_le_left _ _)) hz e d q.atPreviousPositive)
  have hp := preparedInheritedUnary_sampledForestFibre_eq_add D a s
    (fun i => (hZpos i).ne') (fun i k _ => (dressedDenominator_pos_of_positive_divisor (hZpos i) k).ne')
    hz₁ τ d q
  let child := printedPreparedShellOneTree D a z
  let I := {i : R.Ix // child i = τ}
  let E := inheritedUnaryAddressEquiv child τ
  let F (i : {i : O.Ix // printedPreparedOutputTree child i = .inr (.inl τ)}) :=
    (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q)
  let p₀ : τ.Positions 0 := ((), fun i => Fin.elim0 i)
  have hp₀ (p : τ.Positions 0) : p = p₀ := by
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · funext i
      exact Fin.elim0 i
  let N := 2 * (d + 1)
  let M : WeightedWord :=
    ⟨e.degree, ⟨rescaleEven z e.degree * e.activity a, fun i => bareFieldAt (e.sites i)⟩⟩
  let P := contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0)
  let Fast := contractFastWords 1 z (fun _ : Fin 1 => M)
  let Mixed (m : ℕ) := contractFastChildren 1 z
    (fun _ : Fin 1 => (P.filter (fun N => N.1 == m)).flatMap (prepareWord z))
  let test (V : TreeWords) (γ : Fin N → Fin 4) :=
    torusPairing (preparedParentChargeProbe q γ) (V.symbol d γ)
  have hOne (γ : Fin N → Fin 4) : (∑' p : τ.Positions 0,
      test (preparedInheritedUnaryFastWords a s τ p) γ) =
      test Fast γ + ∑ m ∈ Finset.Ioo d e.degree, test (Mixed m) γ := by
    rw [tsum_eq_single p₀ (fun p hp => (hp (hp₀ p)).elim)]
    let Q := preparedParentChargeProbe q γ
    have h : (preparedInheritedUnaryFastWords a s τ p₀).symbol d γ =
        fun k => Fast.symbol d γ k + ∑ m ∈ Finset.Ioo d e.degree, (Mixed m).symbol d γ k :=
      funext (preparedInheritedContour_fastSymbol_split_degrees a w z e d he p₀ γ)
    change torusPairing Q ((preparedInheritedUnaryFastWords a s τ p₀).symbol d γ) = _
    rw [h]
    let B (k : Fin N → Momentum) := ∑ m ∈ Finset.Ioo d e.degree, (Mixed m).symbol d γ k
    have hB : Continuous B := continuous_finsetSum _ (fun m _ => (Mixed m).continuous_symbol d γ)
    refine (torusPairing_add_continuous Q (Fast.symbol d γ) B
      (Fast.continuous_symbol d γ) hB).trans ?_
    exact congrArg (test Fast γ + ·) (torusPairing_finset_sum Q (Finset.Ioo d e.degree)
      (fun m => (Mixed m).symbol d γ) (fun m _ => (Mixed m).continuous_symbol d γ))
  have hPrinted : (∑ γ : Fin N → Fin 4, ∑' p : τ.Positions 0,
      test (preparedInheritedUnaryFastWords a s τ p) γ) =
      ((∑ γ : Fin N → Fin 4, test Fast γ) +
        ∑ m ∈ Finset.Ioo d e.degree, ∑ γ : Fin N → Fin 4, test (Mixed m) γ) := by
    simp_rw [hOne, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Ioo d e.degree)]
  have hfast := printedPreparedShellOneContour_inheritedFast_hasSum_degrees D a z e d hd he g q
  have hRaw := printedPreparedContour_sum_rawSector_printedFast D a w z
    (hz.trans (by norm_num : (1 / 96 : ℝ) ≤ 1 / 2)) e d hd q
  let U (m : PrintedPreparedContourIntermediate e d) :=
    ∑ j : PrintedPreparedUnaryValences (2 * e.degree) (2 * (m.val + 1)),
      ∑ i : PrintedPreparedUnaryValences (2 * m.val) N,
        (JetKernel.oneStepCanonicalSelf g i.val (R.term (.inr (.inl (j.val, e))))).lowForm
          (2 * d) (preparedParentCellProbe D q)
  have hSector (m : PrintedPreparedContourIntermediate e d) :
      U m = printedPreparedFibreFactor N * ∑ γ : Fin N → Fin 4, test (Mixed m.val) γ := by
    obtain ⟨hm₀, hm₁⟩ := Finset.mem_Ioo.mp m.property
    let p := e.degree - m.val
    let k := m.val - d
    have hp : 0 < p := by dsimp only [p]; omega
    have hk : 0 < k := by dsimp only [k]; omega
    have h₀ : p + p + 2 * (m.val + 1) = 2 * (e.degree + 1) := by dsimp only [p]; omega
    have h₁ : k + k + 2 * (d + 1) = 2 * (m.val + 1) := by dsimp only [k]; omega
    let M' := k + k + N
    have hM : M' = 2 * (m.val + 1) := h₁
    have hi : M' - 2 = 2 * m.val := by omega
    have hj : p + p + M' - 2 = 2 * e.degree := by omega
    let J := PrintedPreparedUnaryValences (2 * e.degree) (2 * (m.val + 1))
    let J' := PrintedPreparedUnaryValences (p + p + M' - 2) M'
    let A := PrintedPreparedUnaryValences (2 * m.val) N
    let A' := PrintedPreparedUnaryValences (M' - 2) N
    let V (j i : JetKernelOneStepCanonicalSelfIndex) :=
      (JetKernel.oneStepCanonicalSelf g i (R.term (.inr (.inl (j, e))))).lowForm
        (2 * d) (preparedParentCellProbe D q)
    let EJ : J ≃ J' := Equiv.subtypeEquivRight fun j => by
      change j.1 = 2 * e.degree ∧ j.2.1.val = 2 * e.degree - 2 * (m.val + 1) ↔
        j.1 = p + p + M' - 2 ∧ j.2.1.val = p + p + M' - 2 - M'
      rw [hj, hM]
    let EA : A ≃ A' := Equiv.subtypeEquivRight fun i => by
      change i.1 = 2 * m.val ∧ i.2.1.val = 2 * m.val - N ↔
        i.1 = M' - 2 ∧ i.2.1.val = M' - 2 - N
      rw [hi]
    have hsum : U m = ∑ j : J', ∑ i : A', V j.val i.val := by
      refine Fintype.sum_equiv EJ (fun j => ∑ i : A, V j.val i.val)
        (fun j => ∑ i : A', V j.val i.val) ?_
      intro j
      change (∑ i : A, V j.val i.val) = ∑ i : A', V j.val i.val
      exact Fintype.sum_equiv EA _ _ (fun _ => rfl)
    refine hsum.trans ?_
    exact HC a w z (ha.trans_le (min_le_right _ _)) hz e hp hk h₀ h₁ q
  have hMixed : (∑ m, U m) =
      printedPreparedFibreFactor N *
        (∑ m ∈ Finset.Ioo d e.degree, ∑ γ : Fin N → Fin 4, test (Mixed m) γ) := by
    simp_rw [hSector]
    rw [← Finset.mul_sum]
    exact congrArg (printedPreparedFibreFactor N * ·)
      ((Finset.sum_subtype (Finset.Ioo d e.degree) (fun _ => Iff.rfl)
        (fun m => ∑ γ : Fin N → Fin 4, test (Mixed m) γ)).symm)
  have hFastValue := congrArg₂ (· + ·) hRaw hMixed
  rw [← mul_add, ← hPrinted] at hFastValue
  let row (v : JetKernelOneStepCanonicalSelfIndex × I) :=
    (O.term (.inr (.inl (v.1, .inr v.2.val)))).lowForm (2 * d) (preparedParentCellProbe D q)
  have hfast' := Eq.mp (congrArg (HasSum row) hFastValue) hfast
  have hsum := HasSum.sum (f := F ∘ E) hcarry hfast'
  change HasSum F _
  rw [hp, mul_add]
  exact (E.hasSum_iff (f := F)).mp hsum

/-- At shell one the inherited unary address fibre of a bare contour
agrees with the printed fibre in every outgoing degree. -/
theorem printedPreparedShellOneContour_output_hasSum (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (e : BareEndpoint) (d : ℕ), 1 < e.degree → ∀ q : Probe 2 (2 * (d + 1)),
        let R := printedPreparedShellOneSeed D a z
        let τ : ShellTree 0 := ⟨0, fun _ => e⟩
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        let K := preparedParentPrintedQuarticKernel D 1 (w : ℂ)
        let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
        let O := (R.insert K).contract g
        HasSum (fun i :
          {i : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) i = .inr (.inl τ)} =>
            (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
          (printedPreparedFibreFactor (2 * (d + 1)) * preparedParentSampledForestFibre D a 0 s d q (.inr (.inl τ))) := by
  obtain ⟨r₀, hr₀, H₀⟩ := printedPreparedShellOneContour_output_hasSum_of_degree_lt D
  obtain ⟨r₁, hr₁, H₁⟩ := printedPreparedShellOneContour_output_hasSum_of_degree_ge D
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun a w z ha hz e d he q => ?_⟩
  rcases lt_or_ge d e.degree with hd | hd
  · exact H₀ a w z (ha.trans_le (min_le_left _ _)) hz e d he hd q
  · exact H₁ a w z (ha.trans_le (min_le_right _ _)) hz e d hd q

end TiltedIsing.Impl.Reference.GMT17Printed
