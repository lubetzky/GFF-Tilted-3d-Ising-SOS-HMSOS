-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedUnarySplit
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePreparedUnary
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingOutputFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedPlaquette
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareSector
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondSinglePlaquette
import TiltedIsing.Impl.Reference.GMT17PrintedDressingDomain
import Mathlib.Tactic

/-! # Signed unary fibres at the contour valence cap -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem inheritedUnary_self_value_zero_of_cap
    (g : JetKernelOneStepPairingData chartCellFermi) (k : JetKernelOneStepCanonicalSelfIndex)
    (K : JetKernel chartCellFermi) {B n : ℕ} (hn : B ≤ n)
    (hK : ∀ v : ℕ, B < v → K.value v = 0) :
    (JetKernel.oneStepCanonicalSelf g k K).value n = 0 := by
  let J := k.datum
  by_cases he : n = J.external
  swap
  · funext α x
    exact jetCanonicalSelf_value_eq_zero_of_ne g k K n α x he
  have hlen := jetKernelOneStep_single_word_length J.family
  change (J.family.words 0).length = J.pairs + J.pairs + J.external at hlen
  have hpair : 0 < J.pairs := k.pairs_pos
  have hinput (y) : jetKernelOneStepInputProduct J.family
      (jetKernelOneStepMaskedInput J.family J.mask (fun _ => K)) y = 0 := by
    rw [jetKernelOneStepInputProduct, Fin.prod_univ_one]
    unfold jetKernelOneStepMaskedInput
    split
    · rw [hK _ (by omega)]
      rfl
    · rfl
  subst n
  funext α x
  change (JetKernel.oneStepColorContraction g 1 J (fun _ => K)).value J.external α x = 0
  rw [JetKernel.oneStepColorContraction_value]
  simp [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
    jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, hinput]

/-- The prepared chart terms of any unary bare contour preserve its
incoming valence cap, including the terms with a top fast contraction.
The contour may have arbitrary size. -/
theorem printedPreparedShellOneUnaryContour_value_zero_above
    (D : InfraredShellData) (a z : ℝ) (e : BareEndpoint)
    (i : {i : (printedPreparedShellOneSeed D a z).Ix //
      printedPreparedShellOneTree D a z i = ⟨0, fun _ => e⟩})
    (n : ℕ) (hn : 2 * (e.degree + 1) < n) :
    ((printedPreparedShellOneSeed D a z).term i.val).value n = 0 := by
  by_cases hEven : Even n
  swap
  · funext α x
    exact ((printedPreparedShellOneSeed D a z).term i.val).support n α
      (fun h => hEven h.2.1) x
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = 2 * (d + 1) := by
    obtain ⟨k, hk⟩ := hEven
    exact ⟨k - 1, by omega⟩
  let ζ : ℂ := 1 + (z : ℂ)
  have hPrep (K : JetKernel chartCellFermi) (h : K.value (2 * (d + 1)) = 0) :
      (printedPreparedReceivingRepresentative D 1 (K.normalize ζ)).value (2 * (d + 1)) = 0 := by
    apply receiving_value_zero_of_sector_zero
    funext α x
    simp [JetKernel.normalize, h]
  let g := (chartTwoStartUnitCandidate D).pair (j := 0) (fun _ => (0, 0))
  let K := printedPreparedBareTerm a e
  have hK (v : ℕ) (hv : 2 * (e.degree + 1) < v) : K.value v = 0 :=
    funext fun α => funext fun x => bareEndpoint_value_zero_of_ne_degree a e v (by omega) α x
  rcases i with ⟨(b | ⟨k, b⟩ | ⟨r, k, bs⟩), htag⟩
  · have he : b = e := congrArg (fun T : ShellTree 0 => T.2 0) htag
    subst b
    exact hPrep K (hK _ hn)
  · have he : b = e := congrArg (fun T : ShellTree 0 => T.2 0) htag
    subst b
    exact hPrep _ (inheritedUnary_self_value_zero_of_cap g k K hn.le hK)
  · have hR : r + 1 = 0 := congrArg Sigma.fst htag
    omega

/-- An inherited printed unary has a strictly smaller outgoing valence
whenever it uses a fast pair. -/
theorem preparedInheritedUnaryFastWords_symbol_zero_of_valenceCap
    (a : ℝ) {j : ℕ} (s : ShellHistory (j + 1)) (τ : ShellTree j)
    (p : τ.Positions j) (d : ℕ) (hd : τ.valenceCap j ≤ d + 1)
    (γ : Fin (2 * (d + 1)) → Fin 4) :
    (preparedInheritedUnaryFastWords a s τ p).symbol d γ = 0 := by
  funext k
  unfold TreeWords.symbol
  refine List.sum_eq_zero fun u hu => ?_
  obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hu
  unfold preparedInheritedUnaryFastWords contractFastChildren at hN
  obtain ⟨t, _, hN⟩ := List.mem_flatMap.mp hN
  let P := preparedInheritedUnaryWords a s τ p
  have hdeg := contractFastWord_unary_degree_lt (j + 1) (s (Fin.last (j + 1))).2 _ hN
  change N.1 < (P.get (t 0)).1 at hdeg
  obtain ⟨M, hM, hprep⟩ := List.mem_flatMap.mp
    (show P.get (t 0) ∈ P from List.get_mem P (t 0))
  have hm := τ.words_mem_valence_le a j (s ∘ Fin.castSucc) 0 p M hM
  have hp := prepareWord_mem_degree hprep
  exact dite_eq_right (by omega : N.1 ≠ d)

/-- The actual next-shell unary fibre of any bare contour agrees at and
above the contour's full incoming valence. At those degrees the entire
fast address sum is zero, leaving the independently prescribed carry. -/
theorem printedPreparedShellOneContour_output_hasSum_of_degree_ge (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (e : BareEndpoint) (d : ℕ), e.degree ≤ d → ∀ q : Probe 2 (2 * (d + 1)),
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
  obtain ⟨r, hr, H⟩ := printedPreparedShellOneBareFibre_hasSum D
  refine ⟨r, hr, ?_⟩
  intro a w z ha hz e d hd q R τ s K g O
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
    (by simpa only [hHist, hLast] using H a z ha hz e d q.atPreviousPositive)
  have hp := preparedInheritedUnary_sampledForestFibre_eq_add D a s
    (fun i => (hZpos i).ne') (fun i k _ => (dressedDenominator_pos_of_positive_divisor (hZpos i) k).ne')
    hz₁ τ d q
  have hc : τ.valenceCap 0 ≤ d + 1 := by
    simpa [τ, ShellTree.valenceCap] using Nat.succ_le_succ hd
  have hp0 (γ : Fin (2 * (d + 1)) → Fin 4) (p : τ.Positions 0) :
      torusPairing (preparedParentChargeProbe q γ)
        ((preparedInheritedUnaryFastWords a s τ p).symbol d γ) = 0 := by
    rw [preparedInheritedUnaryFastWords_symbol_zero_of_valenceCap a s τ p d hc]
    simp [torusPairing]
  simp only [hp0, tsum_zero, Finset.sum_const_zero, add_zero] at hp
  let child := printedPreparedShellOneTree D a z
  let I := {i : R.Ix // child i = τ}
  let E := inheritedUnaryAddressEquiv child τ
  let F (i : {i : O.Ix // printedPreparedOutputTree child i = .inr (.inl τ)}) :=
    (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q)
  have hfast : HasSum (fun v : JetKernelOneStepCanonicalSelfIndex × I =>
      (O.term (.inr (.inl (v.1, .inr v.2.val)))).lowForm (2 * d) (preparedParentCellProbe D q)) 0 := by
    apply (show HasSum (fun _ : JetKernelOneStepCanonicalSelfIndex × I => (0 : ℂ)) 0 from hasSum_zero).congr_fun
    intro v
    change (JetKernel.oneStepCanonicalSelf g v.1 (R.term v.2.val)).lowForm (2 * d)
      (preparedParentCellProbe D q) = 0
    have he := inheritedUnary_self_value_zero_of_cap g v.1 (R.term v.2.val)
      (show 2 * (e.degree + 1) ≤ 2 * d + 2 by omega)
      (printedPreparedShellOneUnaryContour_value_zero_above D a z e v.2)
    have hv (α : Fin (2 * d + 2) → JetLeg) (x : Fin (2 * d + 2) → Position) :
        (JetKernel.oneStepCanonicalSelf g v.1 (R.term v.2.val)).value (2 * d + 2) α x = 0 :=
      congrFun (congrFun he α) x
    simp only [JetKernel.lowForm, hv, zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero]
  have hsum := HasSum.sum (f := F ∘ E) hcarry hfast
  rw [add_zero] at hsum
  change HasSum F _
  rw [hp]
  exact (E.hasSum_iff (f := F)).mp hsum

end TiltedIsing.Impl.Reference.GMT17Printed
