-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedPlaquetteFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedPlaquette
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeSplit
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondSinglePlaquette
import TiltedIsing.Impl.RG.JetKernelCanonicalLocal
import Mathlib.Tactic

/-! # Higher external degrees of the inherited shell-one plaquette -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem inheritedPlaquetteChartFast_high_zero
    (D : InfraredShellData) (a z : ℝ) (d : ℕ) (hd : 0 < d) (q : Probe 2 (2 * (d + 1)))
    (g : JetKernelOneStepPairingData chartCellFermi) (k : JetKernelOneStepCanonicalSelfIndex)
    (i : {i : (printedPreparedShellOneSeed D a z).Ix //
      printedPreparedShellOneTree D a z i = GN.bareEndpoint 1 .plaquette}) :
    (JetKernel.oneStepCanonicalSelf g k ((printedPreparedShellOneSeed D a z).term i.val)).lowForm
      (2 * d) (preparedParentCellProbe D q) = 0 := by
  let U := (printedPreparedShellOneSeed D a z).term i.val
  let J := k.datum
  have hv (α : Fin (2 * d + 2) → JetLeg) (x : Fin (2 * d + 2) → Position) :
      (JetKernel.oneStepCanonicalSelf g k U).value (2 * d + 2) α x = 0 := by
    by_cases he : J.external = 2 * d + 2
    swap
    · exact jetCanonicalSelf_value_eq_zero_of_ne g k U _ α x (Ne.symm he)
    have hp : 0 < J.pairs := k.pairs_pos
    have hl := jetKernelOneStep_single_word_length J.family
    change (J.family.words 0).length = J.pairs + J.pairs + J.external at hl
    have hlen : 4 < (J.family.words 0).length := by omega
    have hinput (y) : jetKernelOneStepInputProduct J.family
        (jetKernelOneStepMaskedInput J.family J.mask (fun _ => U)) y = 0 := by
      rw [jetKernelOneStepInputProduct, Fin.prod_univ_one]
      unfold jetKernelOneStepMaskedInput
      split
      · exact printedPreparedShellOnePlaquetteFibre_high_value_zero D a z _ hlen i _ _
      · rfl
    have hsector (b : Fin J.external → JetLeg) (y : Fin J.external → Position) :
        (JetKernel.oneStepCanonicalSelf g k U).value J.external b y = 0 := by
      change (JetKernel.oneStepColorContraction g 1 J (fun _ => U)).value J.external b y = 0
      rw [JetKernel.oneStepColorContraction_value]
      simp [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
        jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, hinput]
    revert α x
    rw [← he]
    exact hsector
  change (JetKernel.oneStepCanonicalSelf g k U).lowForm (2 * d) (preparedParentCellProbe D q) = 0
  simp [JetKernel.lowForm, hv]

private theorem inheritedPlaquettePrintedFast_high_zero
    (a : ℝ) (s : ShellHistory 1) (p : ShellTree.Positions 1 (.inl (GN.bareEndpoint 1 .plaquette)))
    (d : ℕ) (hd : 0 < d) (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    (secondTreeFastWords a s (.inl (GN.bareEndpoint 1 .plaquette)) 0 p).symbol d γ k = 0 := by
  let τ := GN.bareEndpoint 1 .plaquette
  let z := (s (Fin.last 1)).2
  let P := (τ.words a 0 (s ∘ Fin.castSucc) 0 p).flatMap (prepareWord z)
  change (contractFastChildren 1 z (s := 0) (fun _ => P)).symbol d γ k = 0
  unfold TreeWords.symbol
  refine List.sum_eq_zero fun u hu => ?_
  obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hu
  unfold contractFastChildren at hN
  obtain ⟨t, _, hN⟩ := List.mem_flatMap.mp hN
  have hdeg := contractFastWord_unary_degree_lt 1 z _ hN
  change N.1 < (P.get (t 0)).1 at hdeg
  obtain ⟨M, hM, hprep⟩ := List.mem_flatMap.mp (List.get_mem P (t 0))
  have hm := τ.words_mem_valence_le a 0 (s ∘ Fin.castSucc) 0 p M hM
  have hc : τ.valenceCap 0 = 2 := by
    simp [τ, GN.bareEndpoint, ShellTree.valenceCap, BareEndpoint.degree]
  rw [hc] at hm
  have hp := prepareWord_mem_degree hprep
  exact dite_eq_right (by omega : N.1 ≠ d)

/-- At four or more external legs the inherited unary plaquette fibre
has exactly the carry. A fast pair would require more than four incoming
legs, and each address of this prepared child has at most four. -/
theorem printedPreparedShellOnePlaquette_output_hasSum_fibre_of_degree_pos (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (d : ℕ), 0 < d → ∀ q : Probe 2 (2 * (d + 1)),
        let R := printedPreparedShellOneSeed D a z
        let τ : ShellTree 0 := GN.bareEndpoint 1 .plaquette
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        let K := preparedParentPrintedQuarticKernel D 1 (w : ℂ)
        let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
        let O := (R.insert K).contract g
        HasSum (fun i :
          {i : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) i = .inr (.inl τ)} =>
            (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
          (printedPreparedFibreFactor (2 * (d + 1)) * preparedParentSampledForestFibre D a 0 s d q (.inr (.inl τ))) := by
  obtain ⟨r, hr, H⟩ := printedPreparedShellOneOutput_inheritedCarry_hasSum D
  refine ⟨r, hr, ?_⟩
  intro a w z ha hz d hd q R τ s K g O
  let T : ShellTree 1 := .inl τ
  have hz₁ : ‖(z : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hz.trans_lt (by norm_num)
  have hs : s ∘ Fin.castSucc = fun _ : Fin 1 => (bareCoordinate a, 0) := by
    funext i
    rw [Fin.eq_zero i]
    rfl
  have hF (p : τ.Positions 0) (γ : Fin (2 * (d + 1)) → Fin 4) :
      T.sampledForestSymbol D a 0 s p d γ =
        TreeWords.symbol ((τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0 p).flatMap (prepareWord z)) d γ := by
    have hSymbol : T.sampledForestSymbol D a 0 s p d γ = (T.words a 1 s 0 p).symbol d γ :=
      funext fun k => (T.sampledForestSymbol_eq D a 0 s hz₁ p d γ k).trans
        ((T.signedForestSymbol_eq_folded a 1 s hz₁ p d γ k).trans
          (T.foldedParentSymbol_eq_words a 1 s hz₁ p d γ k))
    rw [hSymbol, secondTree_words_eq_slow_append_fast a s T 0 p]
    funext k
    rw [TreeWords.symbol_append_eq, inheritedPlaquettePrintedFast_high_zero a s p d hd γ k, add_zero]
    change TreeWords.symbol ((τ.words a 0 (s ∘ Fin.castSucc) 0 p).flatMap (prepareWord z)) d γ k = _
    rw [hs]
  let child := printedPreparedShellOneTree D a z
  let I := {i : R.Ix // child i = τ}
  let E := inheritedUnaryAddressEquiv child τ
  let F (i : {i : O.Ix // printedPreparedOutputTree child i = .inr T}) :=
    (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q)
  have hfast : HasSum (fun v : JetKernelOneStepCanonicalSelfIndex × I =>
      (O.term (.inr (.inl (v.1, .inr v.2.val)))).lowForm (2 * d) (preparedParentCellProbe D q)) 0 :=
    (show HasSum (fun _ : JetKernelOneStepCanonicalSelfIndex × I => (0 : ℂ)) 0 from hasSum_zero).congr_fun fun v =>
      inheritedPlaquetteChartFast_high_zero D a z d hd q g v.1 v.2
  have hcarry := H a w z ha hz τ d q
  have hsum := HasSum.sum (f := F ∘ E) hcarry hfast
  rw [add_zero] at hsum
  have hValue : preparedParentSampledForestFibre D a 0 s d q (.inr T) =
      ∑ γ : Fin (2 * (d + 1)) → Fin 4, ∑' p : τ.Positions 0,
        torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0 p).flatMap (prepareWord z)) d γ) := by
    change (∑ γ : Fin (2 * (d + 1)) → Fin 4, ∑' p : τ.Positions 0,
      torusPairing (preparedParentChargeProbe q γ) (T.sampledForestSymbol D a 0 s p d γ)) = _
    exact Finset.sum_congr rfl fun γ _ => tsum_congr fun p =>
      congrArg (torusPairing (preparedParentChargeProbe q γ)) (hF p γ)
  change HasSum F (printedPreparedFibreFactor (2 * (d + 1)) *
    preparedParentSampledForestFibre D a 0 s d q (.inr T))
  rw [hValue]
  exact (E.hasSum_iff (f := F)).mp hsum

/-- The complete inherited unary plaquette fibre at shell one, on a
single activity interval for all positive even external degrees. -/
theorem printedPreparedShellOnePlaquette_output_hasSum_allDegrees (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (d : ℕ) (q : Probe 2 (2 * (d + 1))),
        let R := printedPreparedShellOneSeed D a z
        let τ : ShellTree 0 := GN.bareEndpoint 1 .plaquette
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        let K := preparedParentPrintedQuarticKernel D 1 (w : ℂ)
        let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
        let O := (R.insert K).contract g
        HasSum (fun i :
          {i : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) i = .inr (.inl τ)} =>
            (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
          (printedPreparedFibreFactor (2 * (d + 1)) * preparedParentSampledForestFibre D a 0 s d q (.inr (.inl τ))) := by
  obtain ⟨r₂, hr₂, H₂⟩ := printedPreparedShellOnePlaquette_output_hasSum_fibre D
  obtain ⟨r₄, hr₄, H₄⟩ := printedPreparedShellOnePlaquette_output_hasSum_fibre_of_degree_pos D
  refine ⟨min r₂ r₄, lt_min hr₂ hr₄, ?_⟩
  intro a w z ha hz d q
  cases d with
  | zero => exact H₂ a w z (ha.trans_le (min_le_left _ _)) hz q
  | succ d => exact H₄ a w z (ha.trans_le (min_le_right _ _)) hz _ (Nat.succ_pos d) q

end TiltedIsing.Impl.Reference.GMT17Printed
