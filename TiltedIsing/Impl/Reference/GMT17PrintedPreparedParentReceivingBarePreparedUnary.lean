-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePreparedQuadratic
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePreparedQuartic
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePreparedHigh
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareHighest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementValence
import all TiltedIsing.Impl.Reference.GMT17PrintedMomentum
import Mathlib.Tactic

/-! # The shell-one prepared fibre of every unary bare tree -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG

private theorem bareUnary_fast_value_zero_of_above_degree
    (g : JetKernelOneStepPairingData chartCellFermi) (a : ℝ) (e : BareEndpoint)
    (i : JetKernelOneStepCanonicalSelfIndex) (n : ℕ) (hn : 2 * (e.degree + 1) < n)
    (α : Fin n → JetLeg) (x : Fin n → Position) :
    (JetKernel.oneStepCanonicalSelf g i (printedPreparedBareTerm a e)).value n α x = 0 := by
  let d := i.datum
  let K := printedPreparedBareTerm a e
  by_cases he : n = d.external
  swap
  · exact jetCanonicalSelf_value_eq_zero_of_ne g i K _ α x he
  have hl := jetKernelOneStep_single_word_length d.family
  change (d.family.words 0).length = d.pairs + d.pairs + d.external at hl
  have hN : 2 * (e.degree + 1) < (d.family.words 0).length := by omega
  have hprod (v) : jetKernelOneStepInputProduct d.family
      (jetKernelOneStepMaskedInput d.family d.mask (fun _ => K)) v = 0 := by
    rw [jetKernelOneStepInputProduct, Fin.prod_univ_one]
    unfold jetKernelOneStepMaskedInput
    split
    · exact bareEndpoint_value_zero_of_above_degree a e _ hN _ _
    · rfl
  have hval (β : Fin d.external → JetLeg) (y : Fin d.external → Position) :
      (JetKernel.oneStepCanonicalSelf g i K).value d.external β y = 0 := by
    have h := JetKernel.oneStepColorContraction_value (p := chartCellFermi) g 1 d (fun _ => K) β y
    change (JetKernel.oneStepCanonicalSelf g i K).value d.external β y = _ at h
    rw [h]
    simp [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
      jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, hprod]
  revert α x
  rw [he]
  exact hval

private theorem printedPreparedShellOneBareFibre_hasSum_above
    (D : InfraredShellData) (a z : ℝ) (e : BareEndpoint) (d : ℕ) (hd : e.degree < d)
    (q : Probe 1 (2 * (d + 1))) :
    let S := printedPreparedShellOneSeed D a z
    let τ : ShellTree 0 := ⟨0, fun _ => e⟩
    let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
      (S.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
      (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) d γ)) := by
  intro S τ past
  let φ := preparedParentCellProbe D q
  let K := printedPreparedBareTerm a e
  let g : JetKernelOneStepPairingData chartCellFermi :=
    (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
  let ζ : ℂ := 1 + (z : ℂ)
  have hdeg : 0 < e.degree := by cases e <;> simp [BareEndpoint.degree]
  have hn : 4 < 2 * d + 2 := by omega
  have hTest (V : JetKernel chartCellFermi)
      (h : ∀ α x, V.value (2 * d + 2) α x = 0) :
      (printedPreparedReceivingRepresentative D 1 (V.normalize ζ)).lowForm (2 * d) φ = 0 := by
    have hv (α : Fin (2 * d + 2) → JetLeg) (x : Fin (2 * d + 2) → Position) :
        (printedPreparedReceivingRepresentative D 1 (V.normalize ζ)).value (2 * d + 2) α x = 0 := by
      rw [receivingPlaquette_value_eq_of_four_lt D 1 _ _ hn]
      simp [JetKernel.normalize, h]
    simp only [JetKernel.lowForm, hv, zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero]
  have hz (i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ}) :
      (S.term i.val).lowForm (2 * d) φ = 0 := by
    rcases i with ⟨u, hu⟩
    rcases u with b | ⟨i, b⟩ | ⟨j, c, bs⟩
    · have hb : b = e := congrArg (fun t : ShellTree 0 => t.2 0) hu
      subst b
      change (printedPreparedReceivingRepresentative D 1 (K.normalize ζ)).lowForm (2 * d) φ = 0
      exact hTest K (bareEndpoint_value_zero_of_above_degree a e _ (by omega))
    · have hb : b = e := congrArg (fun t : ShellTree 0 => t.2 0) hu
      subst b
      let V := JetKernel.oneStepCanonicalSelf g i K
      change (printedPreparedReceivingRepresentative D 1 (V.normalize ζ)).lowForm (2 * d) φ = 0
      exact hTest V (bareUnary_fast_value_zero_of_above_degree g a e i _ (by omega))
    · have he : j + 1 = 0 := congrArg Sigma.fst hu
      omega
  have hP (p : τ.Positions 0) (γ : Fin (2 * (d + 1)) → Fin 4) :
      TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) d γ = 0 := by
    funext k
    unfold TreeWords.symbol
    refine List.sum_eq_zero fun u hu => ?_
    obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hu
    obtain ⟨N, hN, hpr⟩ := List.mem_flatMap.mp hM
    have hcap : τ.valenceCap 0 = e.degree + 1 := by
      change (∑ _ : Fin 1, e.degree + 1) = _
      rw [Fin.sum_univ_one]
    have h := τ.words_mem_valence_le a 0 past 0 p N hN
    rw [hcap] at h
    exact dite_eq_right (by rw [prepareWord_mem_degree hpr]; omega)
  have hpair (p : τ.Positions 0) (γ : Fin (2 * (d + 1)) → Fin 4) :
      torusPairing (preparedParentChargeProbe q γ)
        (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) d γ) = 0 := by
    rw [hP]
    simp [torusPairing]
  simp only [hpair, tsum_zero, Finset.sum_const_zero, mul_zero]
  exact hasSum_zero.congr_fun hz

/-- The signed receiving fibre of every unary bare tree, in every even
external degree, on a single bare interval and the seed ratio guard. -/
theorem printedPreparedShellOneBareFibre_hasSum (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (e : BareEndpoint) (d : ℕ) (q : Probe 1 (2 * (d + 1))),
        let S := printedPreparedShellOneSeed D a z
        let τ : ShellTree 0 := ⟨0, fun _ => e⟩
        let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
        HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
          (S.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
          (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
            ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
              (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) d γ)) := by
  obtain ⟨r₂, hr₂, H₂⟩ := printedPreparedShellOneBareFibre_hasSum_lowerPreparedQuadratic D
  obtain ⟨r₄, hr₄, H₄⟩ := printedPreparedShellOneBareFibre_hasSum_lowerPreparedQuartic D
  obtain ⟨rₕ, hrₕ, Hₕ⟩ := printedPreparedShellOneBareFibre_hasSum_lowerPreparedHigh D
  refine ⟨min r₂ (min r₄ rₕ), lt_min hr₂ (lt_min hr₄ hrₕ), ?_⟩
  intro a z ha hz e d q
  have he : 0 < e.degree := by cases e <;> simp [BareEndpoint.degree]
  rcases lt_trichotomy d e.degree with hd | rfl | hd
  · rcases d with _ | _ | d
    · exact H₂ a z (ha.trans_le (min_le_left _ _)) hz e he q
    · exact H₄ a z (ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hz e hd q
    · exact Hₕ a z (ha.trans_le ((min_le_right _ _).trans (min_le_right _ _))) e _ hd (by omega) q
  · cases e with
    | plaquette => exact printedPreparedShellOnePlaquetteFibre_quartic_hasSum D a z q
    | contour b m =>
      exact printedPreparedShellOneBareFibre_hasSum_highest D a z (.contour b m) (by simp [BareEndpoint.degree]) q
  · exact printedPreparedShellOneBareFibre_hasSum_above D a z e d hd q

end TiltedIsing.Impl.Reference.GMT17Printed
