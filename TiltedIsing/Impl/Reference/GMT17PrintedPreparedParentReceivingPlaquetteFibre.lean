-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteCanonicalTwoLeg
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuarticSeed
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryUnary
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementValence
import all TiltedIsing.Impl.Reference.GMT17PrintedTreeValue
import TiltedIsing.Impl.RG.JetKernelGeneralTrimSectors
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import Mathlib.Tactic

/-! # The complete prepared one-plaquette fibre at the first receiver -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem receivingPlaquette_value_eq_of_four_lt
    (D : InfraredShellData) (l : ℕ) (K : JetKernel chartCellFermi)
    (n : ℕ) (hn : 4 < n) (α : Fin n → JetLeg) (x : Fin n → Position) :
    (printedPreparedReceivingRepresentative D l K).value n α x = K.value n α x := by
  let c := K.localReadout (infraredScale D l)
  let w := -(2 * c.quartic)
  let R := preparedParentCarryKernel (chartCellSamplingRadius D l) w
  have hR : R.value n α x = 0 := by
    have H := congrArg (fun K : JetKernel chartCellFermi => K.value n α x)
      (carryKernel_higherDegree_zero (chartCellSamplingRadius D l) w)
    change (if 4 < n then R.value n α x else 0) = 0 at H
    rwa [ite_eq_left hn] at H
  have hM : (preparedParentInheritedQuarticMark D l K).value n α x = 0 := by
    change (@JetKernel.trim chartCellSampler _ R D l).value n α x = 0
    rw [@JetKernel.trim_value_of_degree_ne chartCellSampler _ R D l n (by omega) (by omega)]
    exact hR
  have hQ := receivingQuadratic_value_eq_zero_of_ne_two D l K n (by omega : n ≠ 2) α x
  have hS := (chartTwoStartUnitCandidate D).sineRem_value_eq_of_four_lt rfl l K n hn α x
  simp only [printedPreparedReceivingRepresentative, JetKernel.add, hS, hM, hQ, add_zero]

private theorem barePlaquette_self_value_zero_of_four_lt
    (g : JetKernelOneStepPairingData chartCellFermi) (a : ℝ)
    (i : JetKernelOneStepCanonicalSelfIndex) (n : ℕ) (hn : 4 < n)
    (α : Fin n → JetLeg) (x : Fin n → Position) :
    (JetKernel.oneStepCanonicalSelf g i (printedPreparedBareTerm a .plaquette)).value n α x = 0 := by
  let d := i.datum
  let K := printedPreparedBareTerm a .plaquette
  by_cases he : n = d.external
  swap
  · exact jetCanonicalSelf_value_eq_zero_of_ne g i K n α x he
  have hl := jetKernelOneStep_single_word_length d.family
  change (d.family.words 0).length = d.pairs + d.pairs + d.external at hl
  have hN : (d.family.words 0).length ≠ 4 := by omega
  have hprod (v) : jetKernelOneStepInputProduct d.family
      (jetKernelOneStepMaskedInput d.family d.mask (fun _ => K)) v = 0 := by
    rw [jetKernelOneStepInputProduct, Fin.prod_univ_one]
    unfold jetKernelOneStepMaskedInput
    split
    · exact barePlaquette_value_eq_zero_of_ne_four a _ hN _ _
    · rfl
  have hval (b : Fin d.external → JetLeg) (y : Fin d.external → Position) :
      (JetKernel.oneStepCanonicalSelf g i K).value d.external b y = 0 := by
    have H := JetKernel.oneStepColorContraction_value (p := chartCellFermi) g 1 d
      (fun _ => K) b y
    change (JetKernel.oneStepCanonicalSelf g i K).value d.external b y = _ at H
    rw [H]
    simp [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
      jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, hprod]
  revert α x
  rw [he]
  exact hval

private theorem preparedPlaquette_high_symbol_zero (a z : ℝ)
    (d : ℕ) (hd : 2 ≤ d) (p : ShellTree.Positions 0 ⟨0, fun _ => BareEndpoint.plaquette⟩)
    (γ : Fin (2 * (d + 1)) → Fin 4) (q : Fin (2 * (d + 1)) → Momentum) :
    let τ : ShellTree 0 := ⟨0, fun _ => BareEndpoint.plaquette⟩
    let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) d γ q = 0 := by
  intro τ past
  unfold TreeWords.symbol
  apply List.sum_eq_zero
  intro M hM
  obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hM
  obtain ⟨V, hV, hN⟩ := List.mem_flatMap.mp hN
  have hcap : τ.valenceCap 0 = 2 := by simp [τ, ShellTree.valenceCap, BareEndpoint.degree]
  have hv := τ.words_mem_valence_le a 0 past 0 p V hV
  rw [hcap] at hv
  exact dite_eq_right (by rw [prepareWord_mem_degree hN]; omega)

private theorem printedPreparedShellOnePlaquetteFibre_high_value_zero
    (D : InfraredShellData) (a z : ℝ) (n : ℕ) (hn : 4 < n) :
    let S := printedPreparedShellOneSeed D a z
    let τ : ShellTree 0 := ⟨0, fun _ => BareEndpoint.plaquette⟩
    ∀ (i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ})
      (α : Fin n → JetLeg) (x : Fin n → Position), (S.term i.val).value n α x = 0 := by
  intro S τ i α x
  let ζ : ℂ := 1 + (z : ℂ)
  let g : JetKernelOneStepPairingData chartCellFermi :=
    (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
  rcases i with ⟨u, hu⟩
  rcases u with e | ⟨i, e⟩ | ⟨j, c, es⟩
  · have he : e = .plaquette := congrArg (fun t : ShellTree 0 => t.2 0) hu
    subst e
    change (printedPreparedReceivingRepresentative D 1
      ((printedPreparedBareTerm a .plaquette).normalize ζ)).value n α x = 0
    rw [receivingPlaquette_value_eq_of_four_lt D 1 _ n hn, JetKernel.normalize]
    simp only [barePlaquette_value_eq_zero_of_ne_four a n (by omega) α x, mul_zero]
  · have he : e = .plaquette := congrArg (fun t : ShellTree 0 => t.2 0) hu
    subst e
    change (printedPreparedReceivingRepresentative D 1
      ((JetKernel.oneStepCanonicalSelf g i (printedPreparedBareTerm a .plaquette)).normalize ζ)).value n α x = 0
    rw [receivingPlaquette_value_eq_of_four_lt D 1 _ n hn, JetKernel.normalize]
    simp only [barePlaquette_self_value_zero_of_four_lt g a i n hn α x, mul_zero]
  · have he : j + 1 = 0 := congrArg Sigma.fst hu
    omega

private theorem printedPreparedShellOnePlaquetteFibre_high_hasSum
    (D : InfraredShellData) (a z : ℝ) (d : ℕ) (hd : 2 ≤ d) (q : Probe 1 (2 * (d + 1))) :
    let S := printedPreparedShellOneSeed D a z
    let τ : ShellTree 0 := ⟨0, fun _ => BareEndpoint.plaquette⟩
    let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
      (S.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
      (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) d γ)) := by
  intro S τ past
  have hF (i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ}) :
      (S.term i.val).lowForm (2 * d) (preparedParentCellProbe D q) = 0 := by
    have hV (α : Fin (2 * d + 2) → JetLeg) (x : Fin (2 * d + 2) → Position) :
        (S.term i.val).value (2 * d + 2) α x = 0 :=
      printedPreparedShellOnePlaquetteFibre_high_value_zero D a z (2 * d + 2) (by omega) i α x
    simp only [JetKernel.lowForm, hV, zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero]
  have hP (γ : Fin (2 * (d + 1)) → Fin 4) (p : τ.Positions 0) :
      TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) d γ = fun _ => 0 :=
    funext (preparedPlaquette_high_symbol_zero a z d hd p γ)
  simp [hF, hP, torusPairing]

/-- The signed prepared shell-one fibre of the single bare plaquette,
in all positive even degrees. The seed's common radius is chosen
before the bare coupling, the incoming ratio and the degree. -/
theorem printedPreparedShellOnePlaquetteFibre_hasSum
    (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (d : ℕ) (q : Probe 1 (2 * (d + 1))),
        let S := printedPreparedShellOneSeed D a z
        let τ : ShellTree 0 := ⟨0, fun _ => BareEndpoint.plaquette⟩
        let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
        HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
          (S.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
          (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
            ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
              (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) d γ)) := by
  obtain ⟨r, hr, htwo⟩ := printedPreparedShellOnePlaquetteFibre_quadratic_transport D
  refine ⟨r, hr, ?_⟩
  intro a z ha hz d q
  rcases d with _ | _ | d
  · exact htwo a z ha hz q
  · exact printedPreparedShellOnePlaquetteFibre_quartic_hasSum D a z q
  · exact printedPreparedShellOnePlaquetteFibre_high_hasSum D a z _ (by omega) q

end TiltedIsing.Impl.Reference.GMT17Printed
