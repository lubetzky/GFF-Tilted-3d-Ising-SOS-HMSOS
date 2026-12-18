-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFibreAddresses
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteFibre
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquette
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondSinglePlaquette
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeSplit
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import all TiltedIsing.Impl.Reference.GMT17NativePlaneBareKernels
import all TiltedIsing.Impl.Reference.GMT17PrintedTreeValue
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementValence
import Mathlib.Tactic

/-! # The maximal-valence sector of each bare contour at shell one -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG

private theorem bareEndpoint_value_zero_of_above_degree (a : ℝ) (e : BareEndpoint)
    (n : ℕ) (hn : 2 * (e.degree + 1) < n) (α : Fin n → JetLeg) (x : Fin n → Position) :
    (printedPreparedBareTerm a e).value n α x = 0 := by
  rcases e with _ | ⟨b,m⟩
  · exact barePlaquette_value_eq_zero_of_ne_four a n (by
      change 4 < n at hn
      omega) α x
  · change 2 * (m + 3) < n at hn
    by_cases he : Even n
    swap
    · exact (printedPreparedBareTerm a (.contour b m)).support n α (fun h => he h.2.1) x
    have hs : ¬ n < 6 := by omega
    have hi : n / 2 - 3 ≠ m := by obtain ⟨k,hk⟩ := he; omega
    simp [printedPreparedBareTerm, printedBareAddress, hs, hi]

private theorem bareEndpoint_fast_value_zero_at_degree
    (g : JetKernelOneStepPairingData chartCellFermi) (a : ℝ) (e : BareEndpoint)
    (i : JetKernelOneStepCanonicalSelfIndex)
    (α : Fin (2 * (e.degree + 1)) → JetLeg) (x : Fin (2 * (e.degree + 1)) → Position) :
    (JetKernel.oneStepCanonicalSelf g i (printedPreparedBareTerm a e)).value
      (2 * (e.degree + 1)) α x = 0 := by
  let d := i.datum
  let K := printedPreparedBareTerm a e
  by_cases he : 2 * (e.degree + 1) = d.external
  swap
  · exact jetCanonicalSelf_value_eq_zero_of_ne g i K _ α x he
  have hl := jetKernelOneStep_single_word_length d.family
  change (d.family.words 0).length = d.pairs + d.pairs + d.external at hl
  have hp : 0 < d.pairs := i.pairs_pos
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
    have H := JetKernel.oneStepColorContraction_value (p := chartCellFermi) g 1 d (fun _ => K) β y
    change (JetKernel.oneStepCanonicalSelf g i K).value d.external β y = _ at H
    rw [H]
    simp [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
      jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, hprod]
  revert α x
  rw [he]
  exact hval

private theorem bareHigh_preparedSymbol (a z : ℝ) (e : BareEndpoint) (hd : 2 ≤ e.degree)
    (γ : Fin (2 * (e.degree + 1)) → Fin 4) (q : Fin (2 * (e.degree + 1)) → Momentum) :
    TreeWords.symbol ((e.words a 0).flatMap (prepareWord z)) e.degree γ q =
      rescaleEven z e.degree * (e.words a 0).symbol e.degree γ q := by
  rcases e with _ | ⟨b,m⟩
  · change 2 ≤ 1 at hd
    omega
  · simp [BareEndpoint.words, BareEndpoint.degree, TreeWords.symbol, prepareWord, mul_assoc]

private theorem highestBare_preparedSymbol (a z : ℝ) (e : BareEndpoint)
    (p : ShellTree.Positions 0 ⟨0, fun _ => e⟩)
    (γ : Fin (2 * (e.degree + 1)) → Fin 4) :
    let τ : ShellTree 0 := ⟨0, fun _ => e⟩
    let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) e.degree γ =
      TreeWords.symbol ((e.words a 0).flatMap (prepareWord z)) e.degree γ := by
  intro τ past
  have hp : τ.words a 0 past 0 p = e.words a 0 ++
      contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0) := by
    dsimp only [τ]
    rw [ShellTree.words]
    change contractChildren 0 0 (Fin.cases (e.words a 0)
      (fun i : Fin 0 => e.words a (0 + (p.2 i).1))) = _
    have hC : Fin.cases (e.words a 0) (fun i : Fin 0 => e.words a (0 + (p.2 i).1)) =
        fun _ : Fin 1 => e.words a 0 := by
      funext i
      rw [Fin.eq_zero i]
      rfl
    rw [hC]
    rfl
  funext k
  rw [hp, List.flatMap_append, TreeWords.symbol_append_eq]
  apply add_eq_left.mpr
  unfold TreeWords.symbol
  apply List.sum_eq_zero
  intro u hu
  obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hu
  obtain ⟨M,hM,hprepare⟩ := List.mem_flatMap.mp hQ
  unfold contractFastChildren at hM
  obtain ⟨f,_,hf⟩ := List.mem_flatMap.mp hM
  have H := contractFastWord_unary_degree_lt 0 0 _ hf
  have hD : (((fun _ : Fin 1 => e.words a 0) 0).get (f 0)).1 = e.degree := by
    have hh := List.get_mem ((fun _ : Fin 1 => e.words a 0) 0) (f 0)
    obtain he := List.mem_singleton.mp hh
    exact congrArg Sigma.fst he
  rw [hD] at H
  exact dite_eq_right (by rw [prepareWord_mem_degree hprepare]; omega)

/-- At the highest valence of a bare contour only the all-slow address
can contribute to its shell-one prepared fibre. The same field
normalization acts in the canonical coefficient and the printed word. -/
theorem printedPreparedShellOneBareFibre_hasSum_highest (D : InfraredShellData)
    (a z : ℝ) (e : BareEndpoint) (hd : 2 ≤ e.degree) (q : Probe 1 (2 * (e.degree + 1))) :
    let S := printedPreparedShellOneSeed D a z
    let τ : ShellTree 0 := ⟨0, fun _ => e⟩
    let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    let d := e.degree
    HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
      (S.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
      (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) d γ)) := by
  intro S τ past d
  let n := 2 * (e.degree + 1)
  have hn : 4 < n := by dsimp [n]; omega
  let ζ : ℂ := 1 + (z : ℂ)
  let g : JetKernelOneStepPairingData chartCellFermi :=
    (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
  let i₀ : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} := ⟨.inl e, rfl⟩
  let φ := preparedParentCellProbe D q
  let K := printedPreparedBareTerm a e
  have hzero (i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ}) (hi : i ≠ i₀) :
      (S.term i.val).lowForm (2 * d) φ = 0 := by
    rcases i with ⟨u,hu⟩
    rcases u with b | ⟨i,b⟩ | ⟨j,c,bs⟩
    · have hb : b = e := congrArg (fun t : ShellTree 0 => t.2 0) hu
      subst b
      exact (hi (Subtype.ext rfl)).elim
    · have hb : b = e := congrArg (fun t : ShellTree 0 => t.2 0) hu
      subst b
      let X := (JetKernel.oneStepCanonicalSelf g i K).normalize ζ
      change (printedPreparedReceivingRepresentative D 1 X).lowForm (2 * d) φ = 0
      have hV (α : Fin (2 * d + 2) → JetLeg) (x : Fin (2 * d + 2) → Position) :
          (printedPreparedReceivingRepresentative D 1 X).value (2 * d + 2) α x = 0 := by
        have H : 2 * d + 2 = n := by dsimp [d,n]; omega
        revert α x
        rw [H]
        intro α x
        rw [receivingPlaquette_value_eq_of_four_lt D 1 X n hn]
        change ζ⁻¹ ^ (n / 2) * (JetKernel.oneStepCanonicalSelf g i K).value n α x = 0
        rw [bareEndpoint_fast_value_zero_at_degree g a e i α x, mul_zero]
      simp only [JetKernel.lowForm, hV, zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero]
    · have he : j + 1 = 0 := congrArg Sigma.fst hu
      omega
  have hsingle := hasSum_single i₀ hzero
  have hE : Function.Injective e.sites := by
    cases e with
    | plaquette => change Function.Injective plaquetteOffset; decide
    | contour b m => exact contourOffset_injective b (m + 3)
  have hseed : (S.term i₀.val).lowForm (2 * d) φ = rescaleEven z d * K.lowForm (2 * d) φ := by
    have he : 2 * d + 2 = n := by dsimp [d,n]; omega
    have hv (α : Fin (2 * d + 2) → JetLeg) (x : Fin (2 * d + 2) → Position) :
        (S.term i₀.val).value (2 * d + 2) α x = (K.smul (rescaleEven z d)).value (2 * d + 2) α x := by
      revert α x
      rw [he]
      intro α x
      change (printedPreparedReceivingRepresentative D 1 (K.normalize ζ)).value n α x = _
      rw [receivingPlaquette_value_eq_of_four_lt D 1 _ n hn]
      have hn' : n / 2 = d + 1 := by dsimp [n,d]; omega
      simp [JetKernel.normalize, JetKernel.smul, hn', ζ, rescaleEven, inv_pow]
    calc
      _ = (K.smul (rescaleEven z d)).lowForm (2 * d) φ := by simp only [JetKernel.lowForm, hv]
      _ = _ := K.lowForm_smul _ _ _
  rw [hseed, printedPreparedBareTerm_lowForm_eq_chargePacket D le_rfl a e hE q] at hsingle
  letI uniquePosition : Unique (τ.Positions 0) :=
    ⟨⟨((), fun i => Fin.elim0 i)⟩, fun x => Prod.ext (Subsingleton.elim _ _)
      (funext fun i => Fin.elim0 i)⟩
  have he (γ : Fin (2 * (d + 1)) → Fin 4) :
      TreeWords.symbol ((e.words a 0).flatMap (prepareWord z)) d γ =
        fun p => rescaleEven z d * (e.words a 0).symbol d γ p :=
    funext (bareHigh_preparedSymbol a z e hd γ)
  have hSymbol (p : τ.Positions 0) (γ : Fin (2 * (d + 1)) → Fin 4) :
      TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) d γ =
        TreeWords.symbol ((e.words a 0).flatMap (prepareWord z)) d γ :=
    highestBare_preparedSymbol a z e p γ
  have hTerms (γ : Fin (2 * (d + 1)) → Fin 4) :
      (∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
        (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) d γ)) =
          rescaleEven z d * torusPairing (preparedParentChargeProbe q γ) ((e.words a 0).symbol d γ) := by
    have hPair (p : τ.Positions 0) :
        torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) d γ) =
            rescaleEven z d * torusPairing (preparedParentChargeProbe q γ) ((e.words a 0).symbol d γ) := by
      rw [hSymbol p γ, he γ]
      exact torusPairing_const_mul (n := 2 * d + 1) (preparedParentChargeProbe q γ)
        (rescaleEven z d) ((e.words a 0).symbol d γ)
    simp only [hPair, tsum_fintype, Fintype.sum_unique]
  simp only [hTerms, ← Finset.mul_sum]
  rw [mul_left_comm]
  exact hsingle

end TiltedIsing.Impl.Reference.GMT17Printed
