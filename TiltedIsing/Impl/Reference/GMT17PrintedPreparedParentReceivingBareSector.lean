-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareUnary
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuarticSeed
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuadraticSeed
import Mathlib.Tactic

/-! # The finite lower-valence sector of every shell-one unary contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG

/-- The lower-valence shell-one unary addresses keep the complete
input valence and the retained valence of the original contour. -/
abbrev PrintedPreparedBareUnarySector (e : BareEndpoint) (d : ℕ) :=
  {i : JetKernelOneStepCanonicalSelfIndex // i.1 = 2 * e.degree ∧
    i.2.1.val = 2 * (e.degree - (d + 1))}

noncomputable instance printedPreparedBareUnarySectorFintype (e : BareEndpoint) (d : ℕ) :
    Fintype (PrintedPreparedBareUnarySector e d) := by
  let f := 2 * e.degree
  let I := Σ c : {c // c ∈ Finset.range (f + 1)},
    Σ S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val),
      JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c.val) S
  let J := {x : I // x.1.val = 2 * (e.degree - (d + 1))}
  let fSector (x : J) : PrintedPreparedBareUnarySector e d := ⟨⟨f, x.val⟩, rfl, x.property⟩
  apply Fintype.ofSurjective fSector
  rintro ⟨⟨k, x⟩, hk, hc⟩
  change k = 2 * e.degree at hk
  subst k
  exact ⟨⟨x, hc⟩, rfl⟩

private theorem bareEndpoint_value_zero_of_ne_degree (a : ℝ) (e : BareEndpoint)
    (n : ℕ) (hn : n ≠ 2 * (e.degree + 1)) (α : Fin n → JetLeg) (x : Fin n → Position) :
    (printedPreparedBareTerm a e).value n α x = 0 := by
  rcases e with _ | ⟨b, m⟩
  · exact barePlaquette_value_eq_zero_of_ne_four a n hn α x
  · change n ≠ 2 * (m + 3) at hn
    by_cases he : Even n
    swap
    · exact (printedPreparedBareTerm a (.contour b m)).support n α (fun h => he h.2.1) x
    by_cases hs : n < 6
    · simp [printedPreparedBareTerm, printedBareAddress, hs]
    · have hi : n / 2 - 3 ≠ m := by obtain ⟨k, hk⟩ := he; omega
      simp [printedPreparedBareTerm, printedBareAddress, hs, hi]

private theorem receiving_value_zero_of_sector_zero
    (D : InfraredShellData) (l : ℕ) (K : JetKernel chartCellFermi)
    (d : ℕ) (hK : K.value (2 * (d + 1)) = 0) :
    (printedPreparedReceivingRepresentative D l K).value (2 * (d + 1)) = 0 := by
  rcases d with _ | _ | d
  · exact printedPreparedReceivingRepresentative_value_two_eq_zero D l K hK
  · exact receivingRepresentative_value_four_eq_zero D l K hK
  · funext α x
    rw [receivingPlaquette_value_eq_of_four_lt D l K _ (by omega), hK]

private theorem bareUnary_value_zero_off_sector
    (g : JetKernelOneStepPairingData chartCellFermi) (a : ℝ) (e : BareEndpoint)
    (d : ℕ) (hd : d < e.degree) (i : JetKernelOneStepCanonicalSelfIndex)
    (hi : ¬ (i.1 = 2 * e.degree ∧ i.2.1.val = 2 * (e.degree - (d + 1)))) :
    (JetKernel.oneStepCanonicalSelf g i (printedPreparedBareTerm a e)).value (2 * (d + 1)) = 0 := by
  let K := printedPreparedBareTerm a e
  let A := i.datum
  by_cases he : 2 * (d + 1) = A.external
  swap
  · funext α x
    exact jetCanonicalSelf_value_eq_zero_of_ne g i K _ α x he
  have hLength : (A.family.words 0).length = i.1 + 2 := A.length 0
  have hExt := A.external_eq
  simp only [Fin.sum_univ_one] at hExt
  change A.external = i.1 - i.2.1.val at hExt
  have hN : (A.family.words 0).length ≠ 2 * (e.degree + 1) := by
    intro h
    exact hi ⟨by omega, by omega⟩
  have hprod (v) : jetKernelOneStepInputProduct A.family
      (jetKernelOneStepMaskedInput A.family A.mask (fun _ => K)) v = 0 := by
    rw [jetKernelOneStepInputProduct, Fin.prod_univ_one]
    unfold jetKernelOneStepMaskedInput
    split
    · exact bareEndpoint_value_zero_of_ne_degree a e _ hN _ _
    · rfl
  have hval (b : Fin A.external → JetLeg) (y : Fin A.external → Position) :
      (JetKernel.oneStepCanonicalSelf g i K).value A.external b y = 0 := by
    change (JetKernel.oneStepColorContraction g 1 A (fun _ => K)).value A.external b y = 0
    rw [JetKernel.oneStepColorContraction_value]
    simp [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
      jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, hprod]
  funext α x
  revert α x
  rw [he]
  exact hval

/-- At a strictly lower valence the actual shell-one unary fibre is a
finite sum of the fast self addresses of that contour. The selector
retains the original colour masks and keeps the receiving subtraction
on every selected address. -/
theorem printedPreparedShellOneBareFibre_hasSum_lowerSector (D : InfraredShellData)
    (a z : ℝ) (e : BareEndpoint) (d : ℕ) (hd : d < e.degree) (q : Probe 1 (2 * (d + 1))) :
    let S := printedPreparedShellOneSeed D a z
    let τ : ShellTree 0 := ⟨0, fun _ => e⟩
    let φ := preparedParentCellProbe D q
    HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
      (S.term i.val).lowForm (2 * d) φ)
      (∑ i : PrintedPreparedBareUnarySector e d,
        (S.term (.inr (.inl (i.val, e)))).lowForm (2 * d) φ) := by
  intro S τ φ
  let g : JetKernelOneStepPairingData chartCellFermi :=
    (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
  let V := printedPreparedBareTerm a e
  let ζ : ℂ := 1 + (z : ℂ)
  let F (i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ}) :=
    (S.term i.val).lowForm (2 * d) φ
  let f (i : PrintedPreparedBareUnarySector e d) :
      {i : S.Ix // printedPreparedShellOneTree D a z i = τ} :=
    ⟨.inr (.inl (i.val, e)), rfl⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h)))).1
  have hz (i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ})
      (hi : i ∉ Set.range f) : F i = 0 := by
    have zero_test (K : JetKernel chartCellFermi) (hK : K.value (2 * (d + 1)) = 0) :
        (printedPreparedReceivingRepresentative D 1 (K.normalize ζ)).lowForm (2 * d) φ = 0 := by
      have h : (K.normalize ζ).value (2 * (d + 1)) = 0 := by
        funext α x
        simp [JetKernel.normalize, hK]
      have hR := receiving_value_zero_of_sector_zero D 1 _ d h
      have he : 2 * d + 2 = 2 * (d + 1) := by omega
      have hR' : (printedPreparedReceivingRepresentative D 1
          (K.normalize ζ)).value (2 * d + 2) = 0 := by rwa [he]
      simp [JetKernel.lowForm, hR']
    rcases i with ⟨u, htag⟩
    rcases u with b | ⟨j, b⟩ | ⟨n, t, bs⟩
    · have hb : b = e := congrArg (fun T : ShellTree 0 => T.2 0) htag
      subst b
      change (printedPreparedReceivingRepresentative D 1 (V.normalize ζ)).lowForm (2 * d) φ = 0
      apply zero_test
      funext α x
      exact bareEndpoint_value_zero_of_ne_degree a e _ (by omega) α x
    · have hb : b = e := congrArg (fun T : ShellTree 0 => T.2 0) htag
      subst b
      have hj : ¬ (j.1 = 2 * e.degree ∧ j.2.1.val = 2 * (e.degree - (d + 1))) :=
        fun h => hi ⟨⟨j, h⟩, Subtype.ext rfl⟩
      exact zero_test _ (bareUnary_value_zero_off_sector g a e d hd j hj)
    · have he : n + 1 = 0 := congrArg Sigma.fst htag
      omega
  exact (hf.hasSum_iff hz).mp (hasSum_fintype (F ∘ f))

/-- Each selected address has exactly the output valence of the test and
the number of fast pairs fixed by the removed occurrences. -/
theorem PrintedPreparedBareUnarySector.degrees {e : BareEndpoint} {d : ℕ}
    (hd : d < e.degree) (i : PrintedPreparedBareUnarySector e d) :
    i.val.datum.external = 2 * d + 2 ∧ i.val.datum.pairs = e.degree - d := by
  let A := i.val.datum
  have hExt := A.external_eq
  simp only [Fin.sum_univ_one] at hExt
  change A.external = i.val.1 - i.val.2.1.val at hExt
  have hLength := (A.length 0).symm.trans (jetKernelOneStep_single_word_length A.family)
  change i.val.1 + 2 = A.pairs + A.pairs + A.external at hLength
  have hf := i.property.1
  have hc := i.property.2
  change A.external = 2 * d + 2 ∧ A.pairs = e.degree - d
  omega

/-- Beyond the localized degrees the actual receiving fibre of a
contracted unary contour is the normalized raw sum on the finite
retained sector. All contraction details remain in those raw addresses. -/
theorem printedPreparedShellOneBareFibre_hasSum_lowerHighSector (D : InfraredShellData)
    (a z : ℝ) (e : BareEndpoint) (d : ℕ) (hd : d < e.degree) (hHigh : 2 ≤ d)
    (q : Probe 1 (2 * (d + 1))) :
    let S := printedPreparedShellOneSeed D a z
    let O := printedPreparedTopOutput D a
    let τ : ShellTree 0 := ⟨0, fun _ => e⟩
    let φ := preparedParentCellProbe D q
    HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
      (S.term i.val).lowForm (2 * d) φ)
      (∑ i : PrintedPreparedBareUnarySector e d, rescaleEven z d *
        (O.term (.inr (.inl (i.val, e)))).lowForm (2 * d) φ) := by
  intro S O τ φ
  have h := printedPreparedShellOneBareFibre_hasSum_lowerSector D a z e d hd q
  change HasSum _ (∑ i : PrintedPreparedBareUnarySector e d,
    (S.term (.inr (.inl (i.val, e)))).lowForm (2 * d) φ) at h
  suffices (∑ i : PrintedPreparedBareUnarySector e d,
      (S.term (.inr (.inl (i.val, e)))).lowForm (2 * d) φ) =
        ∑ i : PrintedPreparedBareUnarySector e d, rescaleEven z d *
          (O.term (.inr (.inl (i.val, e)))).lowForm (2 * d) φ by
    exact this ▸ h
  refine Finset.sum_congr rfl fun i _ => ?_
  let K := O.term (.inr (.inl (i.val, e)))
  let ζ : ℂ := 1 + (z : ℂ)
  have hv (α : Fin (2 * d + 2) → JetLeg) (x : Fin (2 * d + 2) → Position) :
      (printedPreparedReceivingRepresentative D 1 (K.normalize ζ)).value (2 * d + 2) α x =
        (K.smul (rescaleEven z d)).value (2 * d + 2) α x := by
    rw [receivingPlaquette_value_eq_of_four_lt D 1 _ _ (by omega)]
    have hhalf : (2 * d + 2) / 2 = d + 1 := by omega
    simp [JetKernel.normalize, JetKernel.smul, hhalf, ζ, rescaleEven, inv_pow]
  change (printedPreparedReceivingRepresentative D 1 (K.normalize ζ)).lowForm (2 * d) φ = _
  calc
    _ = (K.smul (rescaleEven z d)).lowForm (2 * d) φ := by simp only [JetKernel.lowForm, hv]
    _ = _ := K.lowForm_smul _ _ _

end TiltedIsing.Impl.Reference.GMT17Printed
