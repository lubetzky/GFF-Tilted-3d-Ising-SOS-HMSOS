-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourFast
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourOnePair
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareSector
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteFibre
import TiltedIsing.Impl.RG.JetKernelConcreteMultilinear
import TiltedIsing.Impl.RG.JetKernelOneStepZeroInput
import Mathlib.Tactic

/-! # The actual unary addresses for a two-pair inherited contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- A receiving one-pair address with output degree index `d`. -/
abbrev PrintedPreparedContourReceivingOnePair (d : ℕ) :=
  {i : JetKernelOneStepCanonicalSelfIndex // i.1 = 2 * (d + 1) ∧ i.2.1.val = 0}

noncomputable instance printedPreparedContourReceivingOnePairFintype (d : ℕ) :
    Fintype (PrintedPreparedContourReceivingOnePair d) := by
  classical
  let f := 2 * (d + 1)
  let I := Σ c : {c // c ∈ Finset.range (f + 1)},
    Σ S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val),
      JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c.val) S
  let J := {x : I // x.1.val = 0}
  let toIndex (x : J) : PrintedPreparedContourReceivingOnePair d := ⟨⟨f, x.val⟩, rfl, x.property⟩
  apply Fintype.ofSurjective toIndex
  rintro ⟨⟨k, x⟩, hk, hc⟩
  change k = f at hk
  subst k
  exact ⟨⟨x, hc⟩, rfl⟩

/-- Two pairs below the bare cap, the only nonzero inherited fast addresses
are the two-pair positive-shell contraction of the bare carry and the
one-pair positive-shell contraction of the one-pair top sector. The
latter uses the actual prepared child, including its quartic subtraction
when `d = 0`. -/
theorem printedPreparedShellOneContour_inheritedFast_hasSum_twoPair (D : InfraredShellData)
    (a z : ℝ) (e : BareEndpoint) (d : ℕ) (hd : d + 2 = e.degree)
    (g : JetKernelOneStepPairingData chartCellFermi) (q : Probe 2 (2 * (d + 1))) :
    let R := printedPreparedShellOneSeed D a z
    let I := {i : R.Ix // printedPreparedShellOneTree D a z i = (⟨0, fun _ => e⟩ : ShellTree 0)}
    let φ := preparedParentCellProbe D q
    let B := printedPreparedBareTerm a e
    HasSum (fun v : JetKernelOneStepCanonicalSelfIndex × I =>
      (JetKernel.oneStepCanonicalSelf g v.1 (R.term v.2.val)).lowForm (2 * d) φ)
      ((rescaleEven z e.degree * ∑ v : PrintedPreparedBareUnarySector e d,
        (JetKernel.oneStepCanonicalSelf g v.val B).lowForm (2 * d) φ) +
        (∑ j : PrintedPreparedBareUnarySector e (d + 1),
          ∑ i : PrintedPreparedContourReceivingOnePair d,
            (JetKernel.oneStepCanonicalSelf g i.val (R.term (.inr (.inl (j.val, e))))).lowForm
              (2 * d) φ)) := by
  classical
  intro R I φ B
  let c := rescaleEven z e.degree
  let K := JetKernelOneStepCanonicalSelfIndex
  let top : JetKernelOneStepPairingData chartCellFermi :=
    (chartTwoStartUnitCandidate D).pair (j := 0) (fun _ => (0, 0))
  let i₀ : I := ⟨.inl e, rfl⟩
  let input := PrintedPreparedBareUnarySector e d ⊕
    (PrintedPreparedBareUnarySector e (d + 1) × PrintedPreparedContourReceivingOnePair d)
  let f : input → K × I := fun
    | .inl i => (i.val, i₀)
    | .inr (j, i) => (i.val, ⟨.inr (.inl (j.val, e)), rfl⟩)
  let F (v : K × I) := (JetKernel.oneStepCanonicalSelf g v.1 (R.term v.2.val)).lowForm (2 * d) φ
  change HasSum F _
  have hf : Function.Injective f := by
    intro x y h
    rcases x with x | ⟨j, i⟩ <;> rcases y with y | ⟨l, k⟩
    · exact congrArg Sum.inl (Subtype.ext (Prod.mk.inj h).1)
    · cases congrArg (fun v : K × I => v.2.val) h
    · cases congrArg (fun v : K × I => v.2.val) h
    · have htop := congrArg (fun v : K × I => v.2.val) h
      have hjl := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj htop))).1
      exact congrArg Sum.inr (Prod.ext (Subtype.ext hjl) (Subtype.ext (Prod.mk.inj h).1))
  have hzero (v : K × I) (hv : v ∉ Set.range f) : F v = 0 := by
    let n := 2 * d + 2
    suffices h : (JetKernel.oneStepCanonicalSelf g v.1 (R.term v.2.val)).value n = 0 by
      simp only [F, JetKernel.lowForm, n] at h ⊢
      rw [h]
      simp
    by_cases hOut : v.1.datum.external = n
    swap
    · funext α x
      exact jetCanonicalSelf_value_eq_zero_of_ne g v.1 (R.term v.2.val) n α x (Ne.symm hOut)
    let m := (v.1.datum.family.words 0).length
    have hlen : m = v.1.datum.pairs + v.1.datum.pairs + n := by
      rw [← hOut]
      exact jetKernelOneStep_single_word_length v.1.datum.family
    have hn := v.1.pairs_pos
    have hL : m = v.1.1 + 2 := v.1.datum.length 0
    have hExt := v.1.datum.external_eq
    simp only [Fin.sum_univ_one] at hExt
    change v.1.datum.external = v.1.1 - v.1.2.1.val at hExt
    have hV : (R.term v.2.val).value m = 0 := by
      by_cases hbig : 2 * (e.degree + 1) < m
      · exact printedPreparedShellOneUnaryContour_value_zero_above D a z e v.2 m hbig
      have hcases : m = 2 * (e.degree + 1) ∨ m = 2 * (d + 1 + 1) := by dsimp [n] at *; omega
      rcases hcases with hcap | hmid
      · have hSector : v.1.1 = 2 * e.degree ∧ v.1.2.1.val = 2 * (e.degree - (d + 1)) :=
          ⟨by omega, by dsimp [n] at *; omega⟩
        have hi : v.2 ≠ i₀ := fun he => hv ⟨.inl ⟨v.1, hSector⟩, Prod.ext rfl he.symm⟩
        rw [hcap]
        have hs := inheritedContour_value_at_cap D a z e (by omega) v.2
        change (R.term v.2.val).value (2 * (e.degree + 1)) =
          (if v.2 = i₀ then B.smul c else JetKernel.zero chartCellFermi).value
            (2 * (e.degree + 1)) at hs
        rw [ite_eq_right hi] at hs
        exact hs
      · have hPair : v.1.1 = 2 * (d + 1) ∧ v.1.2.1.val = 0 := ⟨by omega, by dsimp [n] at *; omega⟩
        rw [hmid]
        let ζ : ℂ := 1 + (z : ℂ)
        have hprep (V : JetKernel chartCellFermi) (h : V.value (2 * (d + 1 + 1)) = 0) :
            (printedPreparedReceivingRepresentative D 1 (V.normalize ζ)).value (2 * (d + 1 + 1)) = 0 := by
          apply receiving_value_zero_of_sector_zero D 1 _ (d + 1)
          funext α x
          simp [JetKernel.normalize, h]
        rcases v with ⟨i, ⟨(b | ⟨j, b⟩ | ⟨r, j, bs⟩), htag⟩⟩
        · have hb : b = e := congrArg (fun t : ShellTree 0 => t.2 0) htag
          subst b
          apply hprep
          funext α x
          exact bareEndpoint_value_zero_of_ne_degree a e _ (by omega) α x
        · have hb : b = e := congrArg (fun t : ShellTree 0 => t.2 0) htag
          subst b
          have hj : ¬ (j.1 = 2 * e.degree ∧ j.2.1.val = 2 * (e.degree - (d + 1 + 1))) := by
            intro h
            exact hv ⟨.inr (⟨j, h⟩, ⟨i, hPair⟩), Prod.ext rfl (Subtype.ext rfl)⟩
          exact hprep _ (bareUnary_value_zero_off_sector top a e (d + 1) (by omega) j hj)
        · have hr : r + 1 = 0 := congrArg Sigma.fst htag
          omega
    rw [inheritedUnary_value_eq_of_inputSector g v.1 (R.term v.2.val) (JetKernel.zero chartCellFermi) hV n]
    funext α x
    exact JetKernel.oneStepColorContraction_value_zero_of_input_zero g v.1.datum
      (fun _ => JetKernel.zero chartCellFermi) 0 (fun _ _ _ => rfl) _ α x
  have hrow (v : PrintedPreparedBareUnarySector e d) :
      F (f (.inl v)) = c * (JetKernel.oneStepCanonicalSelf g v.val B).lowForm (2 * d) φ := by
    have hl : (v.val.datum.family.words 0).length = 2 * (e.degree + 1) := by
      have hlen : (v.val.datum.family.words 0).length = v.val.1 + 2 := v.val.datum.length 0
      rw [hlen, v.property.1]
      omega
    have hi : (R.term i₀.val).value (v.val.datum.family.words 0).length =
        (B.smul c).value (v.val.datum.family.words 0).length := by
      rw [hl]
      have hs := inheritedContour_value_at_cap D a z e (by omega) i₀
      change (R.term i₀.val).value (2 * (e.degree + 1)) =
        (if i₀ = i₀ then B.smul c else JetKernel.zero chartCellFermi).value
          (2 * (e.degree + 1)) at hs
      rwa [ite_eq_left rfl] at hs
    have hp := inheritedUnary_value_eq_of_inputSector g v.val (R.term i₀.val) (B.smul c) hi (2 * d + 2)
    have hm : JetKernel.oneStepCanonicalSelf g v.val (B.smul c) =
        (JetKernel.oneStepCanonicalSelf g v.val B).smul c := by
      simpa only [JetKernel.oneStepCanonicalSelf, Fin.prod_univ_one] using
        JetKernel.oneStepColorContraction_smul_inputs g v.val.datum (fun _ => B) (fun _ => c)
    change (JetKernel.oneStepCanonicalSelf g v.val (R.term i₀.val)).lowForm (2 * d) φ = _
    calc
      _ = (JetKernel.oneStepCanonicalSelf g v.val (B.smul c)).lowForm (2 * d) φ := by
        simp only [JetKernel.lowForm, hp]
      _ = _ := by rw [hm, JetKernel.lowForm_smul]
  have H := (hf.hasSum_iff hzero).mp (hasSum_fintype (F ∘ f))
  rw [Fintype.sum_sum_type] at H
  simp only [Function.comp_apply, hrow, ← Finset.mul_sum, Fintype.sum_prod_type] at H
  exact H

/-- Above the quartic input sector, preparation of a top one-pair word
in the mixed route acts by its single incoming field divisor. -/
theorem printedPreparedContour_mixedTwoPair_normalize_of_pos (D : InfraredShellData)
    (a z : ℝ) (e : BareEndpoint) (d : ℕ) (hd : 0 < d)
    (g : JetKernelOneStepPairingData chartCellFermi) (q : Probe 2 (2 * (d + 1)))
    (j : PrintedPreparedBareUnarySector e (d + 1)) (i : PrintedPreparedContourReceivingOnePair d) :
    let R := printedPreparedShellOneSeed D a z
    let K := (printedPreparedTopOutput D a).term (.inr (.inl (j.val, e)))
    let φ := preparedParentCellProbe D q
    (JetKernel.oneStepCanonicalSelf g i.val (R.term (.inr (.inl (j.val, e))))).lowForm (2 * d) φ =
      rescaleEven z (d + 1) * (JetKernel.oneStepCanonicalSelf g i.val K).lowForm (2 * d) φ := by
  intro R K φ
  let ζ : ℂ := 1 + (z : ℂ)
  let c := rescaleEven z (d + 1)
  let m := (i.val.datum.family.words 0).length
  have hm : m = 2 * (d + 2) := by
    have hlen : m = i.val.1 + 2 := i.val.datum.length 0
    rw [hlen, i.property.1]
    omega
  have hval :
      (R.term (.inr (.inl (j.val, e)))).value m = (K.smul c).value m := by
    funext α x
    change (printedPreparedReceivingRepresentative D 1 (K.normalize ζ)).value m α x =
      (K.smul c).value m α x
    rw [receivingPlaquette_value_eq_of_four_lt D 1 _ m (by omega)]
    have hhalf : m / 2 = d + 2 := by omega
    simp only [JetKernel.normalize, JetKernel.smul, hhalf, ζ, c, rescaleEven, inv_pow,
      Complex.ofReal_add, Complex.ofReal_one]
  have hp := inheritedUnary_value_eq_of_inputSector g i.val (R.term (.inr (.inl (j.val, e))))
    (K.smul c) hval (2 * d + 2)
  have hs : JetKernel.oneStepCanonicalSelf g i.val (K.smul c) =
      (JetKernel.oneStepCanonicalSelf g i.val K).smul c := by
    simpa only [JetKernel.oneStepCanonicalSelf, Fin.prod_univ_one] using
      JetKernel.oneStepColorContraction_smul_inputs g i.val.datum (fun _ => K) (fun _ => c)
  calc
    _ = (JetKernel.oneStepCanonicalSelf g i.val (K.smul c)).lowForm (2 * d) φ := by
      simp only [JetKernel.lowForm, hp]
    _ = _ := by rw [hs, JetKernel.lowForm_smul]

end TiltedIsing.Impl.Reference.GMT17Printed
