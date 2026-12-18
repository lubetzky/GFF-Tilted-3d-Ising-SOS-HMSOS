-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourCap
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareSector
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareHighest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteFibre
import TiltedIsing.Impl.RG.JetKernelConcreteMultilinear
import TiltedIsing.Impl.RG.JetKernelOneStepZeroInput
import Mathlib.Tactic

/-! # The complete chart sector immediately below an inherited contour's cap -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem inheritedUnary_value_eq_of_inputSector
    (g : JetKernelOneStepPairingData chartCellFermi) (k : JetKernelOneStepCanonicalSelfIndex)
    (K L : JetKernel chartCellFermi) (h : K.value (k.datum.family.words 0).length =
      L.value (k.datum.family.words 0).length) (n : ℕ) :
    (JetKernel.oneStepCanonicalSelf g k K).value n = (JetKernel.oneStepCanonicalSelf g k L).value n := by
  let J := k.datum
  by_cases he : n = J.external
  swap
  · funext α x
    exact (jetCanonicalSelf_value_eq_zero_of_ne g k K n α x he).trans
      (jetCanonicalSelf_value_eq_zero_of_ne g k L n α x he).symm
  have hm : jetKernelOneStepMaskedInput J.family J.mask (fun _ => K) =
      jetKernelOneStepMaskedInput J.family J.mask (fun _ => L) := by
    funext i α x
    have hi := Fin.eq_zero i
    subst i
    unfold jetKernelOneStepMaskedInput
    rw [h]
  subst n
  funext α x
  change (JetKernel.oneStepColorContraction g 1 J (fun _ => K)).value J.external α x =
    (JetKernel.oneStepColorContraction g 1 J (fun _ => L)).value J.external α x
  rw [JetKernel.oneStepColorContraction_value, JetKernel.oneStepColorContraction_value, hm]

open Classical in
private theorem inheritedContour_value_at_cap
    (D : InfraredShellData) (a z : ℝ) (e : BareEndpoint) (he : 2 ≤ e.degree)
    (i : {i : (printedPreparedShellOneSeed D a z).Ix //
      printedPreparedShellOneTree D a z i = (⟨0, fun _ => e⟩ : ShellTree 0)}) :
    let i₀ : {i : (printedPreparedShellOneSeed D a z).Ix //
      printedPreparedShellOneTree D a z i = (⟨0, fun _ => e⟩ : ShellTree 0)} := ⟨.inl e, rfl⟩
    let K := (printedPreparedBareTerm a e).smul (rescaleEven z e.degree)
    ((printedPreparedShellOneSeed D a z).term i.val).value (2 * (e.degree + 1)) =
      (if i = i₀ then K else JetKernel.zero chartCellFermi).value (2 * (e.degree + 1)) := by
  intro i₀ K
  let n := 2 * (e.degree + 1)
  let ζ : ℂ := 1 + (z : ℂ)
  have hn : 4 < n := by dsimp [n]; omega
  rcases i with ⟨(b | ⟨j, b⟩ | ⟨r, j, bs⟩), htag⟩
  · have hb : b = e := congrArg (fun t : ShellTree 0 => t.2 0) htag
    subst b
    have hi : (⟨.inl e, htag⟩ : {i : (printedPreparedShellOneSeed D a z).Ix //
        printedPreparedShellOneTree D a z i = (⟨0, fun _ => e⟩ : ShellTree 0)}) = i₀ :=
      Subtype.ext rfl
    rw [ite_eq_left hi]
    funext α x
    change (printedPreparedReceivingRepresentative D 1 ((printedPreparedBareTerm a e).normalize ζ)).value
      n α x = K.value n α x
    rw [receivingPlaquette_value_eq_of_four_lt D 1 _ n hn]
    have hm : n / 2 = e.degree + 1 := by dsimp [n]; omega
    simp only [K, JetKernel.normalize, JetKernel.smul, hm, ζ, rescaleEven, inv_pow,
      Complex.ofReal_add, Complex.ofReal_one]
  · have hb : b = e := congrArg (fun t : ShellTree 0 => t.2 0) htag
    subst b
    have hi : (⟨.inr (.inl (j, e)), htag⟩ :
      {i : (printedPreparedShellOneSeed D a z).Ix //
        printedPreparedShellOneTree D a z i = (⟨0, fun _ => e⟩ : ShellTree 0)}) ≠ i₀ := by
      intro h
      cases congrArg Subtype.val h
    rw [ite_eq_right hi]
    let g : JetKernelOneStepPairingData chartCellFermi :=
      (chartTwoStartUnitCandidate D).pair (j := 0) (fun _ => (0, 0))
    let V := JetKernel.oneStepCanonicalSelf g j (printedPreparedBareTerm a e)
    funext α x
    change (printedPreparedReceivingRepresentative D 1 (V.normalize ζ)).value n α x = 0
    rw [receivingPlaquette_value_eq_of_four_lt D 1 _ n hn]
    change ζ⁻¹ ^ (n / 2) * V.value n α x = 0
    have hV : V.value n α x = 0 := bareEndpoint_fast_value_zero_at_degree g a e j α x
    rw [hV, mul_zero]
  · have hR : r + 1 = 0 := congrArg Sigma.fst htag
    omega

/-- In the first receiving shell, the fast output of an inherited contour
one pair below its valence cap is the raw one-pair sector of that same
contour. All other inherited addresses vanish in this degree. The only
field factor is the incoming normalization at the original contour valence. -/
theorem printedPreparedShellOneContour_inheritedFast_hasSum_onePair
    (D : InfraredShellData) (a z : ℝ) (e : BareEndpoint) (d : ℕ)
    (hd : d + 1 = e.degree) (he : 2 ≤ e.degree)
    (g : JetKernelOneStepPairingData chartCellFermi) (q : Probe 2 (2 * (d + 1))) :
    let R := printedPreparedShellOneSeed D a z
    let I := {i : R.Ix // printedPreparedShellOneTree D a z i = (⟨0, fun _ => e⟩ : ShellTree 0)}
    let φ := preparedParentCellProbe D q
    HasSum (fun v : JetKernelOneStepCanonicalSelfIndex × I =>
      (JetKernel.oneStepCanonicalSelf g v.1 (R.term v.2.val)).lowForm (2 * d) φ)
      (rescaleEven z e.degree * ∑ v : PrintedPreparedBareUnarySector e d,
        (JetKernel.oneStepCanonicalSelf g v.val (printedPreparedBareTerm a e)).lowForm (2 * d) φ) := by
  classical
  intro R I φ
  let i₀ : I := ⟨.inl e, rfl⟩
  let B := printedPreparedBareTerm a e
  let c := rescaleEven z e.degree
  let J := JetKernelOneStepCanonicalSelfIndex × I
  let f (v : PrintedPreparedBareUnarySector e d) : J := (v.val, i₀)
  let F (v : J) := (JetKernel.oneStepCanonicalSelf g v.1 (R.term v.2.val)).lowForm (2 * d) φ
  change HasSum F _
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (Prod.mk.inj h).1
  have hdeg (v : J) (h : v.1.datum.external = 2 * d + 2) :
      2 * (e.degree + 1) ≤ (v.1.datum.family.words 0).length := by
    have hlen := jetKernelOneStep_single_word_length v.1.datum.family
    change (v.1.datum.family.words 0).length = v.1.datum.pairs + v.1.datum.pairs + v.1.datum.external at hlen
    have h₁ := v.1.pairs_pos
    omega
  have hsector (v : J) (h : v.1.datum.external = 2 * d + 2)
      (hl : (v.1.datum.family.words 0).length = 2 * (e.degree + 1)) :
      v.1.1 = 2 * e.degree ∧ v.1.2.1.val = 2 * (e.degree - (d + 1)) := by
    have hlen : (v.1.datum.family.words 0).length = v.1.1 + 2 := v.1.datum.length 0
    have hExt := v.1.datum.external_eq
    simp only [Fin.sum_univ_one] at hExt
    change v.1.datum.external = v.1.1 - v.1.2.1.val at hExt
    exact ⟨by omega, by omega⟩
  have hzero (v : J) (hv : v ∉ Set.range f) : F v = 0 := by
    suffices h : (JetKernel.oneStepCanonicalSelf g v.1 (R.term v.2.val)).value (2 * d + 2) = 0 by
      have hr (α : Fin (2 * d + 2) → JetLeg) (x : Fin (2 * d + 2) → Position) :
          (JetKernel.oneStepCanonicalSelf g v.1 (R.term v.2.val)).value (2 * d + 2) α x = 0 :=
        congrFun (congrFun h α) x
      simp only [F, JetKernel.lowForm, hr, zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero]
    by_cases hn : v.1.datum.external = 2 * d + 2
    swap
    · funext α x
      exact jetCanonicalSelf_value_eq_zero_of_ne g v.1 (R.term v.2.val) _ α x (Ne.symm hn)
    have hV : (R.term v.2.val).value (v.1.datum.family.words 0).length = 0 := by
      rcases lt_or_eq_of_le (hdeg v hn) with hlt | hl
      · exact printedPreparedShellOneUnaryContour_value_zero_above D a z e v.2 _ hlt
      · have hi : v.2 ≠ i₀ := fun h => hv ⟨⟨v.1, hsector v hn hl.symm⟩, Prod.ext rfl h.symm⟩
        have hs := inheritedContour_value_at_cap D a z e he v.2
        change (R.term v.2.val).value (2 * (e.degree + 1)) =
          (if v.2 = i₀ then B.smul c else JetKernel.zero chartCellFermi).value
            (2 * (e.degree + 1)) at hs
        have hz : (R.term v.2.val).value (2 * (e.degree + 1)) = 0 := by
          rw [ite_eq_right hi] at hs
          exact hs
        exact Eq.ndrec (motive := fun n => (R.term v.2.val).value n = 0) hz hl
    have hz := inheritedUnary_value_eq_of_inputSector g v.1 (R.term v.2.val) (JetKernel.zero chartCellFermi)
      hV (2 * d + 2)
    rw [hz]
    funext α x
    exact JetKernel.oneStepColorContraction_value_zero_of_input_zero g v.1.datum
      (fun _ => JetKernel.zero chartCellFermi) 0 (fun _ _ _ => rfl) _ α x
  have hrow (v : PrintedPreparedBareUnarySector e d) :
      F (f v) = c * (JetKernel.oneStepCanonicalSelf g v.val B).lowForm (2 * d) φ := by
    have hl : (v.val.datum.family.words 0).length = 2 * (e.degree + 1) := by
      have hh : (v.val.datum.family.words 0).length = v.val.1 + 2 := v.val.datum.length 0
      rw [hh, v.property.1]
      omega
    have hi : (R.term i₀.val).value (v.val.datum.family.words 0).length =
        (B.smul c).value (v.val.datum.family.words 0).length := by
      have hs := inheritedContour_value_at_cap D a z e he i₀
      change (R.term i₀.val).value (2 * (e.degree + 1)) =
        (if i₀ = i₀ then B.smul c else JetKernel.zero chartCellFermi).value
          (2 * (e.degree + 1)) at hs
      have h0 : (R.term i₀.val).value (2 * (e.degree + 1)) = (B.smul c).value (2 * (e.degree + 1)) := by
        rw [ite_eq_left rfl] at hs
        exact hs
      exact Eq.ndrec (motive := fun n => (R.term i₀.val).value n = (B.smul c).value n) h0 hl.symm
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
  have h := (hf.hasSum_iff hzero).mp (hasSum_fintype (F ∘ f))
  simpa only [Function.comp_apply, hrow, ← Finset.mul_sum] using h

end TiltedIsing.Impl.Reference.GMT17Printed
