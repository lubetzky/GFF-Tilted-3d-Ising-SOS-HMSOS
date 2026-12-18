-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourNestedMatch
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairQuartic
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourOnePair
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteFibre
import TiltedIsing.Impl.RG.JetKernelConcreteMultilinear
import Mathlib.Tactic

/-! # Prepared unary contour with two nonempty fast blocks -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem nestedFast_normalize_of_one_lt (D : InfraredShellData)
    (a z : ℝ) (e : BareEndpoint) (m d : ℕ) (hm : 1 < m)
    (g : JetKernelOneStepPairingData chartCellFermi) (q : Probe 2 (2 * (d + 1)))
    (j i : JetKernelOneStepCanonicalSelfIndex) (hi : i.1 + 2 = 2 * (m + 1)) :
    let K := (printedPreparedTopOutput D a).term (.inr (.inl (j, e)))
    let U := (printedPreparedShellOneSeed D a z).term (.inr (.inl (j, e)))
    let φ := preparedParentCellProbe D q
    (JetKernel.oneStepCanonicalSelf g i U).lowForm (2 * d) φ =
      rescaleEven z m * (JetKernel.oneStepCanonicalSelf g i K).lowForm (2 * d) φ := by
  intro K U φ
  let ζ : ℂ := 1 + (z : ℂ)
  let c := rescaleEven z m
  let n := (i.datum.family.words 0).length
  have hn : n = 2 * (m + 1) := (i.datum.length 0).trans hi
  have hval : U.value n = (K.smul c).value n := by
    funext α x
    change (printedPreparedReceivingRepresentative D 1 (K.normalize ζ)).value n α x =
      (K.smul c).value n α x
    rw [receivingPlaquette_value_eq_of_four_lt D 1 _ n (by omega)]
    have hhalf : n / 2 = m + 1 := by omega
    simp only [JetKernel.normalize, JetKernel.smul, hhalf, ζ, c, rescaleEven, inv_pow,
      Complex.ofReal_add, Complex.ofReal_one]
  have hp := inheritedUnary_value_eq_of_inputSector g i U (K.smul c) hval (2 * d + 2)
  have hs : JetKernel.oneStepCanonicalSelf g i (K.smul c) =
      (JetKernel.oneStepCanonicalSelf g i K).smul c := by
    simpa only [JetKernel.oneStepCanonicalSelf, Fin.prod_univ_one] using
      JetKernel.oneStepColorContraction_smul_inputs g i.datum (fun _ => K) (fun _ => c)
  calc
    _ = (JetKernel.oneStepCanonicalSelf g i (K.smul c)).lowForm (2 * d) φ := by
      simp only [JetKernel.lowForm, hp]
    _ = _ := by rw [hs, JetKernel.lowForm_smul]

/-- At shell one, each fixed intermediate degree with two nonempty
fast blocks gives the printed tested contraction on the actual prepared
chart addresses. The quartic intermediate degree uses the zero fast
response of its local subtraction. Higher intermediate degrees use
only the incoming field divisor. -/
theorem printedPreparedContour_nestedFast_preparedComparison (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (e : BareEndpoint) {m d p₀ p₁ : ℕ}, 0 < p₀ → 0 < p₁ →
      p₀ + p₀ + 2 * (m + 1) = 2 * (e.degree + 1) →
      p₁ + p₁ + 2 * (d + 1) = 2 * (m + 1) → ∀ (Q : Probe 2 (2 * (d + 1))),
        let N := 2 * (d + 1)
        let M := p₁ + p₁ + N
        let R := printedPreparedShellOneSeed D a z
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
        let P := contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0)
        let W := contractFastChildren 1 z
          (fun _ : Fin 1 => (P.filter (fun N => N.1 == m)).flatMap (prepareWord z))
        (∑ j : PrintedPreparedUnaryValences (p₀ + p₀ + M - 2) M,
          ∑ i : PrintedPreparedUnaryValences (M - 2) N,
            (JetKernel.oneStepCanonicalSelf g i.val (R.term (.inr (.inl (j.val, e))))).lowForm
              (2 * d) (preparedParentCellProbe D Q)) =
          printedPreparedFibreFactor N *
            ∑ γ : Fin N → Fin 4, torusPairing (preparedParentChargeProbe Q γ) (W.symbol d γ) := by
  obtain ⟨r, hr, H⟩ := printedPreparedContour_mixedTwoPair_normalize_quadratic D
  refine ⟨r, hr, ?_⟩
  intro a w z ha hz e m d p₀ p₁ hp₀ hp₁ h₀ h₁ Q N M R s g P W
  let O := printedPreparedTopOutput D a
  let φ := preparedParentCellProbe D Q
  let J := PrintedPreparedUnaryValences (p₀ + p₀ + M - 2) M
  let I := PrintedPreparedUnaryValences (M - 2) N
  let v (j : J) (i : I) : ℂ :=
    (JetKernel.oneStepCanonicalSelf g i.val (R.term (.inr (.inl (j.val, e))))).lowForm (2 * d) φ
  let u (j : J) (i : I) : ℂ :=
    (JetKernel.oneStepCanonicalSelf g i.val (O.term (.inr (.inl (j.val, e))))).lowForm (2 * d) φ
  have hrow (j : J) (i : I) : v j i = rescaleEven z m * u j i := by
    have hM : M = 2 * (m + 1) := h₁
    have hi : i.val.1 = M - 2 := i.property.1
    by_cases hm : 1 < m
    · exact nestedFast_normalize_of_one_lt D a z e m d hm g Q j.val i.val (by omega)
    · have hm' : m = 1 := by omega
      have hd : d = 0 := by omega
      subst m
      subst d
      have hj₁ : j.val.1 = p₀ + p₀ + M - 2 := j.property.1
      have hj₂ : j.val.2.1.val = (p₀ + p₀ + M - 2) - M := j.property.2
      have hi₂ : i.val.2.1.val = (M - 2) - N := i.property.2
      let j' : PrintedPreparedBareUnarySector e 1 := ⟨j.val, by constructor <;> omega⟩
      let i' : PrintedPreparedContourReceivingOnePair 0 := ⟨i.val, by dsimp only [N] at *; constructor <;> omega⟩
      exact H a w z ha hz e j' i' Q
  change (∑ j, ∑ i, v j i) = _
  simp_rw [hrow, ← Finset.mul_sum]
  exact printedPreparedContour_nestedFast_rawComparison D a w z (hz.trans (by norm_num))
    e hp₀ hp₁ h₀ h₁ Q

end TiltedIsing.Impl.Reference.GMT17Printed
