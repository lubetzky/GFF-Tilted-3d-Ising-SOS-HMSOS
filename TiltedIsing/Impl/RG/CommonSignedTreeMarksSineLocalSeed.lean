-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePreparedSelf
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineLocalCarry

import TiltedIsing.Impl.RG.JetKernelOneStepZeroInput
import Mathlib.Tactic

/-! # Carry and unary roots of a prescribed local mark on a sine shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The coordinate within one prescribed local insertion, at fixed incoming ratio. -/
inductive SineLocalMark
  | mass (w : Fin 2)
  | slope (w a : Fin 2)
  | quartic

/-- A coordinate direction in the positive-shell local input, in old field units.
The quartic coordinate is prescribed in the new units and is converted back
before it enters the same ordered product as the other children. -/
@[expose] noncomputable def KernelChart.sineLocalMarkKernel (D : KernelChart)
    {j : ℕ} (H : Hist (j + 1)) (m : SineLocalMark) (c : ℂ) : JetKernel D.p :=
  match m with
  | .mass w => jetLocalQuadratic D.p w JetMultiIndex.zero
      ((infraredScale D.shell (j + 1) : ℂ) * c)
  | .slope w a => (sineSlope D.p w a).smul c
  | .quartic => jetLocalQuartic D.p ((1 + KernelChart.z H) ^ 2 * c)

/-- The chart embedding for one prescribed local direction in old units. -/
@[expose] noncomputable def sineLocalMarkCoordinates (ζ : ℂ)
    (m : SineLocalMark) (c : ℂ) : JetLocalCoefficients :=
  match m with
  | .mass w => ⟨fun v => if v = w then c else 0, 0, 0⟩
  | .slope w a => ⟨0, fun v l => if (v, l) = (w, a) then c else 0, 0⟩
  | .quartic => ⟨0, 0, ζ ^ 2 * c⟩

theorem KernelChart.sineLocalMarkKernel_eq_embed (D : KernelChart)
    (hD : D.loc = .sine) {j : ℕ} (H : Hist (j + 1)) (m : SineLocalMark) (c : ℂ) :
    D.sineLocalMarkKernel H m c = D.embed (j + 1)
      (sineLocalMarkCoordinates (1 + KernelChart.z H) m c) := by
  apply JetKernel.ext_value
  funext n a x
  cases m with
  | mass w =>
    simp only [KernelChart.sineLocalMarkKernel, sineLocalMarkCoordinates, KernelChart.embed, hD,
      JetKernel.add, JetKernel.finSum, JetKernel.localize, JetKernel.smul, Pi.zero_apply,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have hz (v : Fin 2) : (jetLocalQuadratic D.p v JetMultiIndex.zero 0).value n a x = 0 := by
      simp [jetLocalQuadratic, JetKernel.onsite]
    rw [show (jetLocalQuartic D.p 0).value n a x = 0 by simp [jetLocalQuartic, JetKernel.onsite],
      add_zero, Finset.sum_eq_single w]
    · simp [jetLocalQuadratic, JetKernel.onsite]
    · intro v _ hv
      rw [ite_eq_right hv, mul_zero, hz]
    · simp
  | slope w l =>
    simp only [KernelChart.sineLocalMarkKernel, sineLocalMarkCoordinates, KernelChart.embed, hD,
      JetKernel.add, JetKernel.finSum, JetKernel.localize, JetKernel.smul, Pi.zero_apply, mul_zero]
    have hz (v : Fin 2) (d : JetMultiIndex) :
        (jetLocalQuadratic D.p v d 0).value n a x = 0 := by
      simp [jetLocalQuadratic, JetKernel.onsite]
    simp only [hz, Finset.sum_const_zero, show (jetLocalQuartic D.p 0).value n a x = 0 by
      simp [jetLocalQuartic, JetKernel.onsite], zero_add]
    rw [Finset.sum_eq_single (w, l)]
    · simp
    · intro v _ hv
      simp [hv]
    · simp
  | quartic =>
    simp [KernelChart.sineLocalMarkKernel, sineLocalMarkCoordinates, KernelChart.embed, hD,
      JetKernel.add, JetKernel.finSum, JetKernel.localize, JetKernel.smul, jetLocalQuadratic,
      JetKernel.onsite]

/-- The actual local carry, after the field change, contributes no fixed remainder. -/
theorem KernelChart.sineLocalMark_carry_rem_eq_zero (D : KernelChart)
    (hD : D.loc = .sine) {j : ℕ} (H : Hist (j + 1)) (m : SineLocalMark) (c : ℂ) :
    D.rem (j + 2) ((D.sineLocalMarkKernel H m c).normalize (1 + KernelChart.z H)) =
      JetKernel.zero D.p := by
  rw [D.sineLocalMarkKernel_eq_embed hD]
  exact D.sineEmbed_normalize_rem_eq_zero hD _ _ _ _

private theorem canonicalSelf_eq_zero_of_quadratic {p}
    (g : JetKernelOneStepPairingData p) (z : JetKernelOneStepCanonicalSelfIndex)
    (K : JetKernel p) (hK : ∀ n : ℕ, 2 < n → ∀ a x, K.value n a x = 0) :
    JetKernel.oneStepCanonicalSelf g z K = JetKernel.zero p := by
  let d := z.datum
  have hdeg : ∀ i, 2 < (d.family.words i).length := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have ht := d.total_degree
    simp only [Fin.sum_univ_one] at ht
    rw [d.length]
    have hq : 0 < d.pairs := z.pairs_pos
    have hn : 2 ≤ d.external := d.nonconstant
    omega
  have hm : jetKernelOneStepMaskedInput d.family d.mask (fun _ => K) =
      jetKernelOneStepMaskedInput d.family d.mask (fun _ => JetKernel.zero p) := by
    funext i a x
    unfold jetKernelOneStepMaskedInput
    split_ifs
    · exact hK _ (hdeg i) a x
    · rfl
  apply JetKernel.ext_value
  funext n a x
  change (JetKernel.oneStepColorContraction g 1 d (fun _ => K)).value n a x = _
  by_cases hn : n = d.external
  · subst n
    rw [JetKernel.oneStepColorContraction_value, hm,
      ← JetKernel.oneStepColorContraction_value]
    exact JetKernel.oneStepColorContraction_value_zero_of_input_zero g d (fun _ => JetKernel.zero p)
      0 (fun _ _ _ => rfl) _ _ _
  · dsimp only [JetKernelOneStepColorDatum.external] at hn
    simp only [JetKernel.oneStepColorContraction, JetKernel.oneStepMaskedContraction,
      JetKernel.oneStepSector, dite_eq_right hn, JetKernel.zero]

/-- A quadratic direction can only close into the vacuum at a contracted
unary occurrence. This identity is on the prepared child in new units. -/
theorem KernelChart.sineLocalMark_quadratic_self_eq_zero (D : KernelChart)
    {j : ℕ} (H : Hist (j + 1)) (m : SineLocalMark) (hm : m ≠ .quartic) (c : ℂ)
    (z : JetKernelOneStepCanonicalSelfIndex) :
    JetKernel.oneStepCanonicalSelf (D.pair H) z
      ((D.sineLocalMarkKernel H m c).normalize (1 + KernelChart.z H)) =
      JetKernel.zero D.p := by
  apply canonicalSelf_eq_zero_of_quadratic
  intro n hn a x
  have hne : n ≠ 2 := by omega
  cases m with
  | mass w =>
    simp [KernelChart.sineLocalMarkKernel, JetKernel.normalize, jetLocalQuadratic, JetKernel.onsite, hne]
  | slope w l =>
    simp [KernelChart.sineLocalMarkKernel, JetKernel.normalize, JetKernel.smul,
      sineSlope_value_eq_zero_of_ne_two _ _ _ hne]
  | quartic => exact (hm rfl).elim

end TiltedIsing.Impl.RG.Packet3
