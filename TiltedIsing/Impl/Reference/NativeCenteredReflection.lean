-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeTransferReflection
public import TiltedIsing.Impl.Reference.NativeSourceSymmetry
import all TiltedIsing.Impl.Reference.C3QuarticConjugateVertex
import Mathlib.Tactic

/-! # Reflection through the signed source subtraction -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG TwoBlock GMT20Parameters

/-- The unit density has one plus field and is odd under signed conjugate
reflection when the field divisor is real. -/
theorem nativeSourceUnit_conjugateReflect_of_realDivisor
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hDiv : (nativeDivisor D g j).im = 0) :
    let e := packet7C3ModeRelabel packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes (packet7InitialRadius_pos D) hL) (Equiv.refl ℤˣ)
    packet7C3ConjugateModes e (nativeSourceUnit D g w L j) = -nativeSourceUnit D g w L j := by
  intro e
  let c := packet7InitialRadius D
  let Q := packet7C3ConjugateModes e
  let F (n : ℤ × ℤ) (v : ℤˣ) :=
    (if v = w then (1 : ℂ) else 0) • (phiMode c L true n v * phiMode c L false n v)
  have hPhi (p : Bool) (n : ℤ × ℤ) (v : ℤˣ) : Q (phiMode c L p n v) =
      (if p then (-1 : ℂ) else 1) • phiMode c L p (packet7C3ReflectEquiv n) v :=
    packet7C3ConjugateModes_phiMode packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes (packet7InitialRadius_pos D) hL)
      (Equiv.refl ℤˣ) p n v
  have hF (n : ℤ × ℤ) (v : ℤˣ) : Q (F n v) = -F (packet7C3ReflectEquiv n) v := by
    dsimp only [F]
    rw [show Q (_ • _) = _ from packet7C3ConjugateModes_smul e
      (if v = w then (1 : ℂ) else 0) (phiMode c L true n v * phiMode c L false n v),
      map_mul, hPhi true, hPhi false]
    simp only [ite_true, Bool.false_eq_true, ite_false, neg_smul, one_smul,
      neg_mul, smul_neg]
    by_cases hv : v = w <;> simp [hv]
  have hUnit : nativeSourceUnit D g w L j =
      nativeDivisor D g j • ((L : ℂ)^2)⁻¹ •
        ∑ n ∈ irModes c L, ∑ v : ℤˣ, F n v := by
    simp only [nativeSourceUnit, localQuadratic, F, c, mul_zero, add_zero]
  rw [hUnit]
  change Q _ = _
  rw [show Q _ = star (nativeDivisor D g j) • Q _ from packet7C3ConjugateModes_smul _ _ _,
    show Q (_ • _) = star (((L : ℂ)^2)⁻¹) • Q _ from packet7C3ConjugateModes_smul _ _ _]
  simp only [map_sum, hF, Complex.conj_eq_iff_im.mpr hDiv, star_inv₀, star_pow,
    Complex.star_def, Complex.conj_ofReal, ← smul_neg, Finset.sum_neg_distrib]
  rw [sum_reflect_modes (b := c) (packet7InitialRadius_pos D) hL (fun n => ∑ v, F n v)]

/-- A trimmed step preserves both the quarter-turn character and odd
reflection. The scalar removed in the trim is real on this sector. -/
theorem nativeReceivingRemainder_symmetries_of_transfer
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (j : ℕ) (hDiv : (nativeDivisor D g (j+1)).im = 0) :
    let Q := packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL
    let C := packet7C3ConjugateModes (packet7C3ModeRelabel packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes (packet7InitialRadius_pos D) hL) (Equiv.refl ℤˣ))
    let T := nativeReceivingTransfer D g L j
    let R := nativeReceivingRemainder D g w L j
    let μ := Complex.I * ((w : ℤ) : ℂ)
    (∀ x, Q (T x) = T (Q x)) → (∀ x, C (T x) = T (C x)) →
    ∀ x, Q x = μ • x → C x = -x → Q (R x) = μ • R x ∧ C (R x) = -R x := by
  intro Q C T R μ hQ hC x hxQ hxC
  have hTQ : Q (T x) = μ • T x := by rw [hQ, hxQ, map_smul]
  have hTC : C (T x) = -T x := by rw [hC, hxC, map_neg]
  have hReal := nativeOutgoingProbe_im_eq_zero_of_reflection D g w (j+1) hL hn hDiv (T x) hTQ hTC
  constructor
  · change Q (T x - (nativeOutgoingProbe D g w L (j+1) (T x)) • nativeSourceUnit D g w L (j+1)) =
      μ • (T x - (nativeOutgoingProbe D g w L (j+1) (T x)) • nativeSourceUnit D g w L (j+1))
    have hu : Q (nativeSourceUnit D g w L (j+1)) = μ • nativeSourceUnit D g w L (j+1) :=
      quarterTurn_sourceUnit D g w hL (j+1)
    rw [map_sub, map_smul, hTQ, hu, smul_sub, smul_comm (nativeOutgoingProbe D g w L (j+1) (T x))]
  · have hu := nativeSourceUnit_conjugateReflect_of_realDivisor D g w hL (j+1) hDiv
    change C (nativeSourceUnit D g w L (j+1)) = -nativeSourceUnit D g w L (j+1) at hu
    change C (T x - (nativeOutgoingProbe D g w L (j+1) (T x)) • nativeSourceUnit D g w L (j+1)) =
      -(T x - (nativeOutgoingProbe D g w L (j+1) (T x)) • nativeSourceUnit D g w L (j+1))
    rw [map_sub, hTC]
    change -T x - _ = _
    have hp : star (nativeOutgoingProbe D g w L (j+1) (T x)) =
        nativeOutgoingProbe D g w L (j+1) (T x) := Complex.conj_eq_iff_im.mpr hReal
    rw [show C ((nativeOutgoingProbe D g w L (j+1) (T x)) • nativeSourceUnit D g w L (j+1)) =
      star (nativeOutgoingProbe D g w L (j+1) (T x)) • C (nativeSourceUnit D g w L (j+1))
      from packet7C3ConjugateModes_smul _ _ _, hp, hu, smul_neg, neg_sub]
    abel

private theorem sourceRemainderEvolution_preserves {E : Type*} [AddCommGroup E] [Module ℂ E]
    (R : ℕ → E →ₗ[ℂ] E) (good : E → Prop) (hR : ∀ k x, good x → good (R k x))
    (t j : ℕ) {x : E} (hx : good x) : good (sourceRemainderEvolution R t j x) := by
  induction j with
  | zero => simpa only [sourceRemainderEvolution, LinearMap.id_apply] using hx
  | succ j ih =>
    simp only [sourceRemainderEvolution]
    split_ifs <;> simp only [LinearMap.comp_apply, LinearMap.id_apply]
    · exact hR j _ ih
    · exact hx

/-- Each finite birth-column read is real under the real divisor and
transfer symmetries. At zero lag the direct carry is real as well. -/
theorem nativeBirthColumn_im_eq_zero_of_transfer_symmetries
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hDiv : ∀ j, (nativeDivisor D g j).im = 0) :
    let Q := packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL
    let C := packet7C3ConjugateModes (packet7C3ModeRelabel packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes (packet7InitialRadius_pos D) hL) (Equiv.refl ℤˣ))
    let T := nativeReceivingTransfer D g L
    (∀ j x, Q (T j x) = T j (Q x)) → (∀ j x, C (T j x) = T j (C x)) →
    ∀ j t, (nativeBirthColumn D g w L j t).im = 0 := by
  intro Q C T hQ hC j t
  let μ := Complex.I * ((w : ℤ) : ℂ)
  let R := nativeReceivingRemainder D g w L
  let good (x : Alg (irDim (packet7InitialRadius D) L)) := Q x = μ • x ∧ C x = -x
  have hR (k) (x) (hx : good x) : good (R k x) :=
    nativeReceivingRemainder_symmetries_of_transfer D g w hL hn k (hDiv (k+1))
      (hQ k) (hC k) x hx.1 hx.2
  have hUnit (k) : good (nativeSourceUnit D g w L k) :=
    ⟨quarterTurn_sourceUnit D g w hL k,
      nativeSourceUnit_conjugateReflect_of_realDivisor D g w hL k (hDiv k)⟩
  have hRead (x) (hx : good x) :
      (nativeOutgoingProbe D g w L (j+1) (T j x)).im = 0 :=
    nativeOutgoingProbe_im_eq_zero_of_reflection D g w (j+1) hL hn (hDiv (j+1)) (T j x)
      (by rw [hQ, hx.1, map_smul]) (by rw [hC, hx.2, map_neg])
  by_cases ht : t = j
  · subst t
    have h : (nativeOutgoingProbe D g w L (j+1)
        (nativeReceivingTransfer D g L j (nativeSourceUnit D g w L j))).im = 0 :=
      hRead _ (hUnit j)
    simp only [nativeBirthColumn, eq_self, ite_true, Complex.sub_im, nativeCarry, Complex.inv_im,
      h, hDiv, neg_zero, zero_div, sub_zero]
  · rw [nativeBirthColumn_eq_read_iterate D g w L ht]
    exact hRead _ (sourceRemainderEvolution_preserves R good hR (t+1) j (hR t _ (hUnit t)))

end TiltedIsing.Impl.Reference.Packet7R1
