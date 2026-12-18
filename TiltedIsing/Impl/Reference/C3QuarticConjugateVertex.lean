-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticConjugateUV
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import all TiltedIsing.Impl.Reference.GMT20UVVertexComparison
import Mathlib.Tactic

/-! # The two conjugate symmetries of the bare C.3 vertex -/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock
open scoped ComplexConjugate

/-- The horizontal reflection on the integer antiperiodic momentum indices. -/
@[expose] def packet7C3ReflectEquiv : Equiv.Perm (ℤ × ℤ) :=
  packet7C3ReflectMode_involutive.toPerm

/-- Interchange the two chiralities while retaining the momentum. -/
@[expose] def packet7C3ExchangeChirality : Equiv.Perm ℤˣ :=
  (show Function.Involutive (fun w : ℤˣ => -w) from neg_neg).toPerm

private theorem reflect_balance (a d k : ℤ × ℤ) :
    packet7C3ReflectEquiv (a-d+k) =
      packet7C3ReflectEquiv a - packet7C3ReflectEquiv d + packet7C3ReflectEquiv k := by
  change packet7C3ReflectMode (a-d+k) =
    packet7C3ReflectMode a - packet7C3ReflectMode d + packet7C3ReflectMode k
  apply Prod.ext <;> simp [packet7C3ReflectMode] <;> ring

private theorem sum_reflect_modes {A : Type*} [AddCommMonoid A] {b L : ℝ}
    (hb : 0 < b) (hL : 0 < L) (F : ℤ × ℤ → A) :
    (∑ n ∈ irModes b L, F (packet7C3ReflectEquiv n)) = ∑ n ∈ irModes b L, F n := by
  apply Finset.sum_bij' (fun n _ => packet7C3ReflectMode n) (fun n _ => packet7C3ReflectMode n)
  · exact fun n hn => (packet7C3ReflectMode_mem_irModes hb hL).2 hn
  · exact fun n hn => (packet7C3ReflectMode_mem_irModes hb hL).2 hn
  · exact fun n _ => packet7C3ReflectMode_involutive n
  · exact fun n _ => packet7C3ReflectMode_involutive n
  · intros
    rfl

private theorem reflect_planeNorm (L : ℝ) (n : ℤ × ℤ) :
    planeNorm (adaptedMode L (packet7C3ReflectEquiv n)) = planeNorm (adaptedMode L n) := by
  change planeNorm (adaptedMode L (packet7C3ReflectMode n)) = _
  rw [packet7C3AdaptedMode_reflect]
  simp [planeNorm]

private theorem reflectUV_cutoff (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (L : ℝ) (N : ℤ) (n : ℤ × ℤ) :
    χ.cutoff P L N (packet7C3ReflectEquiv n) = χ.cutoff P L N n := by
  simp only [GMT20NativeUVProfile.cutoff, chartInv_modeMomentum, reflect_planeNorm]

theorem packet7C3ConjugateModes_uvVertex_reflect (P : GMT20Parameters)
    (χ : GMT20NativeUVProfile) (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (hL : 0 < L) (N : ℤ) :
    let b := gmt20NativeUVRadius N
    let hb : 0 < b := by change 0 < (2 : ℝ)^(N+1); positivity
    let e := packet7C3ModeRelabel packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes hb hL) (Equiv.refl ℤˣ)
    packet7C3ConjugateModes e (gmt20NativeUVVertex P χ v g L N) =
      gmt20NativeUVVertex P χ v (star g) L N := by
  classical
  intro b hb e
  let R := packet7C3ReflectEquiv
  let F (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) := if χ.cutoff P L N n = 0 then 0 else phiMode b L p n w
  have hF (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      packet7C3ConjugateModes e (F p n w) =
        (if p then (-1 : ℂ) else 1) • F p (R n) w := by
    by_cases h : χ.cutoff P L N n = 0
    · simp only [F, R, reflectUV_cutoff, h, ite_true, map_zero, smul_zero]
    · simp only [F, R, reflectUV_cutoff, h, ite_false]
      exact packet7C3ConjugateModes_phiMode R
        (fun _ => packet7C3ReflectMode_mem_irModes hb hL) (Equiv.refl ℤˣ) p n w
  have hv (a d : ℤ × ℤ) :
      v.fourier (adaptedMode L a - adaptedMode L d) =
        v.fourier (adaptedMode L (R a) - adaptedMode L (R d)) := by
    change _ = v.fourier (adaptedMode L (packet7C3ReflectMode a) -
      adaptedMode L (packet7C3ReflectMode d))
    rw [packet7C3AdaptedMode_reflect, packet7C3AdaptedMode_reflect, ← packet7C3Potential_fourier_reflect]
    congr 1
    apply Prod.ext <;> simp <;> ring
  let S := irModes b L
  let T (a d k : ℤ × ℤ) := v.fourier (adaptedMode L a - adaptedMode L d) •
    (F true a 1 * F false d 1 * F true k (-1) * F false (a-d+k) (-1))
  have hT (a d k : ℤ × ℤ) :
      packet7C3ConjugateModes e (T a d k) = T (R a) (R d) (R k) := by
    simp only [T, packet7C3ConjugateModes_smul, packet7C3Potential_fourier_star, map_mul, hF,
      Bool.false_eq_true, ite_false, ite_true, one_smul, neg_smul, neg_mul, mul_neg, neg_neg,
      R, reflect_balance]
    rw [hv]
  change packet7C3ConjugateModes e ((g / (L : ℂ)^6) • ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, T a d k) =
    (star g / (L : ℂ)^6) • ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, T a d k
  simp only [packet7C3ConjugateModes_smul, star_div₀, star_pow, Complex.star_def,
    Complex.conj_ofReal, map_sum, hT]
  apply congrArg ((conj g / (L : ℂ)^6) • ·)
  rw [sum_reflect_modes hb hL (fun a => ∑ d ∈ S, ∑ k ∈ S, T a (R d) (R k))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_reflect_modes hb hL (fun d => ∑ k ∈ S, T a d (R k))]
  exact Finset.sum_congr rfl fun d _ => sum_reflect_modes hb hL (T a d)

private theorem swap_phi_pairs {m : ℕ} (a d k l : Fin (4*m)) :
    gen a * gen d * gen k * gen l = gen k * gen l * gen a * gen d := by
  have move (i j v : Fin (4*m)) : gen i * (gen j * gen v) = (gen j * gen v) * gen i := by
    rw [← mul_assoc, gen_anticomm i j, neg_mul, mul_assoc, gen_anticomm i v, mul_neg, neg_neg, mul_assoc]
  calc
    gen a * gen d * gen k * gen l = gen a * (gen d * (gen k * gen l)) := by simp [mul_assoc]
    _ = gen a * ((gen k * gen l) * gen d) := by rw [move d k l]
    _ = gen k * gen l * gen a * gen d := by rw [← mul_assoc, move a k l]

private theorem swap_uv_field_pairs (b L : ℝ)
    (a d k l : {n // n ∈ irModes b L}) (A D K H : Prop)
    [Decidable A] [Decidable D] [Decidable K] [Decidable H] :
    (if A then 0 else phiMode b L true a.val (-1)) *
      (if D then 0 else phiMode b L false d.val (-1)) *
      (if K then 0 else phiMode b L true k.val 1) *
      (if H then 0 else phiMode b L false l.val 1) =
    (if K then 0 else phiMode b L true k.val 1) *
      (if H then 0 else phiMode b L false l.val 1) *
      (if A then 0 else phiMode b L true a.val (-1)) *
      (if D then 0 else phiMode b L false d.val (-1)) := by
  by_cases ha : A
  · simp only [ha, ite_true, zero_mul, mul_zero]
  by_cases hd : D
  · simp only [hd, ite_true, zero_mul, mul_zero]
  by_cases hk : K
  · simp only [hk, ite_true, zero_mul, mul_zero]
  by_cases hh : H
  · simp only [hh, ite_true, zero_mul, mul_zero]
  simp only [ha, hd, hk, hh, ite_false, phiMode, dite_eq_left a.property, dite_eq_left d.property,
    dite_eq_left k.property, dite_eq_left l.property, phi]
  exact swap_phi_pairs _ _ _ _

theorem packet7C3ConjugateModes_uvVertex_exchange (P : GMT20Parameters)
    (χ : GMT20NativeUVProfile) (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (N : ℤ) :
    let b := gmt20NativeUVRadius N
    let e := packet7C3ModeRelabel (Equiv.refl _) (fun _ => Iff.rfl) packet7C3ExchangeChirality
    packet7C3ConjugateModes e (gmt20NativeUVVertex P χ v g L N) =
      gmt20NativeUVVertex P χ v (star g) L N := by
  classical
  intro b e
  let S := irModes b L
  let F (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) := if χ.cutoff P L N n = 0 then 0 else phiMode b L p n w
  have hF (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      packet7C3ConjugateModes e (F p n w) = (if p then (-1 : ℂ) else 1) • F p n (-w) := by
    by_cases h : χ.cutoff P L N n = 0
    · simp only [F, h, ite_true, map_zero, smul_zero]
    · simp only [F, h, ite_false]
      exact packet7C3ConjugateModes_phiMode (Equiv.refl _) (fun _ => Iff.rfl)
        packet7C3ExchangeChirality p n w
  let T (a d k l : ℤ × ℤ) := if l = a - d + k then
    v.fourier (adaptedMode L a - adaptedMode L d) •
      (F true a 1 * F false d 1 * F true k (-1) * F false l (-1)) else 0
  have hT (a d k l : ℤ × ℤ) (ha : a ∈ S) (hd : d ∈ S) (hk : k ∈ S) (hl : l ∈ S) :
      packet7C3ConjugateModes e (T a d k l) = T k l a d := by
    have hb : l = a - d + k ↔ d = k - l + a := by
      constructor <;> intro h <;> rw [h] <;> abel
    by_cases h : l = a - d + k
    · have hkl : adaptedMode L k - adaptedMode L l = -(adaptedMode L a - adaptedMode L d) := by
        rw [h]
        apply Prod.ext <;> simp [adaptedMode] <;> ring
      simp only [T, ite_eq_left h, ite_eq_left (hb.mp h), packet7C3ConjugateModes_smul,
        packet7C3Potential_fourier_star, hkl, nativePotential_fourier_neg, map_mul, hF,
        Bool.false_eq_true, ite_true, ite_false, one_smul, neg_smul, neg_mul, mul_neg, neg_neg]
      have hs := swap_uv_field_pairs b L ⟨a,ha⟩ ⟨d,hd⟩ ⟨k,hk⟩ ⟨l,hl⟩
        (χ.cutoff P L N a = 0) (χ.cutoff P L N d = 0) (χ.cutoff P L N k = 0) (χ.cutoff P L N l = 0)
      change F true a (-1) * F false d (-1) * F true k 1 * F false l 1 =
        F true k 1 * F false l 1 * F true a (-1) * F false d (-1) at hs
      rw [hs]
    · simp only [T, ite_eq_right h, ite_eq_right (fun hd => h (hb.mpr hd)), map_zero]
  rw [packet7C3UVVertex_eq_conservingSum, packet7C3UVVertex_eq_conservingSum]
  change packet7C3ConjugateModes e ((g / (L : ℂ)^6) •
      ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, ∑ l ∈ S, T a d k l) =
    (star g / (L : ℂ)^6) • ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, ∑ l ∈ S, T a d k l
  simp only [packet7C3ConjugateModes_smul, star_div₀, star_pow, Complex.star_def, Complex.conj_ofReal, map_sum]
  apply congrArg ((conj g / (L : ℂ)^6) • ·)
  calc
    _ = ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, ∑ l ∈ S, T k l a d :=
      Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun d hd =>
        Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => hT a d k l ha hd hk hl
    _ = _ := by
      let B := S ×ˢ S
      let U (x y : (ℤ × ℤ) × (ℤ × ℤ)) : Alg (irDim b L) := T x.1 x.2 y.1 y.2
      calc
        _ = ∑ x ∈ B, ∑ y ∈ B, U y x := by
          simp only [B, U, Finset.sum_product]
        _ = ∑ x ∈ B, ∑ y ∈ B, U x y :=
          Finset.sum_comm (s := B) (t := B) (f := fun x y => U y x)
        _ = _ := by simp only [B, U, Finset.sum_product]

end TiltedIsing.Impl.Reference
