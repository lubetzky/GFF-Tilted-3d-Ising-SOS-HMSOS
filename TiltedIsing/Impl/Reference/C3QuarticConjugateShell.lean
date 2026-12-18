-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticConjugateRestart
public import TiltedIsing.Impl.Reference.C3QuarticConjugateReadout
import all TiltedIsing.Impl.Reference.C3QuarticConjugateVertex
import all TiltedIsing.Impl.Reference.C3QuarticConjugateRestart
import Mathlib.Tactic

/-! # Conjugation of the absorbed C.3 shell using its recomputed scalar ratio -/

public section

namespace TiltedIsing.Impl.Reference

open TwoBlock GMT20Parameters

private theorem shellCovariance_conjugate_reflect (P : GMT20Parameters) {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (j : ℕ) (z : ℂ) :
    let er := packet7C3ModeRelabel packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes hc hL) (Equiv.refl ℤˣ)
    ∀ i, P.shellCovariance c L j (star z) (er i) = -star (P.shellCovariance c L j z i) := by
  intro er i
  obtain ⟨⟨n,w⟩,rfl⟩ := (irEquiv c L).surjective i
  rw [show er (irEquiv c L (n,w)) = irEquiv c L
      (⟨packet7C3ReflectEquiv n.val, (packet7C3ReflectMode_mem_irModes hc hL).2 n.property⟩,w)
    from packet7C3ModeRelabel_apply _ _ _ n w]
  simp only [shellCovariance,
    Equiv.symm_apply_apply, Subtype.coe_mk, dispersion_conjugate_reflect, div_neg,
    absorbedShell, irShell, irCutoff, reflect_planeNorm, Complex.star_def, map_div₀, map_mul,
    map_pow, map_add, map_one, Complex.conj_ofReal]

private theorem shellCovariance_conjugate_exchange (P : GMT20Parameters) (c L : ℝ) (j : ℕ) (z : ℂ) :
    let ek := packet7C3ModeRelabel (Equiv.refl _) (fun _ => Iff.rfl) packet7C3ExchangeChirality
    ∀ i, P.shellCovariance c L j (star z) (ek i) = -star (P.shellCovariance c L j z i) := by
  intro ek i
  obtain ⟨⟨n,w⟩,rfl⟩ := (irEquiv c L).surjective i
  rw [show ek (irEquiv c L (n,w)) = irEquiv c L (n,-w) from
    (packet7C3ModeRelabel_apply _ _ _ n w)]
  exact packet7C3ShellCovariance_exchangeChirality P c L j z n w

private noncomputable def kineticWord (P : GMT20Parameters) (L : ℝ) (z : ℂ)
    (n : ℤ × ℤ) (w : ℤˣ) : ℂ :=
  ((adaptedMode L n).1 : ℂ) * (z * Complex.I * P.sqrtDisc) +
    ((adaptedMode L n).2 : ℂ) * (-z * ((w : ℤ) : ℂ) * P.sqrtDisc)

private theorem kineticWord_conjugate_reflect (P : GMT20Parameters) (L : ℝ) (z : ℂ)
    (n : ℤ × ℤ) (w : ℤˣ) :
    -star (kineticWord P L z n w) = kineticWord P L (star z) (packet7C3ReflectEquiv n) w := by
  unfold kineticWord
  change _ = ((adaptedMode L (packet7C3ReflectMode n)).1 : ℂ) * _ +
    ((adaptedMode L (packet7C3ReflectMode n)).2 : ℂ) * _
  rw [packet7C3AdaptedMode_reflect]
  simp only [star_add, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, star_intCast, Complex.ofReal_neg, Prod.fst, Prod.snd]
  ring

private theorem kineticWord_conjugate_exchange (P : GMT20Parameters) (L : ℝ) (z : ℂ)
    (n : ℤ × ℤ) (w : ℤˣ) :
    -star (kineticWord P L z n w) = kineticWord P L (star z) n (-w) := by
  simp only [kineticWord, Units.val_neg, Int.cast_neg, star_add, star_mul, star_neg, star_intCast,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem conjugateModes_kinetic_of_relabel (P : GMT20Parameters) (c L : ℝ) (z : ℂ)
    (r : Equiv.Perm (ℤ × ℤ)) (hr : ∀ n, r n ∈ irModes c L ↔ n ∈ irModes c L)
    (κ : Equiv.Perm ℤˣ) (h : ∀ n w, -star (kineticWord P L z n w) = kineticWord P L (star z) (r n) (κ w)) :
    let e := packet7C3ModeRelabel r hr κ
    let K (a : ℂ) := localQuadratic c L (fun _ => 0)
      (fun w => (a * Complex.I * P.sqrtDisc, -a * ((w : ℤ) : ℂ) * P.sqrtDisc))
    packet7C3ConjugateModes e (K z) = K (star z) := by
  intro e K
  let W (a : ℂ) (n : ℤ × ℤ) (w : ℤˣ) :=
    kineticWord P L a n w • (phiMode c L true n w * phiMode c L false n w)
  have hW (n : ℤ × ℤ) (w : ℤˣ) :
      packet7C3ConjugateModes e (W z n w) = W (star z) (r n) (κ w) := by
    simp only [W, e, packet7C3ConjugateModes_smul, map_mul, packet7C3ConjugateModes_phiMode,
      Bool.false_eq_true, ite_true, ite_false, neg_smul, one_smul, neg_mul]
    rw [smul_neg, ← neg_smul, h]
  have hK (a : ℂ) : K a = ((L : ℂ)^2)⁻¹ • ∑ n ∈ irModes c L, ∑ w : ℤˣ, W a n w := by
    simp only [K, localQuadratic, zero_add, W, kineticWord]
  rw [hK, hK]
  simp only [packet7C3ConjugateModes_smul, star_inv₀, star_pow, Complex.star_def, Complex.conj_ofReal,
    map_sum, hW]
  congr 1
  apply Finset.sum_bij' (fun n _ => r n) (fun n _ => r.symm n)
  · exact fun n hn => (hr n).2 hn
  · intro n hn
    exact (hr (r.symm n)).1 (by rwa [r.apply_symm_apply])
  · exact fun n _ => r.symm_apply_apply n
  · exact fun n _ => r.apply_symm_apply n
  · intro n _
    exact Fintype.sum_equiv κ _ _ (fun _ => rfl)

/-- A relabelling that intertwines the dressed covariance and subtracted
kinetic jet conjugates the complete absorbed step, with the actual scalar ratio. -/
private theorem conjugateModes_nativeShell_of_relabel (P : GMT20Parameters) (c L : ℝ) (j : ℕ)
    (z : ℂ) (V : Alg (irDim c L))
    (r : Equiv.Perm (ℤ × ℤ)) (hr : ∀ n, r n ∈ irModes c L ↔ n ∈ irModes c L)
    (κ : Equiv.Perm ℤˣ)
    (hC : ∀ i, P.shellCovariance c L j (star z) (packet7C3ModeRelabel r hr κ i) =
      -star (P.shellCovariance c L j z i))
    (hK : ∀ n w, -star (kineticWord P L z n w) = kineticWord P L (star z) (r n) (κ w)) :
    let e := packet7C3ModeRelabel r hr κ
    packet7C3ConjugateModes e (logNormalized (partialWick (P.shellCovariance c L j z)
      (expTrunc (substitute (gmt20NativeShellInput P c L z V))))) =
    logNormalized (partialWick (P.shellCovariance c L j (star z))
      (expTrunc (substitute (gmt20NativeShellInput P c L (star z) (packet7C3ConjugateModes e V))))) := by
  intro e
  rw [packet7C3ConjugateModes_logNormalized, packet7C3ConjugateModes_partialWick _ _ _ hC,
    packet7C3ConjugateModes_expTrunc, packet7C3ConjugateModes_substitute]
  unfold gmt20NativeShellInput
  simp only [packet7C3ConjugateModes_rescaleEven, star_inv₀, star_add, star_one, map_sub]
  rw [conjugateModes_kinetic_of_relabel P c L z r hr κ hK]

theorem packet7C3ConjugateModes_nativeShell_reflect (P : GMT20Parameters) {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (j : ℕ) (z : ℂ) (V : Alg (irDim c L)) :
    let er := packet7C3ModeRelabel packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes hc hL) (Equiv.refl ℤˣ)
    packet7C3ConjugateModes er (logNormalized (partialWick (P.shellCovariance c L j z)
      (expTrunc (substitute (gmt20NativeShellInput P c L z V))))) =
    logNormalized (partialWick (P.shellCovariance c L j (star z))
      (expTrunc (substitute (gmt20NativeShellInput P c L (star z) (packet7C3ConjugateModes er V))))) :=
  conjugateModes_nativeShell_of_relabel P c L j z V _ _ _
    (shellCovariance_conjugate_reflect P hc hL j z) (kineticWord_conjugate_reflect P L z)

theorem packet7C3ConjugateModes_nativeShell_exchange (P : GMT20Parameters) (c L : ℝ)
    (j : ℕ) (z : ℂ) (V : Alg (irDim c L)) :
    let ek := packet7C3ModeRelabel (Equiv.refl _) (fun _ => Iff.rfl) packet7C3ExchangeChirality
    packet7C3ConjugateModes ek (logNormalized (partialWick (P.shellCovariance c L j z)
      (expTrunc (substitute (gmt20NativeShellInput P c L z V))))) =
    logNormalized (partialWick (P.shellCovariance c L j (star z))
      (expTrunc (substitute (gmt20NativeShellInput P c L (star z) (packet7C3ConjugateModes ek V))))) :=
  conjugateModes_nativeShell_of_relabel P c L j z V _ _ _
    (shellCovariance_conjugate_exchange P c L j z) (kineticWord_conjugate_exchange P L z)

end TiltedIsing.Impl.Reference
