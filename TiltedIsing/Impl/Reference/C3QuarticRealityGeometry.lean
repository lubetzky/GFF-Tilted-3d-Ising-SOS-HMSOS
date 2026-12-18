-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceR1Candidate
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import all TiltedIsing.Impl.Reference.GMT20UVVertexComparison
import Mathlib.Tactic

/-! # Conjugation and chirality reflection in the continuum restart -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open GMT20Parameters
open scoped ComplexConjugate

/-- Reflect the second coordinate of an antiperiodic mode. -/
@[expose] def packet7C3ReflectMode (n : ℤ × ℤ) : ℤ × ℤ := (n.1,-n.2-1)

theorem packet7C3ReflectMode_involutive : Function.Involutive packet7C3ReflectMode := by
  intro n
  simp [packet7C3ReflectMode]

/-- The reflected mode has the same first momentum component and
opposite second component. -/
theorem packet7C3AdaptedMode_reflect (L : ℝ) (n : ℤ × ℤ) :
    adaptedMode L (packet7C3ReflectMode n) = ((adaptedMode L n).1,-(adaptedMode L n).2) := by
  apply Prod.ext
  · rfl
  · simp only [adaptedMode, packet7C3ReflectMode, Int.cast_sub, Int.cast_neg, Int.cast_one]
    ring

/-- Reflection preserves the retained antiperiodic ball, including the
finite integer carrier used to represent it. -/
theorem packet7C3ReflectMode_mem_irModes {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    {n : ℤ × ℤ} : packet7C3ReflectMode n ∈ irModes c L ↔ n ∈ irModes c L := by
  have h (k : ℤ × ℤ) (hk : k ∈ irModes c L) : packet7C3ReflectMode k ∈ irModes c L := by
    by_contra hnot
    have hnorm := le_planeNorm_of_not_mem_irModes hc hL hnot
    rw [packet7C3AdaptedMode_reflect] at hnorm
    have he (q : ℝ × ℝ) : planeNorm (q.1,-q.2) = planeNorm q := by simp [planeNorm]
    rw [he] at hnorm
    exact (not_lt_of_ge hnorm) ((Finset.mem_filter.mp hk).2)
  exact ⟨fun hn => packet7C3ReflectMode_involutive n ▸ h _ hn, h n⟩

/-- The actual adapted dispersion is unchanged by reflecting the
second momentum coordinate and swapping the chiralities together. -/
theorem packet7C3Dispersion_reflectMode (P : GMT20Parameters) (L : ℝ)
    (n : ℤ × ℤ) (w : ℤˣ) :
    P.dispersion (-w) (P.modeMomentum L (packet7C3ReflectMode n)) =
      P.dispersion w (P.modeMomentum L n) := by
  simp only [modeMomentum, dispersion_chart, packet7C3AdaptedMode_reflect, Units.val_neg,
    Int.cast_neg, Complex.ofReal_neg, neg_mul_neg]

/-- Exchanging chiralities at fixed momentum is negative complex
conjugation of the adapted dispersion. -/
theorem packet7C3Dispersion_exchangeChirality (P : GMT20Parameters) (L : ℝ)
    (n : ℤ × ℤ) (w : ℤˣ) :
    P.dispersion (-w) (P.modeMomentum L n) = -star (P.dispersion w (P.modeMomentum L n)) := by
  simp only [modeMomentum, dispersion_chart, Units.val_neg, Int.cast_neg, star_mul, star_add,
    star_neg, star_intCast, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- The radial bare transfer is real at each adapted momentum. -/
theorem packet7C3Potential_fourier_star (V : GMT20NativePotential) (q : ℝ × ℝ) :
    star (V.fourier q) = V.fourier q := by
  conv_rhs => rw [← nativePotential_fourier_neg V q]
  change conj (V.fourier q) = V.fourier (-q)
  unfold GMT20NativePotential.fourier
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I, dot,
    Prod.fst_neg, Prod.snd_neg]
  push_cast
  congr 2
  ring

/-- The radial bare potential also has the same transfer under
reflection of the second momentum coordinate. -/
theorem packet7C3Potential_fourier_reflect (V : GMT20NativePotential) (q : ℝ × ℝ) :
    V.fourier (q.1,-q.2) = V.fourier q := by
  let e := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  have he : MeasurePreserving e :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg _)
  unfold GMT20NativePotential.fourier
  rw [← he.integral_comp' (f := e)]
  apply integral_congr_ae
  filter_upwards [] with x
  have hx : e x = (x.1,-x.2) := rfl
  have hV : V.toFun (e x) = V.toFun x := V.radial _ _ (by rw [hx]; simp [planeNorm])
  have hd : dot (q.1,-q.2) (e x) = dot q x := by rw [hx]; simp [dot]
  rw [hV, hd]

/-- Under the chiral exchange, the UV covariance is the negative of
its complex conjugate at the same mode. -/
theorem packet7C3UVCovariance_exchangeChirality (P : GMT20Parameters)
    (χ : GMT20NativeUVProfile) (c L : ℝ) (N : ℤ)
    (n : {n : ℤ × ℤ // n ∈ irModes (gmt20NativeUVRadius N) L}) (w : ℤˣ) :
    let e := irEquiv (gmt20NativeUVRadius N) L
    gmt20NativeUVCovariance P χ c L N (e (n,-w)) =
      -star (gmt20NativeUVCovariance P χ c L N (e (n,w))) := by
  intro e
  simp only [gmt20NativeUVCovariance, e, Equiv.symm_apply_apply, packet7C3Dispersion_exchangeChirality,
    div_neg, Complex.star_def, map_div₀, map_mul, map_pow, Complex.conj_ofReal]

/-- The same involution on a dressed shell exchanges the chiral
covariances and conjugates the supplied scalar kinetic ratio. -/
theorem packet7C3ShellCovariance_exchangeChirality (P : GMT20Parameters)
    (c L : ℝ) (j : ℕ) (z : ℂ) (n : {n : ℤ × ℤ // n ∈ irModes c L}) (w : ℤˣ) :
    let e := irEquiv c L
    P.shellCovariance c L j (star z) (e (n,-w)) =
      -star (P.shellCovariance c L j z (e (n,w))) := by
  intro e
  simp only [shellCovariance, e, Equiv.symm_apply_apply, packet7C3Dispersion_exchangeChirality,
    div_neg, absorbedShell, Complex.star_def, map_div₀, map_mul, map_pow, map_add, map_one,
    Complex.conj_ofReal]

private theorem packet7C3PlaneNorm_reflectMode (L : ℝ) (n : ℤ × ℤ) :
    planeNorm (adaptedMode L (packet7C3ReflectMode n)) = planeNorm (adaptedMode L n) := by
  rw [packet7C3AdaptedMode_reflect]
  simp [planeNorm]

/-- The UV covariance is invariant under linear chirality exchange
together with reflection of the second momentum coordinate. -/
theorem packet7C3UVCovariance_reflectMode (P : GMT20Parameters)
    (χ : GMT20NativeUVProfile) (c L : ℝ) (N : ℤ) (hL : 0 < L)
    (n : {n : ℤ × ℤ // n ∈ irModes (gmt20NativeUVRadius N) L}) (w : ℤˣ) :
    let b := gmt20NativeUVRadius N
    let e := irEquiv b L
    let n' : {n : ℤ × ℤ // n ∈ irModes b L} :=
      ⟨packet7C3ReflectMode n.val,
        (packet7C3ReflectMode_mem_irModes (by change 0 < (2 : ℝ)^(N+1); positivity) hL).2 n.property⟩
    gmt20NativeUVCovariance P χ c L N (e (n',-w)) =
      gmt20NativeUVCovariance P χ c L N (e (n,w)) := by
  intro b e n'
  simp only [gmt20NativeUVCovariance, e, b, Equiv.symm_apply_apply, n', packet7C3Dispersion_reflectMode,
    GMT20NativeUVProfile.cutoff, chartInv_modeMomentum, irCutoff, packet7C3PlaneNorm_reflectMode]

/-- At each absorbed shell the linear chirality reflection preserves
the dressed covariance for any supplied kinetic ratio. -/
theorem packet7C3ShellCovariance_reflectMode (P : GMT20Parameters)
    (c L : ℝ) (hc : 0 < c) (hL : 0 < L) (j : ℕ) (z : ℂ)
    (n : {n : ℤ × ℤ // n ∈ irModes c L}) (w : ℤˣ) :
    let e := irEquiv c L
    let n' : {n : ℤ × ℤ // n ∈ irModes c L} :=
      ⟨packet7C3ReflectMode n.val, (packet7C3ReflectMode_mem_irModes hc hL).2 n.property⟩
    P.shellCovariance c L j z (e (n',-w)) = P.shellCovariance c L j z (e (n,w)) := by
  intro e n'
  simp only [shellCovariance, e, Equiv.symm_apply_apply, n', packet7C3Dispersion_reflectMode,
    absorbedShell, irShell, irCutoff, packet7C3PlaneNorm_reflectMode]

end TiltedIsing.Impl.Reference
