-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVFixedPeriod
public import TiltedIsing.Impl.Reference.GMT20UVKineticPairing
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic

/-! # The quadratic Fourier coefficient of the finite ultraviolet block -/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann MeasureTheory

private noncomputable def probeAmplitude (P : GMT20Parameters) (L : ℝ) (n : ℤ × ℤ)
    (b : Bool) (x : ℝ × ℝ) : ℂ :=
  (if b then -(Real.sqrt P.sqrtDisc : ℂ) else (Real.sqrt P.sqrtDisc : ℂ)) *
    ((L : ℂ)^2)⁻¹ * Complex.exp (referenceDensityTorusRawFourierPhase L n (if b then x else -x))

private theorem retainedPositionProbe_apply (P : GMT20Parameters) (L : ℝ) (n : ℤ × ℤ)
    (hn : n ∈ irModes 2 L) (a : Bool × Bool) (p : Bool) (x : ℝ × ℝ) :
    gmt20NativeUVRetainedPositionProbe P L a x (phiIdx (irEquiv 2 L (⟨n, hn⟩, 1)) p) =
      if a.1 = true ∧ p = !a.2 then probeAmplitude P L n a.2 x else 0 := by
  classical
  unfold gmt20NativeUVRetainedPositionProbe
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, phiIdx_inj,
    EmbeddingLike.apply_eq_iff_eq, mul_ite, mul_one, mul_zero]
  by_cases hp : p = (!a.2)
  · simp only [hp, eq_self, and_true, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, decide_true]
    rcases a with ⟨c, b⟩
    cases c <;> cases b <;> simp [probeAmplitude] <;> ring
  · simp [hp]

private theorem rawPhase_mul_opposite (L : ℝ) (n : ℤ × ℤ) (x y : ℝ × ℝ) :
    Complex.exp (referenceDensityTorusRawFourierPhase L n x) *
      Complex.exp (referenceDensityTorusRawFourierPhase L n (-y)) =
        twoPointFourierPhase (adaptedMode L n) (y-x) := by
  rw [← Complex.exp_add]
  congr 1
  have hm : referenceDensityShellMomentum L n = adaptedMode L n := rfl
  simp only [referenceDensityTorusRawFourierPhase, hm, dot,
    Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

private theorem exteriorCoord_pair {d k : ℕ} (hk : k = 2*d)
    {t₁ t₂ : Fin k} (h : t₁ < t₂) (u v : Fin k → ℂ) :
    (Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin k))).coord {t₁,t₂}
      (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v) =
      u t₁ * v t₂ - u t₂ * v t₁ := by
  subst k
  exact coord_pair_ι_mul_ι h u v

private theorem nativeExteriorCoord_pair {m : ℕ} (j : Fin m) (u v : Gen m) :
    (basis m).coord {phiIdx j false, phiIdx j true}
      (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v) =
      u (phiIdx j false) * v (phiIdx j true) - u (phiIdx j true) * v (phiIdx j false) :=
  exteriorCoord_pair (d := 2*m) (by omega) (phiIdx_false_lt_true j) u v

/-- The ordered minus-plus coordinate selects the two compatible labelled
allocations of the external fields and gives opposite signs to their tests.
The factor (L^4) removes the two inverse Fourier volume factors. -/
theorem gmt20NativeUVRetainedPositionProbe_quadratic
    (P : GMT20Parameters) {L : ℝ} (hL : 0 < L) (n : ℤ × ℤ) (hn : n ∈ irModes 2 L)
    (a b : Bool × Bool) (x y : ℝ × ℝ) :
    let j := irEquiv 2 L (⟨n, hn⟩, (1 : ℤˣ))
    (-((L : ℂ)^4)) * (basis _).coord {phiIdx j false, phiIdx j true}
      (ExteriorAlgebra.ι ℂ (gmt20NativeUVRetainedPositionProbe P L a x) *
        ExteriorAlgebra.ι ℂ (gmt20NativeUVRetainedPositionProbe P L b y)) =
      (P.sqrtDisc : ℂ) *
        (if a = (true, true) ∧ b = (true, false) then
          twoPointFourierPhase (adaptedMode L n) (y-x)
        else if a = (true, false) ∧ b = (true, true) then
          -(twoPointFourierPhase (adaptedMode L n) (x-y))
        else 0) := by
  intro j
  rw [nativeExteriorCoord_pair]
  dsimp only [j]
  simp only [retainedPositionProbe_apply]
  have hs : (Real.sqrt P.sqrtDisc : ℂ) * (Real.sqrt P.sqrtDisc : ℂ) = (P.sqrtDisc : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt P.sqrtDisc_pos.le]
  have hlc := Complex.ofReal_ne_zero.mpr hL.ne'
  have hscale (e f : ℂ) :
      (L : ℂ)^4 * ((Real.sqrt P.sqrtDisc : ℂ) * ((L : ℂ)^2)⁻¹ * e *
        ((Real.sqrt P.sqrtDisc : ℂ) * ((L : ℂ)^2)⁻¹ * f)) =
        (P.sqrtDisc : ℂ) * (e * f) := by
    calc
      _ = ((Real.sqrt P.sqrtDisc : ℂ) * (Real.sqrt P.sqrtDisc : ℂ)) * (e * f) := by
        field_simp
      _ = _ := by rw [hs]
  rcases a with ⟨c, p⟩
  rcases b with ⟨d, q⟩
  cases c <;> cases d <;> cases p <;> cases q <;>
    simp [probeAmplitude, ← rawPhase_mul_opposite]
  · linear_combination (norm := ring_nf) hscale
      (Complex.exp (referenceDensityTorusRawFourierPhase L n y))
      (Complex.exp (referenceDensityTorusRawFourierPhase L n (-x)))
  · linear_combination (norm := ring_nf) hscale
      (Complex.exp (referenceDensityTorusRawFourierPhase L n x))
      (Complex.exp (referenceDensityTorusRawFourierPhase L n (-y)))

end TiltedIsing.Impl.Reference

