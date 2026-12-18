-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVNativeHaarProjection
import TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import Mathlib.Tactic

/-! # Momentum selection for the restored UV Fourier test -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference.GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51

/-- The common translation of an even field word with periodic sources
has Haar mass equal to the original torus area exactly at zero total momentum. -/
theorem packet9UV_haarFourierMean_eq {f m : ℕ} (hf : Even f)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (n : Fin f → ℤ × ℤ) (b : Fin f → Bool) (v : Fin m → ℤ × ℤ) :
    let q := fun i => if b i then adaptedMode L (n i) else -adaptedMode L (n i)
    let p : Fin m → ℝ × ℝ := fun i => (2*Real.pi/L*(v i).1, 2*Real.pi/L*(v i).2)
    let k := Sum.elim q p
    let phase := fun x : (Fin f ⊕ Fin m) → ℝ × ℝ => Complex.exp
      (Complex.I * ((∑ i, ((k i).1 * (x i).1 + (k i).2 * (x i).2) : ℝ) : ℂ))
    (∫ t : ReferenceUVSquareTorus L, phase (fun _ => referenceUV_squareCellLift L t)) =
      if (∑ i, q i) + (∑ j, p j) = 0 then (L : ℂ)^2 else 0 := by
  obtain ⟨d, rfl⟩ := hf
  intro q p k phase
  let a (i : Fin (d + d)) : ℤ × ℤ := if b i then n i else (-(n i).1-1, -(n i).2-1)
  have hq (i : Fin (d + d)) : q i = adaptedMode L (a i) := by
    by_cases hb : b i
    · simp [q, a, hb]
    · simp only [q, a, hb, adaptedMode, Prod.neg_mk]
      apply Prod.ext <;> push_cast <;> ring
  let A : ℤ × ℤ :=
    (-(∑ i, (a i).1) - (∑ j, (v j).1) - d,
      -(∑ i, (a i).2) - (∑ j, (v j).2) - d)
  let k₀ := (∑ i, q i) + (∑ j, p j)
  have hk : k₀ = (-(2*Real.pi/L*(A.1 : ℝ)), -(2*Real.pi/L*(A.2 : ℝ))) := by
    apply Prod.ext
    · simp only [k₀, hq, Prod.fst_add, Prod.fst_sum, adaptedMode, p, A, Int.cast_sub,
        Int.cast_neg, Int.cast_sum, Int.cast_natCast, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]
      ring
    · simp only [k₀, hq, Prod.snd_add, Prod.snd_sum, adaptedMode, p, A, Int.cast_sub,
        Int.cast_neg, Int.cast_sum, Int.cast_natCast, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]
      ring
  have hs : (2 * Real.pi / L) ≠ 0 := by positivity
  have hz : k₀ = 0 ↔ A = 0 := by
    rw [hk, Prod.ext_iff, Prod.ext_iff]
    simp [hs]
  have hphase (y : ℝ × ℝ) : phase (fun _ => y) = referenceDensityTorusDifferencePhase L y A := by
    have hsum : (∑ i, ((k i).1 * y.1 + (k i).2 * y.2)) = k₀.1 * y.1 + k₀.2 * y.2 := by
      simp only [k, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, k₀,
        Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Finset.sum_add_distrib,
        ← Finset.sum_mul]
    unfold phase referenceDensityTorusDifferencePhase
    rw [hsum, hk]
    congr 1
    push_cast
    ring
  have heq (t : ReferenceUVSquareTorus L) :
      phase (fun _ => referenceUV_squareCellLift L t) = referenceUV_densityPhase L A t := by
    rw [hphase, ← referenceUV_densityPhase_toSquareTorus, referenceUV_squareCellLift_quotient]
  simp_rw [heq]
  change (∫ t : ReferenceUVSquareTorus L, referenceUV_densityPhase L A t) = if k₀ = 0 then _ else _
  simp [referenceUV_densityPhase_integral, hz]

end TiltedIsing.Impl.RG.Weak51
