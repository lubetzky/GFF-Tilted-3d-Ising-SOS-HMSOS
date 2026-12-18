-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowLiftProofs
import Mathlib.Tactic

/-! # Finite-window covariance Gram representation

The finite native covariance is a finite Fourier sum. Masking the two Gram vectors by chirality
gives its cross-chirality zero, and the Fourier weights are summable over the finite active mode
set. This is the first estimate in the BBF coefficient-bridge route (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]).
-/

@[expose] public section

open Classical
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.RG.Weak51.FiniteWindow
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private abbrev NativeGramSpace (w : Window) :=
  EuclideanSpace ℂ (Fin (irDim (gmt20NativeUVRadius (w.M : ℤ)) w.L))

private def nativeGramActive (w : Window) (b : Bool)
    (i : Fin (irDim (gmt20NativeUVRadius (w.M : ℤ)) w.L)) : Prop :=
  let a := (irEquiv (gmt20NativeUVRadius (w.M : ℤ)) w.L).symm i
  decide (a.2 = 1) = b ∧
    packet7C3UVProfile.cutoff (packet7C3Parameters w.D) w.L (w.M : ℤ) a.1.1 ≠ 0

private noncomputable def nativeGramWeight (w : Window)
    (i : Fin (irDim (gmt20NativeUVRadius (w.M : ℤ)) w.L)) : ℂ :=
  (w.L : ℂ)⁻¹ ^ 4 * gmt20NativeUVCovariance (packet7C3Parameters w.D)
    packet7C3UVProfile (packet7InitialRadius w.D) w.L (w.M : ℤ) i

private noncomputable def nativeGramU (w : Window) (b : Bool) (x : ℝ × ℝ) :
    NativeGramSpace w := WithLp.toLp 2 fun i =>
    let a := (irEquiv (gmt20NativeUVRadius (w.M : ℤ)) w.L).symm i
    if decide (a.2 = 1) = b ∧
        packet7C3UVProfile.cutoff (packet7C3Parameters w.D) w.L (w.M : ℤ) a.1.1 ≠ 0 then
      Complex.exp (Complex.I * (dot (adaptedMode w.L a.1.1) x : ℂ))
    else 0

private noncomputable def nativeGramV (w : Window) (b : Bool) (x : ℝ × ℝ) :
    NativeGramSpace w := WithLp.toLp 2 fun i =>
    let a := (irEquiv (gmt20NativeUVRadius (w.M : ℤ)) w.L).symm i
    if decide (a.2 = 1) = b ∧
        packet7C3UVProfile.cutoff (packet7C3Parameters w.D) w.L (w.M : ℤ) a.1.1 ≠ 0 then
      nativeGramWeight w i * Complex.exp (Complex.I * (dot (adaptedMode w.L a.1.1) x : ℂ))
    else 0

private theorem norm_euclideanSpace_le_sum_components {d : ℕ}
    (v : EuclideanSpace ℂ (Fin d)) :
    ‖v‖ ≤ ∑ i, ‖v i‖ := by
  let g : Fin d → EuclideanSpace ℂ (Fin d) := fun i => PiLp.single 2 i (v i)
  have hv : v = ∑ i : Fin d, g i := by
    ext i
    simp [g]
  have htriangle :
      ‖∑ i : Fin d, g i‖ ≤ ∑ i : Fin d, ‖g i‖ := by
    exact norm_sum_le _ _
  calc
    ‖v‖ = ‖∑ i : Fin d, g i‖ := congrArg norm hv
    _ ≤ ∑ i : Fin d, ‖g i‖ := htriangle
    _ = ∑ i : Fin d, ‖v i‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [g]

/-- The actual finite-window native line has uniformly bounded cross-Gram vectors. The common
bound may depend on the fixed finite window, but is independent of both spatial arguments and the
coefficient order. -/
theorem nativeLine_has_uniform_gram_bound (w : Window) :
    ∃ R : ℝ, 1 ≤ R ∧
      ∃ U V : Bool → ℝ × ℝ →
        EuclideanSpace ℂ (Fin (irDim (gmt20NativeUVRadius (w.M : ℤ)) w.L)),
        (∀ b x, ‖U b x‖ ≤ R ∧ ‖V b x‖ ≤ R) ∧
        ∀ b b' x y,
          (if b = b' then nativeLine w b (x - y) else 0) = inner ℂ (U b x) (V b' y) := by
  let d := irDim (gmt20NativeUVRadius (w.M : ℤ)) w.L
  let coeffSum : ℝ := ∑ i : Fin d, ‖nativeGramWeight w i‖
  let R : ℝ := 1 + (d : ℝ) + coeffSum
  have hcoeff : 0 ≤ coeffSum := by
    dsimp [coeffSum]
    positivity
  have hR : 1 ≤ R := by
    dsimp [R]
    have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨R, hR, nativeGramU w, nativeGramV w, ?_, ?_⟩
  · intro b x
    constructor
    · have hcoords : ∀ i : Fin d, ‖nativeGramU w b x i‖ ≤ 1 := by
        intro i
        simp only [nativeGramU]
        split_ifs
        · exact le_of_eq (Complex.norm_exp_I_mul_ofReal _)
        · simp
      calc
        ‖nativeGramU w b x‖ ≤ ∑ i, ‖nativeGramU w b x i‖ :=
          norm_euclideanSpace_le_sum_components _
        _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => hcoords i
        _ = d := by simp [d]
        _ ≤ R := by dsimp [R]; linarith [hcoeff]
    · have hcoords : ∀ i : Fin d, ‖nativeGramV w b x i‖ ≤ ‖nativeGramWeight w i‖ := by
        intro i
        simp only [nativeGramV]
        split_ifs
        · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
        · simp
      calc
        ‖nativeGramV w b x‖ ≤ ∑ i, ‖nativeGramV w b x i‖ :=
          norm_euclideanSpace_le_sum_components _
        _ ≤ coeffSum := by
          dsimp [coeffSum]
          exact Finset.sum_le_sum fun i _ => hcoords i
        _ ≤ R := by
          dsimp [R]
          exact le_add_of_nonneg_left (by positivity)
  · intro b b' x y
    rw [PiLp.inner_apply]
    by_cases hbb : b = b'
    · subst b'
      simp only [if_pos rfl]
      rw [nativeLine]
      simp only [if_true]
      rw [Finset.mul_sum]
      simp only [nativeGramU, nativeGramV, PiLp.toLp_apply, RCLike.inner_apply]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs with hactive
      · dsimp [nativeGramWeight]
        have hphase :
            (starRingEnd ℂ) (Complex.exp (Complex.I *
              (dot (adaptedMode w.L
                ((irEquiv (gmt20NativeUVRadius (w.M : ℤ)) w.L).symm i).1.1) x : ℂ))) =
              Complex.exp (-Complex.I * (dot (adaptedMode w.L
                ((irEquiv (gmt20NativeUVRadius (w.M : ℤ)) w.L).symm i).1.1) x : ℂ)) := by
          rw [starRingEnd_apply, RCLike.star_def, ← Complex.exp_conj]
          simp [dot, RCLike.conj_I, RCLike.conj_ofReal]
        rw [hphase]
        have hexp : Complex.exp (-Complex.I *
            (dot (adaptedMode w.L
              ((irEquiv (gmt20NativeUVRadius (w.M : ℤ)) w.L).symm i).1.1) (x-y) : ℂ)) =
            Complex.exp (Complex.I *
              (dot (adaptedMode w.L
                ((irEquiv (gmt20NativeUVRadius (w.M : ℤ)) w.L).symm i).1.1) y : ℂ)) *
              Complex.exp (-Complex.I *
                (dot (adaptedMode w.L
                  ((irEquiv (gmt20NativeUVRadius (w.M : ℤ)) w.L).symm i).1.1) x : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          simp [dot, Prod.fst_sub, Prod.snd_sub]
          ring
        rw [hexp]
        ring
      · simp [hactive]
    · let rawActive (c : Bool) (i : Fin d) : Prop :=
        let a := (irEquiv (gmt20NativeUVRadius (w.M : ℤ)) w.L).symm i
        decide (a.2 = 1) = c ∧
          packet7C3UVProfile.cutoff (packet7C3Parameters w.D) w.L (w.M : ℤ)
            a.1.1 ≠ 0
      have hdisjoint : ∀ i : Fin d, ¬ (rawActive b i ∧ rawActive b' i) := by
        intro i ⟨h₁, h₂⟩
        exact hbb (h₁.1.symm.trans h₂.1)
      simp only [nativeGramU, nativeGramV, PiLp.toLp_apply, RCLike.inner_apply]
      simp only [if_neg hbb]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      by_cases ha : rawActive b i
      · have ha' : ¬ rawActive b' i := fun h' => hdisjoint i ⟨ha, h'⟩
        dsimp [rawActive] at ha ha'
        simp only [if_pos ha, if_neg ha', map_zero, mul_zero, zero_mul]
      · dsimp [rawActive] at ha
        simp only [if_neg ha, map_zero, mul_zero, zero_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
