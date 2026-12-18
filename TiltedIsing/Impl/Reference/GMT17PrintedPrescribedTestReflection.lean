-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedProbeReflection
public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedSymbolReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedProbeReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedTopAnchoring
import TiltedIsing.Impl.Reference.GMT17PrintedProbes
import TiltedIsing.Impl.Reference.GMT17NativeCovarianceSymmetry
import Mathlib.Tactic

/-! # Conjugate reflection of the tested printed placement -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory Set
open scoped ComplexConjugate

private theorem horizontalMomentum_sum {ι : Type*} [Fintype ι] (p : ι → Momentum) :
    horizontalMomentum (∑ i, p i) = ∑ i, horizontalMomentum (p i) := by
  apply Prod.ext <;> simp [horizontalMomentum, Prod.fst_sum, Prod.snd_sum]

private theorem horizontalMomentum_fermiPoint (c : Fin 4) :
    horizontalMomentum (fermiPoint c) = fermiPoint c + momentumShift
      (if c = 1 ∨ c = 2 then (-1, 0) else (0, 0)) := by
  fin_cases c <;> simp [horizontalMomentum, fermiPoint, momentumShift] <;> ring

private theorem horizontalMomentum_shift (m : Position) :
    horizontalMomentum (momentumShift m) = momentumShift (-m.1, m.2) := by
  apply Prod.ext <;> simp [horizontalMomentum, momentumShift]

private theorem momentumShift_sum {ι : Type*} [Fintype ι] (m : ι → Position) :
    momentumShift (∑ i, m i) = ∑ i, momentumShift (m i) := by
  apply Prod.ext <;> simp [momentumShift, Prod.fst_sum, Prod.snd_sum, Int.cast_sum, Finset.mul_sum]

private theorem horizontal_wrapConserving {n : ℕ} (c : Fin (n + 1) → Fin 4)
    (p : FreeMomenta n) :
    torusConservingMomenta c (horizontalFreeEquiv n p) 0 =
      wrapMomentum (horizontalMomentum (torusConservingMomenta c p 0)) := by
  let A := ∑ i, fermiPoint (c i)
  let B := ∑ i, p i
  let m (i : Fin (n + 1)) : Position := if c i = 1 ∨ c i = 2 then (-1, 0) else (0, 0)
  obtain ⟨u, hu⟩ := wrapMomentum_residual (A - B)
  change A - B - wrapMomentum (A - B) = momentumShift u at hu
  have hsum : horizontalMomentum A = A + momentumShift (∑ i, m i) := by
    simp only [A, horizontalMomentum_sum, horizontalMomentum_fermiPoint, Finset.sum_add_distrib,
      momentumShift_sum, m]
  have hshift : A - horizontalMomentum B =
      horizontalMomentum (wrapMomentum (A - B)) +
        momentumShift ((-u.1, u.2) - ∑ i, m i) := by
    have h := congrArg horizontalMomentum (sub_eq_iff_eq_add.mp hu)
    rw [show horizontalMomentum (A - B) = horizontalMomentum A - horizontalMomentum B from
      by apply Prod.ext <;> simp [horizontalMomentum] <;> ring,
      show horizontalMomentum (momentumShift u + wrapMomentum (A - B)) =
        horizontalMomentum (momentumShift u) + horizontalMomentum (wrapMomentum (A - B)) from
      by apply Prod.ext <;> simp [horizontalMomentum] <;> ring, hsum, horizontalMomentum_shift] at h
    have hM (v w : Position) : momentumShift (v - w) = momentumShift v - momentumShift w := by
      apply Prod.ext <;> simp [momentumShift, Int.cast_sub] <;> ring
    rw [hM]
    calc
      A - horizontalMomentum B = (A + momentumShift (∑ i, m i) - horizontalMomentum B) -
          momentumShift (∑ i, m i) := by abel
      _ = _ := by rw [h]; abel
  change wrapMomentum (A - ∑ i, horizontalMomentum (p i)) =
    wrapMomentum (horizontalMomentum (wrapMomentum (A - B)))
  rw [← horizontalMomentum_sum, hshift, wrapMomentum_add_shift]

private theorem horizontal_core {j : ℕ} {k : Momentum} (h : k ∈ allowedModes j) :
    horizontalMomentum k ∈ centralCell := by
  have ⟨h₁, h₂⟩ := allowedModes_abs_lt j h
  have hp := Real.pi_pos
  have h₁' := abs_lt.mp h₁
  have h₂' := abs_lt.mp h₂
  exact ⟨⟨by change -Real.pi < -k.1; linarith, by change -k.1 ≤ Real.pi; linarith⟩,
    ⟨by change -Real.pi < k.2; linarith, by change k.2 ≤ Real.pi; linarith⟩⟩

private theorem horizontal_torusIntegrand {j n : ℕ} (q : Probe (j + 1) (n + 1))
    (F G : (Fin (n + 1) → Momentum) → ℂ) (c : ℂ)
    (hF : ∀ k, G (fun i => horizontalMomentum (k i)) = c * star (F k))
    (p : FreeMomenta n) :
    let k := torusConservingMomenta q.color p
    let k' := torusConservingMomenta q.color (horizontalFreeEquiv n p)
    G k' * ∏ i, ((printedHorizontalProbe q).packet i).density (k' i) =
      c * star (F k * ∏ i, (q.packet i).density (k i)) := by
  intro k k'
  have hwrap : k' 0 = wrapMomentum (horizontalMomentum (k 0)) := horizontal_wrapConserving _ _
  by_cases h : k' 0 = horizontalMomentum (k 0)
  · have hk : k' = fun i => horizontalMomentum (k i) := funext (Fin.cases h (fun _ => rfl))
    rw [hk, hF, star_mul, star_prod, mul_assoc]
    rw [mul_comm (∏ i, star ((q.packet i).density (k i)))]
    congr 2
    apply Finset.prod_congr rfl
    intro i _
    change star ((q.packet i).density (horizontalMomentum (horizontalMomentum (k i)))) = _
    rw [horizontalMomentum_involutive]
  · have h₀ : (q.packet 0).density (k 0) = 0 := by
      by_contra hz
      exact h (hwrap.trans (wrapMomentum_eq_of_mem (horizontal_core ((q.packet 0).supported hz))))
    have h₁ : ((printedHorizontalProbe q).packet 0).density (k' 0) = 0 := by
      by_contra hz
      have hn := (printedHorizontalProbe q).packet 0 |>.supported hz
      have hc := horizontal_core hn
      have hp : wrapMomentum (horizontalMomentum (k' 0)) = k 0 := by
        have hh := horizontal_wrapConserving q.color (horizontalFreeEquiv n p)
        have he : horizontalFreeEquiv n (horizontalFreeEquiv n p) = p :=
          funext fun i => horizontalMomentum_involutive (p i)
        rw [he] at hh
        exact hh.symm
      rw [wrapMomentum_eq_of_mem hc] at hp
      exact h ((horizontalMomentum_involutive (k' 0)).symm.trans (congrArg horizontalMomentum hp))
    rw [Finset.prod_eq_zero (f := fun i => ((printedHorizontalProbe q).packet i).density (k' i))
      (Finset.mem_univ _) h₁, Finset.prod_eq_zero (f := fun i => (q.packet i).density (k i))
      (Finset.mem_univ _) h₀]
    simp

/-- Horizontal reflection changes the packet densities and keeps their colors. -/
theorem printedHorizontalProbe_color {j n : ℕ} (q : Probe (j + 1) n) :
    (printedHorizontalProbe q).color = q.color := by rfl

/-- Reflection preserves the conserving torus integral. When reflection
changes the wrapped representative at the seam, the corresponding
packet product vanishes. -/
theorem printedHorizontal_torusPairing {j n : ℕ} (q : Probe (j + 1) (n + 1))
    (F G : (Fin (n + 1) → Momentum) → ℂ) (c : ℂ)
    (hF : ∀ k, G (fun i => (-(k i).1, (k i).2)) = c * star (F k)) :
    torusPairing (printedHorizontalProbe q) G = c * star (torusPairing q F) := by
  unfold torusPairing
  rw [← (horizontalFreeEquiv_measPreserving n).integral_comp' (f := horizontalFreeEquiv n)]
  simp only [printedHorizontalProbe_color]
  have he := integral_congr_ae (μ := volume) (Filter.Eventually.of_forall
    (horizontal_torusIntegrand q F G c hF))
  rw [he]
  rw [integral_const_mul, star_mul]
  have hc : star ((((2 * Real.pi : ℝ) : ℂ) ^ (2 * n))⁻¹) =
      ((((2 * Real.pi : ℝ) : ℂ) ^ (2 * n))⁻¹) := by simp
  rw [hc]
  rw [show star (∫ p : FreeMomenta n,
      F (torusConservingMomenta q.color p) * ∏ i, (q.packet i).density (torusConservingMomenta q.color p i)) =
      ∫ p : FreeMomenta n, star (F (torusConservingMomenta q.color p) *
        ∏ i, (q.packet i).density (torusConservingMomenta q.color p i)) from integral_conj.symm]
  ring

/-- The word-level reflection passes to every positive-shell packet
test with one horizontal field sign per external packet. -/
theorem printedHorizontalTreeWords_torusPairing {j d : ℕ} (q : Probe (j + 1) (2 * (d + 1)))
    (P : TreeWords) :
    torusPairing (printedHorizontalProbe q) (TreeWords.symbol (P.map printedHorizontalWord) d q.color) =
      (∏ i, horizontalFieldSign (q.color i)) * star (torusPairing q (P.symbol d q.color)) := by
  refine printedHorizontal_torusPairing q _ _ _ ?_
  intro k
  have he : (fun i => -reflectY (k i)) = (fun i => (-(k i).1, (k i).2)) := by
    funext i
    apply Prod.ext <;> simp [reflectY]
  rw [← he]
  exact printedHorizontalTreeWords_symbol P d q.color k

/-- The printed trivial tree is invariant under horizontal conjugate
reflection with the ordered field signs. -/
theorem printedHorizontal_localQuartic {j : ℕ} (q : Probe (j + 1) 4) (w : ℝ) :
    localQuartic (j + 1) w 1 (printedHorizontalProbe q) =
      (∏ i, horizontalFieldSign (q.color i)) * star (localQuartic (j + 1) w 1 q) := by
  classical
  change torusPairing (printedHorizontalProbe q) (localQuarticSymbol w q.color) =
    (∏ i, horizontalFieldSign (q.color i)) * star (torusPairing q (localQuarticSymbol w q.color))
  refine printedHorizontal_torusPairing q _ _ _ ?_
  intro k
  let A : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i t => if q.color t = i then 1 else 0
  have hA : (starRingEnd ℂ).mapMatrix A = A := by
    ext i t
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, A, Matrix.of_apply]
    split_ifs <;> simp
  have hdet : star A.det = A.det := by
    rw [← starRingEnd_apply, (starRingEnd ℂ).map_det, hA]
  change (w : ℂ) * A.det =
    (∏ i, horizontalFieldSign (q.color i)) * star ((w : ℂ) * A.det)
  rw [star_mul, hdet]
  simp only [Complex.star_def, Complex.conj_ofReal]
  by_cases hi : Function.Injective q.color
  · let e : Equiv.Perm (Fin 4) := Equiv.ofBijective q.color hi.bijective_of_finite
    change _ = (∏ i, horizontalFieldSign (e i)) * _
    rw [Equiv.prod_comp e horizontalFieldSign]
    norm_num [Fin.prod_univ_four, horizontalFieldSign, mul_comm]
  · obtain ⟨i, t, he, hn⟩ := Function.not_injective_iff.mp hi
    have hzero : A.det = 0 := Matrix.det_zero_of_column_eq hn (fun k => by simp [A, he])
    simp [hzero]

end TiltedIsing.Impl.Reference.GMT17Printed
