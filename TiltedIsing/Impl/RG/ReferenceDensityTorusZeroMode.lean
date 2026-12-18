-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityBubble
public import TiltedIsing.Impl.RG.ReferenceDensityWickGraphShapes
import Mathlib.Tactic

/-! # Zero periodic transfer in the reference density expansion

The transfer lattice is periodic, whereas the propagator lattice is antiperiodic.
The zero-transfer sector has its own volume scaling. -/

public section

open scoped BigOperators
open Classical

namespace TiltedIsing.Impl.RG

/-- Removing physical momentum units from the chiral symbol multiplies it by the
inverse torus side length. -/
theorem referenceDensityDiracDispersion_torus_dilate (L : ℝ) (hL : 0 < L) (ω : Bool)
    (k : ℤ × ℤ) :
    referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k) =
      (L : ℂ)⁻¹ * referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k) := by
  cases ω <;> apply Complex.ext <;>
    simp [referenceDensityDiracDispersion, referenceDensityTorusMomentum,
      referenceDensityPhysicalModeMomentum, div_eq_mul_inv] <;> field_simp [hL.ne'] <;> ring

/-- At zero transfer, Wick forces the same antiperiodic label around a chiral
cycle. Each propagator at that label contributes one power of the side length. -/
theorem referenceDensityRawPropagatorMultiplier_torus_dilate
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (k : ℤ × ℤ) :
    referenceDensityRawPropagatorMultiplier L hL N ω k =
      (L : ℂ) * ((referenceDensityCutoffMultiplier L N k : ℂ) /
        referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k)) := by
  rw [referenceDensityRawPropagatorMultiplier, referenceDensityDiracDispersion_torus_dilate L hL]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- The zero-transfer trace includes one factor of L⁻² per density slot.
The trace uses the retained antiperiodic carrier even at zero periodic transfer. -/
@[expose] noncomputable def referenceDensityZeroTransferTrace
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (r : ℕ) : ℂ :=
  ∑ k : ReferenceDensityRetainedMode L hL N,
    (((L : ℂ) ^ 2)⁻¹ * referenceDensityPropagatorMultiplier L hL N ω k) ^ r

/-- Exact finite-cutoff weight for two chiral traces of length r linked by
r zero-transfer interactions. After converting both propagator traces to
unit-side symbols, the factors of L cancel. The cutoff profile still depends
on L and N. This is the weight before the Wick signs and label counts. -/
theorem referenceDensityZeroTransferTrace_product
    (L : ℝ) (hL : 0 < L) (N r : ℕ) (g v₀ : ℂ) :
    (g * (L : ℂ)^2 * v₀)^r *
        referenceDensityZeroTransferTrace L hL N true r *
        referenceDensityZeroTransferTrace L hL N false r =
      (g * v₀)^r *
        (∑ k : ReferenceDensityRetainedMode L hL N,
          ((referenceDensityCutoffMultiplier L N k.val : ℂ) /
            referenceDensityDiracDispersion true (referenceDensityTorusMomentum 1 k.val)) ^ r) *
        (∑ k : ReferenceDensityRetainedMode L hL N,
          ((referenceDensityCutoffMultiplier L N k.val : ℂ) /
            referenceDensityDiracDispersion false (referenceDensityTorusMomentum 1 k.val)) ^ r) := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  let T (ω : Bool) := ∑ k : ReferenceDensityRetainedMode L hL N,
    ((referenceDensityCutoffMultiplier L N k.val : ℂ) /
      referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k.val)) ^ r
  change _ = (g * v₀)^r * T true * T false
  have h (ω : Bool) : referenceDensityZeroTransferTrace L hL N ω r =
      ((L : ℂ)⁻¹)^r * T ω := by
    dsimp only [T]
    rw [referenceDensityZeroTransferTrace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (((L : ℂ)^2)⁻¹ * referenceDensityRawPropagatorMultiplier L hL N ω k.val)^r = _
    rw [referenceDensityRawPropagatorMultiplier_torus_dilate]
    rw [← mul_assoc, show (((L : ℂ)^2)⁻¹ * (L : ℂ)) = (L : ℂ)⁻¹ by
      field_simp]
    rw [mul_pow]
  rw [h true, h false]
  calc
    _ = ((g * v₀) * ((L : ℂ) * (L : ℂ)⁻¹) * ((L : ℂ) * (L : ℂ)⁻¹))^r *
        T true * T false := by simp only [mul_pow, pow_two]; ring
    _ = _ := by simp [hL']

/-- A zero-transfer mark that is invariant under Wick contraction is constant
on a connected diagram. Thus a separate zero-transfer sector can only be a
vacuum diagram when every source has nonzero transfer. -/
theorem referenceDensityConnectedWick_zeroTransfer_eq_false
    {V : Type*} {q : ℕ} (owner : Fin q → V) (σ : Equiv.Perm (Fin q))
    (zeroTransfer : V → Bool)
    (hσ : ∀ i, zeroTransfer (owner (σ i)) = zeroTransfer (owner i))
    (hconn : (diracWickContractionGraph owner owner σ).Connected)
    (s : V) (hs : zeroTransfer s = false) :
    ∀ v, zeroTransfer v = false := by
  have hadj {u v : V} (he : (diracWickContractionGraph owner owner σ).Adj u v) :
      zeroTransfer u = zeroTransfer v := by
    change u ≠ v ∧ ∃ i, (owner (σ i) = u ∧ owner i = v) ∨
      (owner (σ i) = v ∧ owner i = u) at he
    obtain ⟨_, i, hi | hi⟩ := he
    · rw [← hi.1, ← hi.2, hσ]
    · rw [← hi.1, ← hi.2, hσ]
  intro v
  obtain ⟨w⟩ := hconn.preconnected v s
  suffices h : ∀ {u t : V} (_ : (diracWickContractionGraph owner owner σ).Walk u t),
      zeroTransfer u = zeroTransfer t by
    exact (h w).trans hs
  intro u t w'
  induction w' with
  | nil => rfl
  | cons he _ ih => exact (hadj he).trans ih

/-- The finite Wick factors enforce conservation of transfer at every two-current
cycle. On longer cycles whose transfers are all zero, the same zero-transfer mark
is constant along the contractions. -/
theorem referenceDensityWick_zeroTransfer_invariant
    {q : ℕ} (σ : Equiv.Perm (Fin q)) (k p : Fin q → ℤ × ℤ)
    (htransfer : ∀ i, p i = k i - k (σ i))
    (hcycle : ∀ i, σ (σ i) ≠ i → p i = 0) :
    ∀ i, decide (p (σ i) = 0) = decide (p i = 0) := by
  intro i
  by_cases h : σ (σ i) = i
  · have hp : p (σ i) = -p i := by rw [htransfer (σ i), htransfer i, h, neg_sub]
    simp [hp]
  · have h' : σ (σ (σ i)) ≠ σ i := fun he => h (σ.injective he)
    simp [hcycle i h, hcycle (σ i) h']

/-- A connected term with nonzero source transfer cannot contain any zero-transfer
current once its longer free cycles have been restricted to all-zero transfers.
At an interaction the two transfers are opposites, so they share the zero mark.
The conclusion holds for every torus size and cutoff in this sector. -/
theorem referenceDensityConnectedWick_noZeroTransfer_of_longCyclesZero
    {V : Type*} {q : ℕ} (owner : Fin q → V) (σ : Equiv.Perm (Fin q))
    (p k : Fin q → ℤ × ℤ) (z : V → Bool)
    (hz : ∀ i, z (owner i) = decide (p i = 0))
    (htransfer : ∀ i, p i = k i - k (σ i))
    (hcycle : ∀ i, σ (σ i) ≠ i → p i = 0)
    (hconn : (diracWickContractionGraph owner owner σ).Connected)
    (s : Fin q) (hs : p s ≠ 0) :
    ∀ i, p i ≠ 0 := by
  have hinv (i : Fin q) : z (owner (σ i)) = z (owner i) := by
    simpa only [hz] using referenceDensityWick_zeroTransfer_invariant σ k p htransfer hcycle i
  have ha := referenceDensityConnectedWick_zeroTransfer_eq_false owner σ z hinv hconn
    (owner s) (by simp [hz, hs])
  intro i hi
  simpa [hz, hi] using ha (owner i)

/-- Read off the exact propagator weight of a Wick term in retained Fourier
coordinates. On the supported labels there is one factor L⁻² per current.
The global occurrence sign and the interaction factors multiply this weight
outside the covariance contraction. -/
theorem referenceDensityTorusWickWeight_eq
    (L : ℝ) (hL : 0 < L) (N q : ℕ)
    (χ : Fin q → Bool) (p : Fin q → ℤ × ℤ)
    (b w : Fin q → Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
    (σ : Equiv.Perm (Fin q)) :
    let a := referenceDensityTorusDecode L hL N
    (∏ i, referenceDensityTorusDensityMatrix L hL N (χ i) (p i) (b i) (w i)) *
      gaussianMomentCoefficient
        (((referenceDensityTorusFullKernel L hL N)⁻¹).transpose.submatrix b w) σ =
      (Equiv.Perm.sign σ : ℤ) * ∏ i, if b (σ i) = w i ∧
        (a (b i)).1 = χ i ∧ (a (w i)).1 = χ i ∧
        (a (b i)).2.val - (a (w i)).2.val = p i then
          ((L : ℂ) ^ 2)⁻¹ *
            referenceDensityPropagatorMultiplier L hL N (a (w i)).1 (a (w i)).2
        else 0 := by
  classical
  dsimp only
  rw [gaussianMomentCoefficient, referenceDensityTorusFullKernel_inv_transpose]
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : b (σ i) = w i
  · rw [Matrix.submatrix_apply, h, referenceDensityTorusFullCovariance, Matrix.diagonal_apply_eq]
    rw [referenceDensityTorusDensityMatrix]
    have hsub (x y : ℤ × ℤ) : x - y = (x.1 - y.1, x.2 - y.2) := rfl
    simp only [h, true_and, hsub]
    split_ifs
    · have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      field_simp
      <;> ring
    · simp
  · rw [Matrix.submatrix_apply, referenceDensityTorusFullCovariance, Matrix.diagonal_apply_ne _ h]
    simp [h]

/-- In the actual Fourier Wick expansion, the sector consisting of two-cycles
and longer cycles at zero transfer contributes exactly zero whenever a longer
cycle occurs and one source has nonzero transfer. This bound is independent of
both the ultraviolet cutoff and the side length. -/
theorem referenceDensityTorusWickWeight_eq_zero_of_longCyclesZero
    (L : ℝ) (hL : 0 < L) (N q : ℕ) {V : Type*} (owner : Fin q → V)
    (χ : Fin q → Bool) (p : Fin q → ℤ × ℤ)
    (b w : Fin q → Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
    (σ : Equiv.Perm (Fin q)) (z : V → Bool)
    (hz : ∀ i, z (owner i) = decide (p i = 0))
    (hcycle : ∀ i, σ (σ i) ≠ i → p i = 0)
    (hconn : (diracWickContractionGraph owner owner σ).Connected)
    (s : Fin q) (hs : p s ≠ 0) (j : Fin q) (hj : σ (σ j) ≠ j) :
    (∏ i, referenceDensityTorusDensityMatrix L hL N (χ i) (p i) (b i) (w i)) *
      gaussianMomentCoefficient
        (((referenceDensityTorusFullKernel L hL N)⁻¹).transpose.submatrix b w) σ = 0 := by
  classical
  rw [referenceDensityTorusWickWeight_eq]
  by_contra hne
  let a := referenceDensityTorusDecode L hL N
  have hsupp (i : Fin q) : b (σ i) = w i ∧
      (a (b i)).1 = χ i ∧ (a (w i)).1 = χ i ∧
        (a (b i)).2.val - (a (w i)).2.val = p i := by
    by_contra hn
    exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hne) i (Finset.mem_univ i))
      (if_neg hn)
  let k := fun i => (a (b i)).2.val
  have htransfer (i : Fin q) : p i = k i - k (σ i) := by
    simpa only [k, (hsupp i).1] using (hsupp i).2.2.2.symm
  exact referenceDensityConnectedWick_noZeroTransfer_of_longCyclesZero
    owner σ p k z hz htransfer hcycle hconn s hs j (hcycle j hj)

end TiltedIsing.Impl.RG
