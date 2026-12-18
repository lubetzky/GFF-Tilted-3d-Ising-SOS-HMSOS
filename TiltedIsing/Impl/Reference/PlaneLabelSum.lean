-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeRoutedTuples
public import TiltedIsing.Impl.Reference.PlaneLeafCollapse
public import TiltedIsing.Impl.Reference.PlaneLeafBound
import Mathlib.Tactic

/-! # The plane leaf invariant in label-sum form and the expansion of a routed integral

Step (b4-leaf). `planeLabelTerm` is the signed permutation sum of the plane leaf
symbols of one label `ℓ`, read at `N` lattice slots. `PlaneLeafSymbolInv` states that the symbol
of a lattice kernel `K` is, on the adapted region at conserved momenta, the sum over the labels of
the degree factor times these terms (the invariant `Inv_j` of the plane track).
`PlaneLabelSizeData` is the exact size data the interchange needs: finite total variations and, in
every degree, summability of the total variations weighted by the power of `planeSlotConst D * R`
of the derivative order. `packet7C3NativeWickRoutedIntegral_hasSum_labels` expands the routed
integral of a connected matching, with leaves the symbols of kernels satisfying the invariant, as
the sum over the tuples of labels of the routed integrals of the label terms. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters

section LabelTerm

variable (D : AdaptedInfraredCutoffData) {I : Type*} (deg : I → ℕ)
  (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool) (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- The signed permutation sum of the plane leaf symbols of the label `ℓ`, read at `N` lattice
slots; it vanishes unless `ℓ` has degree `N`. -/
@[expose] noncomputable def planeLabelTerm (N : ℕ) (ℓ : I) (β : Fin N → Fin 4)
    (p : Fin N → ℝ × ℝ) : ℂ :=
  if h : deg ℓ = N then
    ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) *
      planeColourLeaf (r := 0) (f := fun _ => deg ℓ) (v := 0) D (col ℓ) (U ℓ) (dirs ℓ)
        (fun x => β (π (Fin.cast h x))) (fun x => p (π (Fin.cast h x)))
  else 0

theorem continuous_planeColourLeaf {r : ℕ} {f : Fin (r + 1) → ℕ} {v : Fin (r + 1)}
    (col : Fin (f v) → Bool × Bool) (U : VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] (dirs : Fin (f v) → List (Fin 2)) (β : Fin (f v) → Fin 4) :
    Continuous (fun ℓ : Fin (f v) → ℝ × ℝ => planeColourLeaf D col U dirs β ℓ) := by
  unfold planeColourLeaf
  by_cases h : ∀ x, planeColourOfLabel D (β x) = col x
  · exact (continuous_planeLatticeLeaf D U dirs β).congr fun ℓ => (ite_eq_left h).symm
  · exact continuous_const.congr fun ℓ => (ite_eq_right h).symm

theorem continuous_planeLabelTerm (N : ℕ) (ℓ : I) (β : Fin N → Fin 4)
    [IsFiniteMeasure (U ℓ).variation] :
    Continuous (fun p : Fin N → ℝ × ℝ => planeLabelTerm D deg col dirs U N ℓ β p) := by
  unfold planeLabelTerm
  by_cases h : deg ℓ = N
  · simp only [h, dite_true]
    refine continuous_finsetSum _ fun π _ => continuous_const.mul ?_
    exact (continuous_planeColourLeaf D (r := 0) (f := fun _ => deg ℓ) (v := 0) (col ℓ) (U ℓ)
      (dirs ℓ) _).comp (continuous_pi fun x => continuous_apply _)
  · simp only [h, dite_false]
    exact continuous_const

theorem norm_planeLabelTerm_le (N : ℕ) (ℓ : I) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ)
    [IsFiniteMeasure (U ℓ).variation] {R : ℝ} (hR : 0 ≤ R)
    (hp : ∀ i, momentumNorm (D.A (p i)) ≤ R) :
    ‖planeLabelTerm D deg col dirs U N ℓ β p‖ ≤
      (N.factorial : ℝ) * (if deg ℓ = N then
        (planeSlotConst D * R) ^ (∑ x, (dirs ℓ x).length) * (U ℓ).variation.real Set.univ
      else 0) := by
  unfold planeLabelTerm
  by_cases h : deg ℓ = N
  · simp only [h, dite_true, ite_true]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((planeSlotConst D * R) ^ (∑ x, (dirs ℓ x).length) *
      (U ℓ).variation.real Set.univ) fun π _ => ?_).trans ?_
    · rw [norm_mul]
      have hs : ‖(Equiv.Perm.sign π : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;> simp [h1]
      rw [hs, one_mul]
      unfold planeColourLeaf
      split_ifs
      · exact norm_planeLatticeLeaf_le D (r := 0) (f := fun _ => deg ℓ) (v := 0) (U ℓ) (dirs ℓ)
          _ _ hR fun x => hp _
      · simp only [norm_zero]
        exact mul_nonneg (pow_nonneg (mul_nonneg (planeSlotConst_nonneg D) hR) _)
          ENNReal.toReal_nonneg
    · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · simp only [h, dite_false, ite_false, norm_zero, mul_zero]
    exact le_rfl

/-- The label-sum form of the symbol of a kernel on the adapted region at conserved momenta
(the plane leaf invariant `Inv_j`): the symbol of the kernel at `d + 2` slots is the sum over the
labels of the degree factor `c (d + 2)` times the signed permutation sums of the plane leaf
symbols. -/
@[expose] def PlaneLeafSymbolInv (j : ℕ) (c : ℕ → ℂ) (K : JetKernel D.shell.p) : Prop :=
  ∀ (d : ℕ) (β : Fin (d + 2) → Fin 4) (p : Fin (d + 2) → ℝ × ℝ),
    (∀ i, momentumNorm (D.A (p i)) < 2 * infraredScale D.shell j) →
    (∑ i, infraredPhysicalMomenta D.shell.p β p i) = 0 →
    HasSum (fun ℓ : I => c (d + 2) * planeLabelTerm D deg col dirs U (d + 2) ℓ β p)
      (K.symbol (d + 1) β p)

/-- The size data of a label family at the momentum radius `R`: every block has finite total
variation, and in each degree the total variations weighted by the power of `planeSlotConst D * R`
given by the derivative order are summable. -/
@[expose] def PlaneLabelSizeData (R : ℝ) : Prop :=
  (∀ ℓ, IsFiniteMeasure (U ℓ).variation) ∧
    ∀ N : ℕ, Summable (fun ℓ : I => if deg ℓ = N then
      (planeSlotConst D * R) ^ (∑ x, (dirs ℓ x).length) * (U ℓ).variation.real Set.univ else 0)

end LabelTerm

section Labels

variable (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {r q n : ℕ}
  (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1))) (σ : Equiv.Perm (Fin q))
  (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ)
  {I : Type*} [Countable I] (deg : I → ℕ)
  (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool) (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- The routed integral of a connected matching whose leaves have the plane label-sum form is the
sum over the tuples of labels of the routed integrals with the label terms as leaves. -/
theorem packet7C3NativeWickRoutedIntegral_hasSum_labels (hz : ‖z j‖ < 1)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (c : ℕ → ℂ) (K : Fin r → JetKernel D.shell.p)
    (hInv : ∀ v, PlaneLeafSymbolInv D deg col dirs U j c (K v))
    (hsize : PlaneLabelSizeData D deg dirs U (2 * infraredScale D.shell j))
    (hu : ∀ i, momentumNorm (D.A (u i)) < 2 * infraredScale D.shell j)
    (hsupp : ∀ (f : Fin 2) (m : ℝ × ℝ),
      (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j (z j)
        (packet7C3Chirality (referenceLatticeOrientedFlavor D f))
        ((packet7C3Parameters D).chartInv m) ≠ 0 →
      momentumNorm (D.A m) < 2 * infraredScale D.shell j) :
    HasSum (fun ℓ : Fin r → I =>
        packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
          (fun v β p => c (d v + 2) * planeLabelTerm D deg col dirs U (d v + 2) (ℓ v) β p) mask)
      (packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
        (fun v β p => (K v).symbol (d v + 1) β p) mask) := by
  have hR : 0 ≤ 2 * infraredScale D.shell j :=
    mul_nonneg zero_le_two (div_pos D.shell.dStar.property (by positivity)).le
  refine packet7C3NativeWickRoutedIntegral_hasSum_tuples D z j A σ w α u hz d hd mask
    (ι := fun _ => I) (fun v ℓ β p => c (d v + 2) * planeLabelTerm D deg col dirs U (d v + 2) ℓ β p)
    (fun v β p => (K v).symbol (d v + 1) β p) ?_ ?_
    (fun v ℓ => ‖c (d v + 2)‖ * ((d v + 2).factorial * (if deg ℓ = d v + 2 then
      (planeSlotConst D * (2 * infraredScale D.shell j)) ^ (∑ x, (dirs ℓ x).length) *
        (U ℓ).variation.real Set.univ else 0))) ?_ ?_ ?_ hu hsupp
  · intro v ℓ β
    have := hsize.1 ℓ
    exact continuous_const.mul (continuous_planeLabelTerm D deg col dirs U _ ℓ β)
  · intro v β p _ hnorm hcons
    exact hInv v (d v) β p hnorm hcons
  · intro v ℓ
    refine mul_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    split_ifs
    · exact mul_nonneg (pow_nonneg (mul_nonneg (planeSlotConst_nonneg D) hR) _)
        ENNReal.toReal_nonneg
    · exact le_rfl
  · intro v
    refine (((hsize.2 (d v + 2)).mul_left (((d v + 2).factorial : ℝ)))).mul_left ‖c (d v + 2)‖
  · intro v ℓ β p _ hnorm
    have := hsize.1 ℓ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_planeLabelTerm_le D deg col dirs U _ ℓ β p hR
      fun i => (hnorm i).le) (norm_nonneg _)

end Labels

end TiltedIsing.Impl.Reference.Packet7R1
