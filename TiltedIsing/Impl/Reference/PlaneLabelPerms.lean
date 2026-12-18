-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLabelSum
public import TiltedIsing.Impl.Reference.PlaneRoutedSumT
import Mathlib.Tactic

/-! # The routed integral with leaves expanded in labels and slot permutations

Step (b4-leaf). The routed integral is multilinear in the leaves
(`packet7C3NativeWickRoutedIntegral_mul_const`). With `planePermLeaf` the summands of
`planeLabelTerm`, the routed integral (and the sum over the matchings and the line flavours,
`latticeRoutedSumT_hasSum_labelPerms`) of leaves satisfying the plane leaf invariant is the sum over
the tuples of labels and the tuples of slot permutations of the product of the degree factors times
the routed integrals of the signed plane leaf symbols: exactly the lattice terms of the datum
identity `planeRows_readout_eq_latticeDatum`, with the slot permutation `π = (π')⁻¹`. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters

section Scalar

variable (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {r q n : ℕ}
  (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1))) (σ : Equiv.Perm (Fin q))
  (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ)
  (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
  (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)

/-- The routed integral is multilinear in the leaves: constants at the vertices factor out. -/
theorem packet7C3NativeWickRoutedIntegral_mul_const (s : Fin r → ℂ)
    (F : (v : Fin r) → (Fin (d v + 2) → Fin 4) → (Fin (d v + 2) → ℝ × ℝ) → ℂ) :
    packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd (fun v β p => s v * F v β p) mask =
      (∏ v, s v) * packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd F mask := by
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  swap
  · simp only [packet7C3NativeWickRoutedIntegral, dite_eq_right hc, mul_zero]
  rw [packet7C3NativeWickRoutedIntegral_eq_of_connected D z j A σ hc w α u d hd _ mask,
    packet7C3NativeWickRoutedIntegral_eq_of_connected D z j A σ hc w α u d hd F mask]
  have hk (k : NativeLoopSpace A σ hc) :
      (if (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0 then
        nativeRoutedWeight D z j A σ hc w α u k *
          ∏ v, if mask v (nativeWordLabels σ w α ∘ fun i => A.routedSlotsEquiv d hd ⟨v, i⟩) then
            s v * F v (nativeWordLabels σ w α ∘ fun i => A.routedSlotsEquiv d hd ⟨v, i⟩)
              (nativeWordMomenta D A σ hc w α u k ∘ fun i => A.routedSlotsEquiv d hd ⟨v, i⟩)
            else 0
        else 0) =
      (∏ v, s v) * (if (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0 then
        nativeRoutedWeight D z j A σ hc w α u k *
          ∏ v, if mask v (nativeWordLabels σ w α ∘ fun i => A.routedSlotsEquiv d hd ⟨v, i⟩) then
            F v (nativeWordLabels σ w α ∘ fun i => A.routedSlotsEquiv d hd ⟨v, i⟩)
              (nativeWordMomenta D A σ hc w α u k ∘ fun i => A.routedSlotsEquiv d hd ⟨v, i⟩)
            else 0
        else 0) := by
    split_ifs
    · have h1 : ∀ v, (if mask v (nativeWordLabels σ w α ∘ fun i => A.routedSlotsEquiv d hd ⟨v, i⟩)
          then s v * F v (nativeWordLabels σ w α ∘ fun i => A.routedSlotsEquiv d hd ⟨v, i⟩)
            (nativeWordMomenta D A σ hc w α u k ∘ fun i => A.routedSlotsEquiv d hd ⟨v, i⟩) else 0) =
          s v * (if mask v (nativeWordLabels σ w α ∘ fun i => A.routedSlotsEquiv d hd ⟨v, i⟩)
          then F v (nativeWordLabels σ w α ∘ fun i => A.routedSlotsEquiv d hd ⟨v, i⟩)
            (nativeWordMomenta D A σ hc w α u k ∘ fun i => A.routedSlotsEquiv d hd ⟨v, i⟩) else 0) :=
        fun v => by split_ifs <;> simp
      simp_rw [h1]
      rw [Finset.prod_mul_distrib]
      ring
    · simp
  simp_rw [hk]
  rw [integral_const_mul]
  ring

end Scalar

section Perms

variable (D : AdaptedInfraredCutoffData) {I : Type*} (deg : I → ℕ)
  (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool) (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- One summand of `planeLabelTerm`: the plane leaf symbol of the label `ℓ` read through the
permutation `π` of the `N` slots, with the sign of `π`. -/
@[expose] noncomputable def planePermLeaf (N : ℕ) (ℓ : I) (π : Equiv.Perm (Fin N))
    (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ) : ℂ :=
  if h : deg ℓ = N then
    (Equiv.Perm.sign π : ℂ) *
      planeColourLeaf (r := 0) (f := fun _ => deg ℓ) (v := 0) D (col ℓ) (U ℓ) (dirs ℓ)
        (fun x => β (π (Fin.cast h x))) (fun x => p (π (Fin.cast h x)))
  else 0

theorem planeLabelTerm_eq_sum (N : ℕ) (ℓ : I) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ) :
    planeLabelTerm D deg col dirs U N ℓ β p = ∑ π, planePermLeaf D deg col dirs U N ℓ π β p := by
  by_cases h : deg ℓ = N
  · simp [planeLabelTerm, planePermLeaf, h]
  · simp [planeLabelTerm, planePermLeaf, h]

theorem continuous_planePermLeaf (N : ℕ) (ℓ : I) (π : Equiv.Perm (Fin N)) (β : Fin N → Fin 4)
    [IsFiniteMeasure (U ℓ).variation] :
    Continuous (fun p : Fin N → ℝ × ℝ => planePermLeaf D deg col dirs U N ℓ π β p) := by
  unfold planePermLeaf
  by_cases h : deg ℓ = N
  · simp only [h, dite_true]
    exact continuous_const.mul ((continuous_planeColourLeaf D (r := 0) (f := fun _ => deg ℓ)
      (v := 0) (col ℓ) (U ℓ) (dirs ℓ) _).comp (continuous_pi fun x => continuous_apply _))
  · simp only [h, dite_false]
    exact continuous_const

theorem norm_planePermLeaf_le (N : ℕ) (ℓ : I) (π : Equiv.Perm (Fin N)) (β : Fin N → Fin 4)
    (p : Fin N → ℝ × ℝ) [IsFiniteMeasure (U ℓ).variation] {R : ℝ} (hR : 0 ≤ R)
    (hp : ∀ i, momentumNorm (D.A (p i)) ≤ R) :
    ‖planePermLeaf D deg col dirs U N ℓ π β p‖ ≤ if deg ℓ = N then
      (planeSlotConst D * R) ^ (∑ x, (dirs ℓ x).length) * (U ℓ).variation.real Set.univ
      else 0 := by
  unfold planePermLeaf
  by_cases h : deg ℓ = N
  · simp only [h, dite_true, ite_true]
    rw [norm_mul]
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
  · simp [h]

end Perms

section LabelPerms

variable (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {r q n : ℕ}
  (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1))) (σ : Equiv.Perm (Fin q))
  (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ)
  {I : Type*} [Countable I] (deg : I → ℕ)
  (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool) (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- The routed integral of a connected matching whose leaves have the plane label-sum form is the
sum over the tuples of labels and over the tuples of slot permutations of the degree factors times
the routed integrals of the signed plane leaf symbols read through the permutations. -/
theorem packet7C3NativeWickRoutedIntegral_hasSum_labelPerms (hz : ‖z j‖ < 1)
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
        ∑ π : (∀ v : Fin r, Equiv.Perm (Fin (d v + 2))), (∏ v, c (d v + 2)) *
          packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
            (fun v β p => planePermLeaf D deg col dirs U (d v + 2) (ℓ v) (π v) β p) mask)
      (packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
        (fun v β p => (K v).symbol (d v + 1) β p) mask) := by
  have hR : 0 ≤ 2 * infraredScale D.shell j :=
    mul_nonneg zero_le_two (div_pos D.shell.dStar.property (by positivity)).le
  have h := packet7C3NativeWickRoutedIntegral_hasSum_labels D z j A σ w α u deg col dirs U hz d hd
    mask c K hInv hsize hu hsupp
  have hfun : (fun ℓ : Fin r → I => packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
        (fun v β p => c (d v + 2) * planeLabelTerm D deg col dirs U (d v + 2) (ℓ v) β p) mask) =
      fun ℓ : Fin r → I =>
        ∑ π : (∀ v : Fin r, Equiv.Perm (Fin (d v + 2))), (∏ v, c (d v + 2)) *
          packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
            (fun v β p => planePermLeaf D deg col dirs U (d v + 2) (ℓ v) (π v) β p) mask := by
    funext ℓ
    have hrew : (fun (v : Fin r) (β : Fin (d v + 2) → Fin 4) (p : Fin (d v + 2) → ℝ × ℝ) =>
        c (d v + 2) * planeLabelTerm D deg col dirs U (d v + 2) (ℓ v) β p) =
        fun v β p => ∑ π : Equiv.Perm (Fin (d v + 2)),
          c (d v + 2) * planePermLeaf D deg col dirs U (d v + 2) (ℓ v) π β p := by
      funext v β p
      rw [planeLabelTerm_eq_sum, Finset.mul_sum]
    rw [hrew, packet7C3NativeWickRoutedIntegral_perm_expand D z j A σ w α u hz d hd mask
      (fun v π β p => c (d v + 2) * planePermLeaf D deg col dirs U (d v + 2) (ℓ v) π β p)
      (fun v π β => by
        have := hsize.1 (ℓ v)
        exact continuous_const.mul (continuous_planePermLeaf D deg col dirs U _ (ℓ v) π β))
      (fun v => ‖c (d v + 2)‖ * ((planeSlotConst D * (2 * infraredScale D.shell j)) ^
        (∑ x, (dirs (ℓ v) x).length) * (U (ℓ v)).variation.real Set.univ))
      (fun v π β p _ hn => by
        have := hsize.1 (ℓ v)
        rw [norm_mul]
        have h1 := norm_planePermLeaf_le D deg col dirs U _ (ℓ v) π β p hR fun i => (hn i).le
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (norm_nonneg _)
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (pow_nonneg (mul_nonneg (planeSlotConst_nonneg D) hR) _)
            ENNReal.toReal_nonneg) hu hsupp]
    refine Finset.sum_congr rfl fun π _ => ?_
    exact packet7C3NativeWickRoutedIntegral_mul_const D z j A σ w α u d hd mask
      (fun v => c (d v + 2))
      (fun v β p => planePermLeaf D deg col dirs U (d v + 2) (ℓ v) (π v) β p)
  rw [hfun] at h
  exact h

/-- The `t`-form of `packet7C3NativeWickRoutedIntegral_hasSum_labelPerms` for the sum over the
matchings and the line flavours, for a retained word of positive degree `t`. -/
theorem latticeRoutedSumT_hasSum_labelPerms (hz : ‖z j‖ < 1) {t : ℕ} (ht : 0 < t)
    (A : GaussianOccurrenceFamily (Fin r) (q + q + t))
    (α : Fin t → Fin 4) (u : Fin t → ℝ × ℝ)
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
        ∑ π : (∀ v : Fin r, Equiv.Perm (Fin (d v + 2))), (∏ v, c (d v + 2)) *
          latticeRoutedSumT D z j ht A α u d hd
            (fun v β p => planePermLeaf D deg col dirs U (d v + 2) (ℓ v) (π v) β p) mask)
      (latticeRoutedSumT D z j ht A α u d hd
        (fun v β p => (K v).symbol (d v + 1) β p) mask) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  simp only [latticeRoutedSumT_succ]
  have hfun : ∀ ℓ : Fin r → I,
      (∑ π : (∀ v : Fin r, Equiv.Perm (Fin (d v + 2))), (∏ v, c (d v + 2)) *
        ∑ σ : Equiv.Perm (Fin q), ∑ w : Fin q → Fin 2,
          packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
            (fun v β p => planePermLeaf D deg col dirs U (d v + 2) (ℓ v) (π v) β p) mask) =
      ∑ σ : Equiv.Perm (Fin q), ∑ w : Fin q → Fin 2,
        ∑ π : (∀ v : Fin r, Equiv.Perm (Fin (d v + 2))), (∏ v, c (d v + 2)) *
          packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
            (fun v β p => planePermLeaf D deg col dirs U (d v + 2) (ℓ v) (π v) β p) mask := by
    intro ℓ
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
  simp only [hfun]
  exact hasSum_sum fun σ _ => hasSum_sum fun w _ =>
    packet7C3NativeWickRoutedIntegral_hasSum_labelPerms D z j A σ w α u deg col dirs U hz d hd mask
      c K hInv hsize hu hsupp

end LabelPerms

end TiltedIsing.Impl.Reference.Packet7R1
