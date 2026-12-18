-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBranchTerm
import Mathlib.Tactic

/-! # Vertex-dependent label families in the plane label chain

The homogeneous label chain `packet7C3NativeWickRoutedIntegral_hasSum_labelPerms` to
`oneStepColorContraction_symbol_hasSum_datumTerm` takes one label family for all vertices of the
contracted tuple. The one-source (marked) step needs a family that depends on the vertex: the
marked vertex carries labels of the one-source sector, the others labels of the ordinary sector.
Here the family is `ι : Fin r → Type*` with per-vertex data `deg col dirs U`, and the per-vertex
invariants `hInv v`, `hsize v` for per-vertex kernels `K v`. Every statement specializes to its
homogeneous counterpart by `ι = fun _ => I`. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

section LabelPermsDep

variable (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {r q n : ℕ}
  (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1))) (σ : Equiv.Perm (Fin q))
  (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ)
  {ι : Fin r → Type*} [∀ v, Countable (ι v)] (deg : ∀ v, ι v → ℕ)
  (col : ∀ v ℓ, Fin (deg v ℓ) → Bool × Bool) (dirs : ∀ v ℓ, Fin (deg v ℓ) → List (Fin 2))
  (U : ∀ v ℓ, VectorMeasure ((Fin (deg v ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- Vertex-dependent version of `packet7C3NativeWickRoutedIntegral_hasSum_labels`. -/
theorem packet7C3NativeWickRoutedIntegral_hasSum_labelsDep (hz : ‖z j‖ < 1)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (c : ℕ → ℂ) (K : Fin r → JetKernel D.shell.p)
    (hInv : ∀ v, PlaneLeafSymbolInv D (deg v) (col v) (dirs v) (U v) j c (K v))
    (hsize : ∀ v, PlaneLabelSizeData D (deg v) (dirs v) (U v) (2 * infraredScale D.shell j))
    (hu : ∀ i, momentumNorm (D.A (u i)) < 2 * infraredScale D.shell j)
    (hsupp : ∀ (f : Fin 2) (m : ℝ × ℝ),
      (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j (z j)
        (packet7C3Chirality (referenceLatticeOrientedFlavor D f))
        ((packet7C3Parameters D).chartInv m) ≠ 0 →
      momentumNorm (D.A m) < 2 * infraredScale D.shell j) :
    HasSum (fun ℓ : (∀ v, ι v) =>
        packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
          (fun v β p => c (d v + 2) * planeLabelTerm D (deg v) (col v) (dirs v) (U v)
            (d v + 2) (ℓ v) β p) mask)
      (packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
        (fun v β p => (K v).symbol (d v + 1) β p) mask) := by
  have hR : 0 ≤ 2 * infraredScale D.shell j :=
    mul_nonneg zero_le_two (div_pos D.shell.dStar.property (by positivity)).le
  refine packet7C3NativeWickRoutedIntegral_hasSum_tuples D z j A σ w α u hz d hd mask
    (ι := ι) (fun v ℓ β p => c (d v + 2) * planeLabelTerm D (deg v) (col v) (dirs v) (U v)
      (d v + 2) ℓ β p)
    (fun v β p => (K v).symbol (d v + 1) β p) ?_ ?_
    (fun v ℓ => ‖c (d v + 2)‖ * ((d v + 2).factorial * (if deg v ℓ = d v + 2 then
      (planeSlotConst D * (2 * infraredScale D.shell j)) ^ (∑ x, (dirs v ℓ x).length) *
        (U v ℓ).variation.real Set.univ else 0))) ?_ ?_ ?_ hu hsupp
  · intro v ℓ β
    have := (hsize v).1 ℓ
    exact continuous_const.mul (continuous_planeLabelTerm D (deg v) (col v) (dirs v) (U v) _ ℓ β)
  · intro v β p _ hnorm hcons
    exact hInv v (d v) β p hnorm hcons
  · intro v ℓ
    refine mul_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    split_ifs
    · exact mul_nonneg (pow_nonneg (mul_nonneg (planeSlotConst_nonneg D) hR) _)
        ENNReal.toReal_nonneg
    · exact le_rfl
  · intro v
    exact (((hsize v).2 (d v + 2)).mul_left (((d v + 2).factorial : ℝ))).mul_left ‖c (d v + 2)‖
  · intro v ℓ β p _ hnorm
    have := (hsize v).1 ℓ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_planeLabelTerm_le D (deg v) (col v) (dirs v) (U v)
      _ ℓ β p hR fun i => (hnorm i).le) (norm_nonneg _)

/-- Vertex-dependent version of `packet7C3NativeWickRoutedIntegral_hasSum_labelPerms`. -/
theorem packet7C3NativeWickRoutedIntegral_hasSum_labelPermsDep (hz : ‖z j‖ < 1)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (c : ℕ → ℂ) (K : Fin r → JetKernel D.shell.p)
    (hInv : ∀ v, PlaneLeafSymbolInv D (deg v) (col v) (dirs v) (U v) j c (K v))
    (hsize : ∀ v, PlaneLabelSizeData D (deg v) (dirs v) (U v) (2 * infraredScale D.shell j))
    (hu : ∀ i, momentumNorm (D.A (u i)) < 2 * infraredScale D.shell j)
    (hsupp : ∀ (f : Fin 2) (m : ℝ × ℝ),
      (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j (z j)
        (packet7C3Chirality (referenceLatticeOrientedFlavor D f))
        ((packet7C3Parameters D).chartInv m) ≠ 0 →
      momentumNorm (D.A m) < 2 * infraredScale D.shell j) :
    HasSum (fun ℓ : (∀ v, ι v) =>
        ∑ π : (∀ v : Fin r, Equiv.Perm (Fin (d v + 2))), (∏ v, c (d v + 2)) *
          packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
            (fun v β p => planePermLeaf D (deg v) (col v) (dirs v) (U v) (d v + 2) (ℓ v) (π v)
              β p) mask)
      (packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
        (fun v β p => (K v).symbol (d v + 1) β p) mask) := by
  have hR : 0 ≤ 2 * infraredScale D.shell j :=
    mul_nonneg zero_le_two (div_pos D.shell.dStar.property (by positivity)).le
  have h := packet7C3NativeWickRoutedIntegral_hasSum_labelsDep D z j A σ w α u deg col dirs U hz d
    hd mask c K hInv hsize hu hsupp
  have hfun : (fun ℓ : (∀ v, ι v) => packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
        (fun v β p => c (d v + 2) * planeLabelTerm D (deg v) (col v) (dirs v) (U v) (d v + 2)
          (ℓ v) β p) mask) =
      fun ℓ : (∀ v, ι v) =>
        ∑ π : (∀ v : Fin r, Equiv.Perm (Fin (d v + 2))), (∏ v, c (d v + 2)) *
          packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
            (fun v β p => planePermLeaf D (deg v) (col v) (dirs v) (U v) (d v + 2) (ℓ v) (π v)
              β p) mask := by
    funext ℓ
    have hrew : (fun (v : Fin r) (β : Fin (d v + 2) → Fin 4) (p : Fin (d v + 2) → ℝ × ℝ) =>
        c (d v + 2) * planeLabelTerm D (deg v) (col v) (dirs v) (U v) (d v + 2) (ℓ v) β p) =
        fun v β p => ∑ π : Equiv.Perm (Fin (d v + 2)),
          c (d v + 2) * planePermLeaf D (deg v) (col v) (dirs v) (U v) (d v + 2) (ℓ v) π β p := by
      funext v β p
      rw [planeLabelTerm_eq_sum, Finset.mul_sum]
    rw [hrew, packet7C3NativeWickRoutedIntegral_perm_expand D z j A σ w α u hz d hd mask
      (fun v π β p => c (d v + 2) *
        planePermLeaf D (deg v) (col v) (dirs v) (U v) (d v + 2) (ℓ v) π β p)
      (fun v π β => by
        have := (hsize v).1 (ℓ v)
        exact continuous_const.mul
          (continuous_planePermLeaf D (deg v) (col v) (dirs v) (U v) _ (ℓ v) π β))
      (fun v => ‖c (d v + 2)‖ * ((planeSlotConst D * (2 * infraredScale D.shell j)) ^
        (∑ x, (dirs v (ℓ v) x).length) * (U v (ℓ v)).variation.real Set.univ))
      (fun v π β p _ hn => by
        have := (hsize v).1 (ℓ v)
        rw [norm_mul]
        have h1 := norm_planePermLeaf_le D (deg v) (col v) (dirs v) (U v) _ (ℓ v) π β p hR
          fun i => (hn i).le
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (norm_nonneg _)
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (pow_nonneg (mul_nonneg (planeSlotConst_nonneg D) hR) _)
            ENNReal.toReal_nonneg) hu hsupp]
    refine Finset.sum_congr rfl fun π _ => ?_
    exact packet7C3NativeWickRoutedIntegral_mul_const D z j A σ w α u d hd mask
      (fun v => c (d v + 2))
      (fun v β p => planePermLeaf D (deg v) (col v) (dirs v) (U v) (d v + 2) (ℓ v) (π v) β p)
  rw [hfun] at h
  exact h

/-- Vertex-dependent version of `latticeRoutedSumT_hasSum_labelPerms`. -/
theorem latticeRoutedSumT_hasSum_labelPermsDep (hz : ‖z j‖ < 1) {t : ℕ} (ht : 0 < t)
    (A : GaussianOccurrenceFamily (Fin r) (q + q + t))
    (α : Fin t → Fin 4) (u : Fin t → ℝ × ℝ)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (c : ℕ → ℂ) (K : Fin r → JetKernel D.shell.p)
    (hInv : ∀ v, PlaneLeafSymbolInv D (deg v) (col v) (dirs v) (U v) j c (K v))
    (hsize : ∀ v, PlaneLabelSizeData D (deg v) (dirs v) (U v) (2 * infraredScale D.shell j))
    (hu : ∀ i, momentumNorm (D.A (u i)) < 2 * infraredScale D.shell j)
    (hsupp : ∀ (f : Fin 2) (m : ℝ × ℝ),
      (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j (z j)
        (packet7C3Chirality (referenceLatticeOrientedFlavor D f))
        ((packet7C3Parameters D).chartInv m) ≠ 0 →
      momentumNorm (D.A m) < 2 * infraredScale D.shell j) :
    HasSum (fun ℓ : (∀ v, ι v) =>
        ∑ π : (∀ v : Fin r, Equiv.Perm (Fin (d v + 2))), (∏ v, c (d v + 2)) *
          latticeRoutedSumT D z j ht A α u d hd
            (fun v β p => planePermLeaf D (deg v) (col v) (dirs v) (U v) (d v + 2) (ℓ v) (π v)
              β p) mask)
      (latticeRoutedSumT D z j ht A α u d hd
        (fun v β p => (K v).symbol (d v + 1) β p) mask) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  simp only [latticeRoutedSumT_succ]
  have hfun : ∀ ℓ : (∀ v, ι v),
      (∑ π : (∀ v : Fin r, Equiv.Perm (Fin (d v + 2))), (∏ v, c (d v + 2)) *
        ∑ σ : Equiv.Perm (Fin q), ∑ w : Fin q → Fin 2,
          packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
            (fun v β p => planePermLeaf D (deg v) (col v) (dirs v) (U v) (d v + 2) (ℓ v) (π v)
              β p) mask) =
      ∑ σ : Equiv.Perm (Fin q), ∑ w : Fin q → Fin 2,
        ∑ π : (∀ v : Fin r, Equiv.Perm (Fin (d v + 2))), (∏ v, c (d v + 2)) *
          packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
            (fun v β p => planePermLeaf D (deg v) (col v) (dirs v) (U v) (d v + 2) (ℓ v) (π v)
              β p) mask := by
    intro ℓ
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
  simp only [hfun]
  exact hasSum_sum fun σ _ => hasSum_sum fun w _ =>
    packet7C3NativeWickRoutedIntegral_hasSum_labelPermsDep D z j A σ w α u deg col dirs U hz d hd
      mask c K hInv hsize hu hsupp

end LabelPermsDep

section DatumDep

variable {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
  {b₀ : ℝ} (B : VacuumPacketOneMember W support s b₀)
  (i : W.weights × DressedSourceParameter s.val b₀) (z : ℕ → ℂ) (j : ℕ)

/-- Vertex-dependent version of `oneStepMaskedContraction_symbol_hasSum_labels`. -/
theorem oneStepMaskedContraction_symbol_hasSum_labelsDep (hz : ‖z j‖ < 1)
    {r q t m : ℕ} [Nonempty (Fin r)] (hm : m + 2 = t)
    (A : GaussianOccurrenceFamily (Fin r) (q + q + t)) (ht2 : 2 ≤ t)
    (heven : ∀ v, Even (A.words v).length)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel (packet7C3SelectedChart B i).shell.p)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hK : ∀ v, (K v).FiniteAt κ ρ s')
    (hExact : ∀ v, (K v).ExactMomentumSupport
      (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    {ι : Fin r → Type*} [∀ v, Countable (ι v)] (deg : ∀ v, ι v → ℕ)
    (col : ∀ v ℓ, Fin (deg v ℓ) → Bool × Bool) (dirs : ∀ v ℓ, Fin (deg v ℓ) → List (Fin 2))
    (U : ∀ v ℓ, VectorMeasure ((Fin (deg v ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (c : ℕ → ℂ)
    (hInv : ∀ v, PlaneLeafSymbolInv (packet7C3SelectedChart B i) (deg v) (col v) (dirs v) (U v) j
      c (K v))
    (hsize : ∀ v, PlaneLabelSizeData (packet7C3SelectedChart B i) (deg v) (dirs v) (U v)
      (2 * infraredScale (packet7C3SelectedChart B i).shell j))
    (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0) :
    let D := packet7C3SelectedChart B i
    let g := sourceRGShellPairing D (criticalComplexShells D z true j)
    let M (v : Fin r) (c : Fin (A.words v).length → JetLeg) :=
      mask v (fun k => (c (Fin.cast (hd v).symm k)).1)
    HasSum (fun ℓ : (∀ v, ι v) => (t.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin t),
        (Equiv.Perm.sign π : ℂ) * (A.wickSign *
          ∑ πi : (∀ v : Fin r, Equiv.Perm (Fin (d v + 2))), (∏ v, c (d v + 2)) *
            latticeRoutedSumT D z j (by omega) A
              (fun k => α (finCongr hm.symm (π k))) (fun k => u (finCongr hm.symm (π k))) d hd
              (fun v β' p' => planePermLeaf D (deg v) (col v) (dirs v) (U v) (d v + 2) (ℓ v)
                (πi v) β' p') mask))
      ((JetKernel.oneStepMaskedContraction g A ht2 heven M K).symbol (m + 1) α u) := by
  intro D g M
  rw [oneStepMaskedContraction_symbol_eq_latticeRoutedSumT B i z j hz hm A ht2 heven d hd K mask S
    hκ hρ hK hExact α u huA hcons]
  refine HasSum.mul_left _ ?_
  refine hasSum_sum fun π _ => ?_
  refine HasSum.mul_left _ ?_
  refine HasSum.mul_left _ ?_
  exact latticeRoutedSumT_hasSum_labelPermsDep D z j deg col dirs U hz (by omega) A _ _ d hd mask c
    K hInv hsize (fun k => huA _) (packet7C3Selected_shellMultiplier_support B i j z)

/-- Vertex-dependent version of `oneStepColorContraction_symbol_hasSum_datumTerm`: the input
kernels `K v` of the contraction may differ from vertex to vertex, each satisfying the plane leaf
invariant for its own label family. -/
theorem oneStepColorContraction_symbol_hasSum_datumTermDep (hz : ‖z j‖ < 1)
    {r m : ℕ} (Dd : JetKernelOneStepColorDatum (r + 1))
    (K : Fin (r + 1) → JetKernel (packet7C3SelectedChart B i).shell.p)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hK : ∀ v, (K v).FiniteAt κ ρ s')
    (hExact : ∀ v, (K v).ExactMomentumSupport
      (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    {ι : Fin (r + 1) → Type*} [∀ v, Countable (ι v)] (deg : ∀ v, ι v → ℕ)
    (col : ∀ v ℓ, Fin (deg v ℓ) → Bool × Bool) (dirs : ∀ v ℓ, Fin (deg v ℓ) → List (Fin 2))
    (U : ∀ v ℓ, VectorMeasure ((Fin (deg v ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (c : ℕ → ℂ)
    (hInv : ∀ v, PlaneLeafSymbolInv (packet7C3SelectedChart B i) (deg v) (col v) (dirs v) (U v) j
      c (K v))
    (hsize : ∀ v, PlaneLabelSizeData (packet7C3SelectedChart B i) (deg v) (dirs v) (U v)
      (2 * infraredScale (packet7C3SelectedChart B i).shell j))
    (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0)
    (g : JetKernelOneStepPairingData (packet7C3SelectedChart B i).shell.p)
    (hg : g = sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) :
    HasSum (fun ℓ : (∀ v, ι v) => ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
        datumTerm (packet7C3SelectedChart B i) z j c (fun v => col v (ℓ v)) (fun v => U v (ℓ v))
          (fun v => dirs v (ℓ v)) α u Dd πin)
      ((JetKernel.oneStepColorContraction g (r + 1) Dd K).symbol (m + 1) α u) := by
  by_cases hext : Dd.external = m + 2
  · subst hg
    letI : Nonempty (Fin (r + 1)) := ⟨⟨0, Dd.arity_pos⟩⟩
    have h := oneStepMaskedContraction_symbol_hasSum_labelsDep B i z j hz
      (r := r + 1) (q := Dd.pairs) hext.symm Dd.family Dd.nonconstant
      (fun v => (congrArg Even (Dd.length v)).mpr (Dd.even v)) Dd.degree Dd.length
      K (latticeDatumMask Dd) S hκ hρ hK hExact deg col dirs U c hInv hsize α u huA hcons
    have hmask := datum_mask_eq Dd
    unfold JetKernel.oneStepColorContraction
    rw [hmask]
    convert h using 1
    case e'_6 => rfl
    funext ℓ
    unfold datumTerm
    simp only [dite_eq_left hext]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  · have h0 : ∀ ℓ : (∀ v, ι v),
        ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
          datumTerm (packet7C3SelectedChart B i) z j c (fun v => col v (ℓ v))
            (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u Dd πin = 0 := fun ℓ =>
      Finset.sum_eq_zero fun πin _ => by
        unfold datumTerm
        rw [dite_eq_right hext]
    have hs0 : (JetKernel.oneStepColorContraction g (r + 1) Dd K).symbol (m + 1) α u = 0 := by
      letI : Nonempty (Fin (r + 1)) := ⟨⟨0, Dd.arity_pos⟩⟩
      unfold JetKernel.oneStepColorContraction
      exact oneStepMaskedContraction_symbol_eq_zero_of_ne _ Dd.family Dd.nonconstant _ _ _
        (fun hh => hext hh.symm) α u
    simp only [h0, hs0]
    exact hasSum_zero

end DatumDep

end TiltedIsing.Impl.Reference.Packet7R1
