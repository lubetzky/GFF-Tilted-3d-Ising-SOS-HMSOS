-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeFixedPeriodFullWardTestTransport
public import TiltedIsing.Impl.RG.ReferenceLatticeHigherSourceBound
import TiltedIsing.Impl.RG.ReferenceLatticeWardFourierInversion
import all TiltedIsing.Impl.RG.ReferenceLatticeHigherAnnularSource
import all TiltedIsing.Impl.Reference.GMT17NativeCutoffScalar
import all TiltedIsing.Impl.Reference.C3WardCovariance
import all TiltedIsing.Impl.Reference.C3WardLabelledWeight
import Mathlib.Tactic

/-! # Restricting annular source insertions to a finite carrier -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped FourierTransform SchwartzMap
open TiltedIsing.Impl.Reference.GMT17Native
open TiltedIsing.Impl.Reference

/-- The Fourier coefficient of the finite annular source is the sampled
Schwartz test, including samples whose value is zero. -/
theorem packet9_referenceLatticeWardSourceCoefficient_annularSource
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (J : Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hJ : ∀ ω, HasCompactSupport (𝓕 (J ω : ReferenceSamplingPlane → ℂ)))
    (ω : Bool) (p : ℤ × ℤ) :
    referenceLatticeWardSourceCoefficient
      (referenceLatticeAnnularSource B hB J hJ) ω p =
        𝓕 (J ω : ReferenceSamplingPlane → ℂ)
          (referenceLatticeFourierFrequency B hB p) := by
  classical
  let S (ν : Bool) :=
    (referenceLatticeFourierFrequency_support_finite B hB
      (𝓕 (J ν : ReferenceSamplingPlane → ℂ)) (hJ ν)).toFinset
  let A (ν : Bool) (q : ℤ × ℤ) :=
    𝓕 (J ν : ReferenceSamplingPlane → ℂ) (referenceLatticeFourierFrequency B hB q)
  let T (ν : Bool) (q : ℤ × ℤ) : ReferenceDensityTorusSourceTerm :=
    ⟨ν, q, A ν q⟩
  have hinj (ν : Bool) : Function.Injective (T ν) := by
    intro q r h
    exact congrArg ReferenceDensityTorusSourceTerm.momentum h
  have hdisj : ∀ ν ∈ (Finset.univ : Finset Bool),
      ∀ μ ∈ (Finset.univ : Finset Bool), ν ≠ μ →
        Disjoint ((S ν).image (T ν)) ((S μ).image (T μ)) := by
    intro ν hν μ hμ hνμ
    refine Finset.disjoint_left.mpr ?_
    intro j hjν hjμ
    obtain ⟨q, hq, heqν⟩ := Finset.mem_image.mp hjν
    obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hjμ
    have hchir : ν = μ := by
      calc
        ν = (T ν q).chirality := by rfl
        _ = (T μ r).chirality := by rw [heqν, heq]
        _ = μ := by rfl
    exact hνμ hchir
  have hsource : referenceLatticeAnnularSource B hB J hJ =
      (Finset.univ : Finset Bool).biUnion (fun ν => (S ν).image (T ν)) := by
    ext j
    simp [referenceLatticeAnnularSource, S, A, T]
  rw [hsource]
  unfold referenceLatticeWardSourceCoefficient
  rw [Finset.sum_biUnion hdisj]
  simp_rw [Finset.sum_image (fun _ _ _ _ heq => (hinj _ heq))]
  simp only [T, A, Finset.mem_univ, Finset.sum_ite_eq', ite_true]
  cases ω with
  | false =>
      by_cases hvalue :
          𝓕 (J false : ReferenceSamplingPlane → ℂ)
              (referenceLatticeFourierFrequency B hB p) = 0
      · have hp : p ∉ S false := by
          simpa [S, Set.mem_setOf_eq] using hvalue
        simp [S, A, hp, hvalue]
      · have hp : p ∈ S false := by
          simpa [S, Set.mem_setOf_eq] using hvalue
        simp [S, A, hp, hvalue]
  | true =>
      by_cases hvalue :
          𝓕 (J true : ReferenceSamplingPlane → ℂ)
              (referenceLatticeFourierFrequency B hB p) = 0
      · have hp : p ∉ S true := by
          simpa [S, Set.mem_setOf_eq] using hvalue
        simp [S, A, hp, hvalue]
      · have hp : p ∈ S true := by
          simpa [S, Set.mem_setOf_eq] using hvalue
        simp [S, A, hp, hvalue]

/-- A carrier density mode vanishes when its transfer is not a difference of
two retained reference modes. -/
theorem packet9_referenceCarrierDensityFourier_eq_zero_of_not_mem
    (D : ReferenceLatticeCarrierDatum) (ω : Bool) (p : ℤ × ℤ)
    (hp : p ∉ referenceLatticeCarrierDifferenceSet D) :
    referenceLatticeCarrierDensityFourier D ω p = 0 := by
  classical
  unfold referenceLatticeCarrierDensityFourier TiltedIsing.Impl.Grassmann.bilinearForm
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  have hentry : referenceLatticeCarrierDensityMatrix D ω p i j = 0 := by
    simp only [referenceLatticeCarrierDensityMatrix]
    split_ifs with h
    · apply False.elim
      apply hp
      apply Finset.mem_image.mpr
      refine ⟨((referenceLatticeCarrierDecode D i).2,
        (referenceLatticeCarrierDecode D j).2), Finset.mem_univ _, ?_⟩
      exact h.2.2
    · rfl
  rw [hentry, zero_smul]

/-- The honeycomb carrier transfers are contained in the finite Ward
transfer set at the same period and UV cutoff. -/
theorem packet9_referenceCarrierDifferenceSet_subset_wardTransfer
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (L : ℝ) (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :
    referenceLatticeCarrierDifferenceSet
        (referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N) ⊆
      packet7C3WardTransferSet L N := by
  intro k hk
  obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hk
  have ha := ((packet7C3WardActiveMode_mem_irModes G hχ L hL N a.val).mp a.property).1
  have hb := ((packet7C3WardActiveMode_mem_irModes G hχ L hL N b.val).mp b.property).1
  exact Finset.mem_image.mpr ⟨(b.val, a.val), Finset.mem_product.mpr ⟨hb, ha⟩, rfl⟩

/-- The carrier source insertion is the finite Fourier coefficient sum whenever
the density modes vanish outside the chosen transfer set. -/
theorem packet9_referenceCarrierSourceInsertion_eq_finiteCoefficientSum
    (D : ReferenceLatticeCarrierDatum) (J : ReferenceDensityTorusSource)
    (F : Finset (ℤ × ℤ))
    (hzero : ∀ ω p, p ∉ F → referenceLatticeCarrierDensityFourier D ω p = 0) :
    referenceLatticeCarrierSourceInsertion D J =
      ∑ ω : Bool, ∑ p ∈ F,
        referenceLatticeWardSourceCoefficient J ω p •
          referenceLatticeCarrierDensityFourier D ω p := by
  classical
  let f (ω : Bool) (p : ℤ × ℤ) (j : ReferenceDensityTorusSourceTerm) :=
    (if j.chirality = ω ∧ j.momentum = p then j.coefficient else 0) •
      referenceLatticeCarrierDensityFourier D ω p
  symm
  calc
    _ = ∑ ω : Bool, ∑ p ∈ F, ∑ j ∈ J, f ω p j := by
      simp only [referenceLatticeWardSourceCoefficient, Finset.sum_smul, f]
    _ = ∑ ω : Bool, ∑ j ∈ J, ∑ p ∈ F, f ω p j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j ∈ J, ∑ ω : Bool, ∑ p ∈ F, f ω p j := Finset.sum_comm
    _ = _ := by
      unfold referenceLatticeCarrierSourceInsertion
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases hp : j.momentum ∈ F
      · calc
          _ = ∑ ω : Bool, if j.chirality = ω then
                j.coefficient • referenceLatticeCarrierDensityFourier D ω j.momentum else 0 := by
            apply Finset.sum_congr rfl
            intro ω hω
            by_cases hωj : j.chirality = ω
            · simp [f, hωj, hp, ite_smul, Finset.sum_ite_eq']
            · simp [f, hωj]
          _ = _ := by simp [Finset.sum_ite_eq']
      · have hz := hzero j.chirality j.momentum hp
        calc
          _ = 0 := by
            apply Finset.sum_eq_zero
            intro ω hω
            apply Finset.sum_eq_zero
            intro p hpF
            by_cases hωj : j.chirality = ω
            · have hpj : j.momentum ≠ p := by
                intro heq
                subst p
                exact hp hpF
              simp [f, hωj, hpj]
            · simp [f, hωj]
          _ = j.coefficient • referenceLatticeCarrierDensityFourier D j.chirality j.momentum := by
            simp [hz]

/-- The full annular source insertion on the honeycomb carrier is the
Ward transfer sum, with the Fourier test in original reference length units. -/
theorem packet9_referenceCarrierAnnularSourceInsertion_eq_wardTransferSum
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (L : ℝ) (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ)
    (J : Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hJ : ∀ ω, HasCompactSupport (𝓕 (J ω : ReferenceSamplingPlane → ℂ))) :
    referenceLatticeCarrierSourceInsertion
        (referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N)
        (referenceLatticeAnnularSource (L • 1) hB J hJ) =
      ∑ ω : Bool, ∑ p ∈ packet7C3WardTransferSet L N,
        𝓕 (J ω : ReferenceSamplingPlane → ℂ)
          (referenceLatticeFourierFrequency (L • 1) hB p) •
          referenceLatticeCarrierDensityFourier
            (referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N) ω p := by
  classical
  let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
  let F := referenceLatticeCarrierDifferenceSet D
  let T := packet7C3WardTransferSet L N
  have hzero (ω : Bool) (p : ℤ × ℤ) (hp : p ∉ F) :
      referenceLatticeCarrierDensityFourier D ω p = 0 :=
    packet9_referenceCarrierDensityFourier_eq_zero_of_not_mem D ω p hp
  have hsubset : F ⊆ T := by
    simpa [D, F, T] using
      packet9_referenceCarrierDifferenceSet_subset_wardTransfer G hχ L hL hB N
  calc
    referenceLatticeCarrierSourceInsertion D (referenceLatticeAnnularSource (L • 1) hB J hJ) =
        ∑ ω : Bool, ∑ p ∈ F,
          referenceLatticeWardSourceCoefficient
            (referenceLatticeAnnularSource (L • 1) hB J hJ) ω p •
            referenceLatticeCarrierDensityFourier D ω p :=
      packet9_referenceCarrierSourceInsertion_eq_finiteCoefficientSum D _ F hzero
    _ = ∑ ω : Bool, ∑ p ∈ F,
          𝓕 (J ω : ReferenceSamplingPlane → ℂ)
            (referenceLatticeFourierFrequency (L • 1) hB p) •
            referenceLatticeCarrierDensityFourier D ω p := by
      apply Finset.sum_congr rfl
      intro ω hω
      apply Finset.sum_congr rfl
      intro p hp
      rw [packet9_referenceLatticeWardSourceCoefficient_annularSource
        (L • 1) hB J hJ ω p]
    _ = ∑ ω : Bool, ∑ p ∈ T,
          𝓕 (J ω : ReferenceSamplingPlane → ℂ)
            (referenceLatticeFourierFrequency (L • 1) hB p) •
            referenceLatticeCarrierDensityFourier D ω p := by
      apply Finset.sum_congr rfl
      intro ω hω
      apply Finset.sum_subset hsubset
      intro p hp hpF
      simp [hzero ω p hpF]

end TiltedIsing.Impl.RG
