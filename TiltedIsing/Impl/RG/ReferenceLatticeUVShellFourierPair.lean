-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVSmoothedPair
public import TiltedIsing.Impl.RG.ReferenceLatticeShellPoisson
public import TiltedIsing.Impl.RG.ReferenceLatticeOddTrace
public import TiltedIsing.Impl.RG.ReferenceLatticeShellBubble
public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceSymmetry

/-! # Finite Fourier representation of a physical shell pair -/

public section

namespace TiltedIsing.Impl.RG

/-- A physical shell pair is the product of the two normalized finite
Fourier sums. This holds for arbitrary chiralities and exposes the volume
normalization needed when integrating the pair over a period cell. -/
theorem referenceLatticeTorusShellPair_eq_finite_fourier_product
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (h j : ℤ) (hh : h ≤ N) (hj : j ≤ N)
    (ω ν : Bool) (x : ℝ × ℝ) :
    referenceLatticeTorusShellPair χ B h j ω ν (QuotientAddGroup.mk x) =
      ((∑ k ∈ (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset,
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h ω k *
          Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B k) x : ℝ))) /
            (referenceLatticeVolume B : ℂ)) *
      ((∑ k ∈ (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset,
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) j ν k *
          Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B k) x : ℝ))) /
            (referenceLatticeVolume B : ℂ)) := by
  change referenceLatticeTorusShellImageKernel χ B h ω x *
    referenceLatticeTorusShellImageKernel χ B j ν x = _
  rw [referenceLattice_shell_finite_poisson_normalized χ B hB N h hh ω x,
    referenceLattice_shell_finite_poisson_normalized χ B hB N j hj ν x]

/-- Each shell multiplier is odd under the antiperiodic mode inversion.
This fixes the sign of the opposite-momentum term in the shell-pair trace. -/
theorem referenceLatticeShellPropagator_inversion
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ℤ) (ω : Bool) (k : ℤ × ℤ) :
    referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h ω
        (referenceLatticeInversion k) =
      -referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h ω k := by
  have hc (j : ℤ) : referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum B) j
      (referenceLatticeInversion k) =
      referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum B) j k := by
    unfold referenceLatticeScaleCutoff
    rw [referenceLatticeModeMomentum_inversion, smul_neg]
    apply χ.chi_radial
    simp [momentumNorm]
  have hd : referenceDensityShellDispersion ω (-referenceLatticeModeMomentum B k) =
      -referenceDensityShellDispersion ω (referenceLatticeModeMomentum B k) := by
    rw [referenceDensityShellDispersion_eq_linearMap]
    exact map_neg _ _
  simp [referenceLatticeShellPropagator, referenceLatticeShellCutoff, hc,
    referenceLatticeModeMomentum_inversion, hd, div_neg]

/-- On an invertible lattice the antiperiodic momentum labels are unique. -/
theorem referenceLatticeModeMomentum_injective
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    Function.Injective (referenceLatticeModeMomentum B) := by
  intro k l h
  have hc : referenceDensityModeCoordinate k = referenceDensityModeCoordinate l := by
    rw [referenceDensityModeCoordinate_eq_of_latticeMomentum B hB k,
      referenceDensityModeCoordinate_eq_of_latticeMomentum B hB l, h]
  apply Prod.ext
  · have h₁ := congrArg Prod.fst hc
    dsimp [referenceDensityModeCoordinate] at h₁
    exact_mod_cast (show (k.1 : ℝ) = (l.1 : ℝ) by linarith)
  · have h₂ := congrArg Prod.snd hc
    dsimp [referenceDensityModeCoordinate] at h₂
    exact_mod_cast (show (k.2 : ℝ) = (l.2 : ℝ) by linarith)

/-- Two antiperiodic modes have opposite momenta exactly when their labels
are related by central inversion. -/
theorem referenceLatticeModeMomentum_eq_neg_iff
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (k l : ℤ × ℤ) :
    referenceLatticeModeMomentum B l = -referenceLatticeModeMomentum B k ↔
      l = referenceLatticeInversion k := by
  rw [← referenceLatticeModeMomentum_inversion]
  exact (referenceLatticeModeMomentum_injective B hB).eq_iff

/-- The opposite-momentum contribution to a same-chirality shell pair is
minus the zero-transfer bubble, with its volume normalization restored. -/
theorem referenceLattice_oppositeShellPair_sum_eq_neg_bubble
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (h j : ℤ) (ω : Bool) :
    ∑ k : ReferenceLatticeRetainedMode χ B hB N,
      referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h ω k.1 *
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) j ω
          (referenceLatticeInversion k.1) =
      -(referenceLatticeVolume B : ℂ) *
        referenceLatticeFiniteShellPairBubble χ B hB N h j ω 0 := by
  classical
  simp_rw [referenceLatticeShellPropagator_inversion, mul_neg]
  rw [Finset.sum_neg_distrib]
  unfold referenceLatticeFiniteShellPairBubble
  have hv : (referenceLatticeVolume B : ℂ) ≠ 0 := by
    exact_mod_cast (referenceLatticeVolume_pos B hB).ne'
  simp only [add_zero, referenceLatticeTorusShellPropagator]
  simp [← mul_assoc, hv]

/-- Collapsing the finite Fourier double sum onto opposite momenta yields
the zero-transfer bubble. This is the algebraic part of cell orthogonality. -/
theorem referenceLattice_oppositeShellPair_doubleSum_eq_neg_bubble
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (h j : ℤ) (ω : Bool) :
    (∑ k : ReferenceLatticeRetainedMode χ B hB N,
      ∑ l : ReferenceLatticeRetainedMode χ B hB N,
        if l.1 = referenceLatticeInversion k.1 then
          referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h ω k.1 *
            referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) j ω l.1
        else 0) =
      -(referenceLatticeVolume B : ℂ) *
        referenceLatticeFiniteShellPairBubble χ B hB N h j ω 0 := by
  classical
  rw [← referenceLattice_oppositeShellPair_sum_eq_neg_bubble]
  apply Finset.sum_congr rfl
  intro k hk
  let l := referenceLatticeRetainedInversion χ B hB N k
  have heq (x : ReferenceLatticeRetainedMode χ B hB N) :
      x.1 = referenceLatticeInversion k.1 ↔ x = l := by
    constructor
    · intro hx
      apply Subtype.ext
      exact hx
    · rintro rfl
      rfl
  simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

end TiltedIsing.Impl.RG
