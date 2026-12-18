-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeFixedPeriodFiniteVacuum
public import TiltedIsing.Impl.RG.NativeFixedPeriodCommonDisc
import all TiltedIsing.Impl.RG.NativeFixedPeriodFiniteVacuum
import Mathlib.Tactic

/-! # A common finite-vacuum disc on a profile-fixed chart family -/

public section

open Filter

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters

/-- A common normalized-coupling radius that directly supplies finite-vacuum
nonvanishing throughout a family of charts. -/
def Packet9SelectedFiniteVacuumUniformRadius {ι : Type*}
    (D : ι → AdaptedInfraredCutoffData) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ i (u : ℝ) (L : ℝ), 1 ≤ L →
    (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 →
    ‖(u : ℂ) / ((packet7C3Parameters (D i)).discriminant : ℂ)‖ ≤ r →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      packet9FinitePartition (D i) u L (n : ℤ) ≠ 0

private theorem packet9_referenceProfile_eq_of_chartProfile
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData)
    (hχ : ∀ i q, (D i).shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (i j : ι) :
    (D i).shell.referenceLatticeProfile = (D j).shell.referenceLatticeProfile := by
  have hfun : (D i).shell.referenceLatticeProfile.chi =
      (D j).shell.referenceLatticeProfile.chi := by
    funext q
    rw [InfraredShellData.referenceLatticeProfile_chi,
      InfraredShellData.referenceLatticeProfile_chi, hχ i, hχ j]
  cases hp : (D i).shell.referenceLatticeProfile with
  | mk chi₁ hg₁ he₁ hr₁ ha₁ ho₁ hz₁ =>
    cases hq : (D j).shell.referenceLatticeProfile with
    | mk chi₂ hg₂ he₂ hr₂ ha₂ ho₂ hz₂ =>
      have hc : chi₁ = chi₂ := by
        funext q
        have hq' := congrFun hfun q
        simpa [hp, hq] using hq'
      subst chi₂
      rfl

private theorem packet9_gaussianWidthFourier_eq (P Q : GMT20WardTorusParameters)
    (p : ℝ × ℝ) :
    (referenceLatticeWardWithGaussianWidth P 1 zero_lt_one).adaptedPotentialFourier p =
      (referenceLatticeWardWithGaussianWidth Q 1 zero_lt_one).adaptedPotentialFourier p := by
  rw [referenceLatticeWardWithGaussianWidth_hasWidth P 1 zero_lt_one,
    referenceLatticeWardWithGaussianWidth_hasWidth Q 1 zero_lt_one]

/-- The unit-carrier reference vacuum estimate has one positive radius for
every chart with the same radial cutoff profile. The Gaussian potential is
reset to width one in the finite partition readout, so no selected-chart
width enters this radius. -/
theorem packet9_selectedFiniteVacuumUniformRadius_of_chartProfile
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData)
    (hχ : ∀ i q, (D i).shell.chi q = GMT17Native.chartProfile (momentumNorm q)) :
    Packet9SelectedFiniteVacuumUniformRadius D := by
  classical
  by_cases he : IsEmpty ι
  · refine ⟨1, zero_lt_one, ?_⟩
    intro i
    exact isEmptyElim i
  · letI : Nonempty ι := not_isEmpty_iff.mp he
    let i₀ : ι := Classical.choice inferInstance
    let χ₀ := (D i₀).shell.referenceLatticeProfile
    let P₀ := referenceLatticeWardWithGaussianWidth
      (referenceLatticeDimerFixedWardParameters (D i₀)) 1 zero_lt_one
    have hP₀ : ReferenceLatticeWardHasGaussianWidth P₀ 1 :=
      referenceLatticeWardWithGaussianWidth_hasWidth
        (referenceLatticeDimerFixedWardParameters (D i₀)) 1 zero_lt_one
    let K : Set (Matrix (Fin 2) (Fin 2) ℝ) := {1}
    have hK : IsCompact K := isCompact_singleton
    have hvol : ∀ S ∈ K, referenceLatticeVolume S = 1 := by
      intro S hS
      rw [Set.mem_singleton_iff.mp hS]
      simp [referenceLatticeVolume]
    obtain ⟨r, hr, hbound⟩ :=
      referenceLatticeWardVacuum_unitCarrier_eventually_norm_ge_of_gaussianWidth
        P₀ hP₀ zero_lt_one le_rfl χ₀ K hK hvol
    refine ⟨r, hr, ?_⟩
    intro i u L hL hB hu
    have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
    have hV : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL
    have hroot : Real.sqrt (L ^ 2) = L := Real.sqrt_sq (le_of_lt hLpos)
    have hB' : (Real.sqrt (L ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
      simpa only [hroot] using hB
    obtain ⟨δ, hδ, hN⟩ := hbound 1 (by simp [K]) (L ^ 2) hV hB'
    let gRef : ℂ := (u : ℂ) / ((packet7C3Parameters (D i)).discriminant : ℂ)
    have hprofile : (D i).shell.referenceLatticeProfile = χ₀ :=
      packet9_referenceProfile_eq_of_chartProfile D hχ i i₀
    let Qᵢ := referenceLatticeWardWithGaussianWidth
      (referenceLatticeDimerFixedWardParameters (D i)) 1 zero_lt_one
    have hpotential (p : ℝ × ℝ) :
        P₀.adaptedPotentialFourier p = Qᵢ.adaptedPotentialFourier p := by
      exact packet9_gaussianWidthFourier_eq P₀
        (referenceLatticeDimerFixedWardParameters (D i)) p
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hN] with n hn
    have hLower := hn gRef (by simpa only [gRef] using hu)
    have hLower' : δ ≤ ‖referenceLatticeTorusPartition χ₀
        (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) hB n gRef
        (fun p => P₀.adaptedPotentialFourier
          (referenceLatticePeriodicMomentum (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) p)) ∅‖ := by
      simpa only [hroot] using hLower
    have hRead := packet9_nativeFinitePartition_eq_referenceWardPartition
      (D i) (hχ i) (packet7C3Parameters (D i)) rfl
      (referenceLatticeDimerFixedWardParameters (D i)) L hLpos hB n (u : ℂ)
    have hRead' :
        gmt20FinitePartition (packet7C3Parameters (D i)) packet7C3UVProfile
          packet7Gaussian (u : ℂ) L (n : ℤ) =
        referenceLatticeTorusPartition (D i).shell.referenceLatticeProfile
          (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) hB n
          ((u : ℂ) / ((packet7C3Parameters (D i)).discriminant : ℂ))
          (fun p => Qᵢ.adaptedPotentialFourier
            (referenceLatticePeriodicMomentum (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) p)) ∅ := by
      simpa only [Packet9NativeFixedPeriodFiniteVacuumReadoutEq] using hRead
    have hEq : packet9FinitePartition (D i) u L (n : ℤ) =
        referenceLatticeTorusPartition χ₀ (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) hB n
          gRef (fun p => P₀.adaptedPotentialFourier
            (referenceLatticePeriodicMomentum (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) p)) ∅ := by
      rw [packet9FinitePartition, hRead']
      simp only [gRef]
      rw [hprofile]
      congr 1
    have hnorm : δ ≤ ‖packet9FinitePartition (D i) u L (n : ℤ)‖ := by
      rw [hEq]
      exact hLower'
    intro hz
    have hzNorm : ‖packet9FinitePartition (D i) u L (n : ℤ)‖ = 0 := by
      rw [hz]
      simp
    rw [hzNorm] at hnorm
    exact (not_le_of_gt hδ) hnorm

/-- The DF coupling decay and selected discriminant floor place the selected
coupling inside the common finite-vacuum disc eventually. -/
theorem packet9_selectedFamilyFiniteVacuum_eventually_ne_zero_of_commonRadius
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData)
    (hχ : ∀ i q, (D i).shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (selected : ℝ → ι) (u scale : ℝ → ℝ)
    {B q C d : ℝ} (hq : 0 < q) (hd : 0 < d)
    (hRadius : Packet9SelectedFiniteVacuumUniformRadius D)
    (hCoupling : ∀ β, |u β| ≤ |C| * scale β)
    (hScale : ∀ᶠ β : ℝ in atTop,
      scale β ≤ coefficientRgMovingScale B q β)
    (hDiscriminant : ∀ β,
      d ≤ (packet7C3Parameters (D (selected β))).discriminant) :
    ∀ᶠ β : ℝ in atTop, ∀ L : ℝ, 1 ≤ L →
      ∀ hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0,
        ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
          packet9FinitePartition (D (selected β)) (u β) L (n : ℤ) ≠ 0 := by
  rcases hRadius with ⟨r, hr, hVac⟩
  have hsmall := packet9_selectedCoupling_eventually_mem_disc_of_rate
    hq hd hr u scale (fun β => (packet7C3Parameters (D (selected β))).discriminant)
    hCoupling hScale hDiscriminant
  filter_upwards [hsmall] with β hβ
  intro L hL hB
  exact hVac (selected β) (u β) L hL hB (hβ.le)

#print Packet9SelectedFiniteVacuumUniformRadius

end TiltedIsing.Impl.RG.Weak51
