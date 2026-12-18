-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardTestedTransfer
public import TiltedIsing.Impl.RG.ReferenceLatticeSquareInstance
import TiltedIsing.Impl.RG.ReferenceLatticeBubble
import Mathlib.Tactic

/-! # Both cutoff limits of the tested equal-label Ward carrier

The proof of Proposition 5.50 [`thm:sharp-source-flow`]. Compact support selects finite periodic
transfer labels at every period. The UV limit precedes the period limit
and uses the original adapted length units.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem squarePeriod_puncturedTest_finite
    (L : ℝ) (hL : 0 < L) (φ : (ℝ × ℝ) → ℂ) (hc : HasCompactSupport φ) (hzero : φ 0 = 0) :
    ∃ T : Finset (ℤ × ℤ), (∀ k ∈ T, k ≠ 0) ∧
      ∀ k ∉ T, φ (referenceLatticePeriodicMomentum (L • 1) k) = 0 := by
  classical
  obtain ⟨R, hR⟩ := hc.bddAbove_image (continuous_norm.continuousOn)
  let s := 2 * Real.pi / L
  have hs : 0 < s := by positivity
  let N : ℤ := ⌈R / s⌉
  let T := (Finset.Icc (-N) N).product (Finset.Icc (-N) N)
  refine ⟨T.erase 0, fun k hk => (Finset.mem_erase.mp hk).1, ?_⟩
  intro k hk
  by_contra hz
  let p := referenceLatticePeriodicMomentum (L • 1) k
  have hp : p ∈ tsupport φ := subset_closure hz
  have hnorm : ‖p‖ ≤ R := hR ⟨p,hp,rfl⟩
  have hp' : p = (s * (k.1 : ℝ), s * (k.2 : ℝ)) :=
    referenceLatticePeriodicMomentum_smul_one_eq hL.ne' k
  have hbound₁ : |(k.1 : ℝ)| ≤ (N : ℝ) := by
    apply le_trans ?_ (Int.le_ceil _)
    apply (le_div_iff₀ hs).mpr
    rw [mul_comm, ← abs_of_pos hs, ← abs_mul, ← show p.1 = s * (k.1 : ℝ) from congrArg Prod.fst hp']
    exact (show |p.1| ≤ ‖p‖ from by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _).trans hnorm
  have hbound₂ : |(k.2 : ℝ)| ≤ (N : ℝ) := by
    apply le_trans ?_ (Int.le_ceil _)
    apply (le_div_iff₀ hs).mpr
    rw [mul_comm, ← abs_of_pos hs, ← abs_mul, ← show p.2 = s * (k.2 : ℝ) from congrArg Prod.snd hp']
    exact (show |p.2| ≤ ‖p‖ from by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _).trans hnorm
  have hk₁ : -N ≤ k.1 ∧ k.1 ≤ N := by
    exact_mod_cast (abs_le.mp hbound₁)
  have hk₂ : -N ≤ k.2 ∧ k.2 ≤ N := by
    exact_mod_cast (abs_le.mp hbound₂)
  have hk₀ : k ≠ 0 := by
    intro h
    apply hz
    subst k
    rw [referenceLatticePeriodicMomentum_smul_one_eq hL.ne']
    simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, mul_zero]
    exact hzero
  exact hk (Finset.mem_erase.mpr ⟨hk₀, Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr hk₁, Finset.mem_Icc.mpr hk₂⟩⟩)

private theorem squarePeriod_testedRiemannSum
    (P : GMT20WardTorusParameters) {w : ℝ} (hP : ReferenceLatticeWardHasGaussianWidth P w)
    (u : ℂ) (hu : ‖u / ((4 * Real.pi : ℝ) : ℂ)‖ < 1) (ω : Bool)
    (φ : (ℝ × ℝ) → ℂ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun L : Set.Ici (1 : ℝ) =>
      let B := Real.sqrt (L.val^2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (referenceLatticeVolume B : ℂ)⁻¹ * ∑' k : ℤ × ℤ,
        (let p := referenceLatticePeriodicMomentum B k
         φ p * packet7C3WardSameMultiplier P u ω p))
      atTop (𝓝 ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ *
        ∫ p, φ p * packet7C3WardSameMultiplier P u ω p)) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Set (Matrix (Fin 2) (Fin 2) ℝ) := {S}
  have hvol : ∀ A ∈ K, referenceLatticeVolume A = 1 := by
    intro A hA
    rw [show A = S from hA]
    simp [S, referenceLatticeVolume]
  have ht : Tendsto (fun L : Set.Ici (1 : ℝ) => L.val) atTop atTop :=
    tendsto_atTop_atTop.mpr fun c =>
      ⟨⟨max c 1, le_max_right _ _⟩, fun L h => (le_max_left c 1).trans h⟩
  have ht' : Tendsto (fun L : Set.Ici (1 : ℝ) => Real.sqrt (L.val^2)) atTop atTop :=
    ht.congr (fun L => (Real.sqrt_sq (zero_le_one.trans L.property)).symm)
  have hS : ∀ᶠ _ : Set.Ici (1 : ℝ) in atTop, S ∈ K := Eventually.of_forall fun _ => rfl
  exact packet7C3WardSameMultiplier_periodicRiemannSum (fun _ : Set.Ici (1 : ℝ) => S)
    (fun L => Real.sqrt (L.val^2)) K isCompact_singleton hvol hS ht' P hP u hu ω φ hφ hc

/-- For every punctured compact Fourier test, the two labelled canonical
carrier has an iterated UV and area limit equal to the tested full Ward
multiplier. The complex coupling radius is chosen before the area, test
and chirality. -/
theorem packet7C3WardSameMultiplier_testedNestedLimit
    (P : GMT20WardTorusParameters) {w : ℝ} (hw : 0 < w)
    (hP : ReferenceLatticeWardHasGaussianWidth P w) (χ : ReferenceLatticeProfile) :
    ∃ ε > (0 : ℝ), ∀ (u : ℂ), ‖u‖ < ε →
      ∀ (ω : Bool) (φ : (ℝ × ℝ) → ℂ), Continuous φ → HasCompactSupport φ → φ 0 = 0 →
        let B (L : Set.Ici (1 : ℝ)) := Real.sqrt (L.val^2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
        let hL (L : Set.Ici (1 : ℝ)) : (0 : ℝ) < L.val := zero_lt_one.trans_le L.property
        let hB L := referenceLattice_smul_one_det_ne_zero
          (Real.sqrt_pos.mpr (pow_pos (hL L) 2)).ne'
        let D L := referenceLatticeDatum χ (B L) (hB L)
        let p L := referenceLatticePeriodicMomentum (B L)
        let v L k := P.adaptedPotentialFourier (p L k)
        let J (k : ℤ × ℤ) : Fin 2 → ReferenceDensityTorusSource :=
          fun i => if i = 0 then {⟨ω, k, 1⟩} else {⟨ω, -k, 1⟩}
        let W L k N A := referenceLatticeCarrierWardInsertion (D L N) u (v L)
          (referenceLatticeCarrierHigherSourceProduct (D L N) (J k) A)
        ∃ U : Set.Ici (1 : ℝ) → ℂ,
          (∀ L, Tendsto (fun N => ∑' k, φ (p L k) *
            referenceTorus_terminalCoefficient (W L k N) (W L k N ∅)) atTop (𝓝 (U L))) ∧
          Tendsto U atTop (𝓝 ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ *
            ∫ p, φ p * packet7C3WardSameMultiplier P u ω p)) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Set (Matrix (Fin 2) (Fin 2) ℝ) := {S}
  have hK : IsCompact K := isCompact_singleton
  have hvol : ∀ S' ∈ K, referenceLatticeVolume S' = 1 := by
    intro S' hS
    have h : S' = S := hS
    rw [h]
    simp [S, referenceLatticeVolume]
  obtain ⟨ε, hε, H⟩ :=
    packet7C3WardSameMultiplier_finiteTransfer P hP hw le_rfl χ K hK hvol
  refine ⟨min ε (4 * Real.pi), lt_min hε (by positivity), ?_⟩
  intro u hu ω φ hφ hc hzero B hL hB D p v J W
  let U (L : Set.Ici (1 : ℝ)) :=
    (referenceLatticeVolume (B L) : ℂ)⁻¹ *
      ∑' k, φ (p L k) * packet7C3WardSameMultiplier P u ω (p L k)
  refine ⟨U, ?_, ?_⟩
  · intro L
    obtain ⟨T, hT, hzero'⟩ := squarePeriod_puncturedTest_finite L.val (hL L) φ hc hzero
    have hgrid : B L = L.val • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      change Real.sqrt (L.val^2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = _
      rw [Real.sqrt_sq (hL L).le]
    have hTzero (k : ℤ × ℤ) (hk : k ∉ T) : φ (p L k) = 0 := by
      change φ (referenceLatticePeriodicMomentum (B L) k) = 0
      rw [hgrid]
      exact hzero' k hk
    have hV : 1 ≤ L.val^2 := one_le_pow₀ L.property
    have hlim : Tendsto (fun N => ∑ k ∈ T, φ (p L k) *
      referenceTorus_terminalCoefficient (W L k N) (W L k N ∅)) atTop
      (𝓝 (∑ k ∈ T, φ (p L k) * ((referenceLatticeVolume (B L) : ℂ)⁻¹ *
        packet7C3WardSameMultiplier P u ω (p L k)))) :=
      H S (by rfl) (L.val^2) hV (hB L) T hT ω u
        (hu.trans_le (min_le_left _ _)) (fun k => φ (p L k))
    have hU : U L = ∑ k ∈ T, φ (p L k) * ((referenceLatticeVolume (B L) : ℂ)⁻¹ *
        packet7C3WardSameMultiplier P u ω (p L k)) := by
      unfold U
      rw [tsum_eq_sum (s := T) (fun k hk => by rw [hTzero k hk, zero_mul]), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hU]
    refine hlim.congr fun N => ?_
    symm
    exact tsum_eq_sum (s := T) (fun k hk => by rw [hTzero k hk, zero_mul])
  · have hu' : ‖u / ((4 * Real.pi : ℝ) : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (div_lt_one (by positivity)).mpr (hu.trans_le (min_le_right _ _))
    exact squarePeriod_testedRiemannSum P hP u hu' ω φ hφ hc

end TiltedIsing.Impl.Reference
