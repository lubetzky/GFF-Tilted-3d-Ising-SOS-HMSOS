-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardRouteX
import Mathlib.Tactic

/-! # The route-X vacuum on complex source-coefficient discs -/

public section

open Classical Filter PowerSeries
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- The T6(a) vacuum estimate in the unit-carrier normalization. The complex coupling radius precedes all shapes and areas.
The positive lower bound and the cutoff after which it holds may depend on
the fixed period lattice. -/
theorem referenceLatticeWardVacuum_unitCarrier_eventually_norm_ge_of_gaussianWidth
    (P : GMT20WardTorusParameters) {w δ : ℝ}
    (hP : ReferenceLatticeWardHasGaussianWidth P w) (hδ : 0 < δ) (hw : δ ≤ w)
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ ε > (0 : ℝ), ∀ S ∈ K, ∀ V ≥ (1 : ℝ), let B := Real.sqrt V • S
      ∀ hB : B.det ≠ 0, ∃ d > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
        ∀ g : ℂ, ‖g‖ ≤ ε →
        d ≤ ‖referenceLatticeTorusPartition χ B hB N g
          (fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)) ∅‖ := by
  have hdet (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K) : S.det ≠ 0 := by
    intro hz
    have h := hvol S hS
    simp [referenceLatticeVolume, hz] at h
  obtain ⟨γ, hγ, hAnalytic⟩ :=
    referenceLatticeWardFixedVolumeAnalyticBound_gaussianWidth P hP hδ hw χ K hK hvol
  obtain ⟨C₀, c₀, hC₀, hc₀, hzero⟩ :=
    referenceLatticeWardZeroTransferCoefficient_gaussianWidth_area_uniform P hP
      (hδ.trans_le hw) χ K hK hdet hvol
  obtain ⟨C₁, c₁, hC₁, hc₁, hchain⟩ :=
    referenceLatticeWardExplicitChain_uniformBound_of_gaussianWidth P hP
  let C := max C₀ C₁
  let c := max c₀ c₁
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  have hc : 0 < c := hc₀.trans_le (le_max_left _ _)
  let R := min (γ / 2) (1 / (2 * c))
  have hR : 0 < R := lt_min (half_pos hγ) (by positivity)
  have hRγ : R < γ := (min_le_left _ _).trans_lt (by linarith)
  have hRc : R * c < 1 := by
    have hhalf : R * c ≤ 1 / 2 := by
      apply (le_div_iff₀ hc).mp
      exact (min_le_right _ _).trans (by field_simp <;> norm_num)
    linarith
  let s := R / 2
  have hs : 0 < s := half_pos hR
  have hsR : s < R := by dsimp [s]; linarith
  let Δ := P.discriminant.val
  have hΔ : 0 < Δ := P.discriminant.property
  refine ⟨s / Δ, div_pos hs hΔ, ?_⟩
  intro S hS V hV B hB
  obtain ⟨M, a, ha, hU⟩ := hAnalytic S hS V hV hB
  obtain ⟨b₀, hb₀, hb₀B⟩ := hzero S hS (hdet S hS) V hV hB
  let b := fun k r => if k = 0 then b₀ false r else referenceLatticeWardExplicitChain P B k false r
  have hb (k : ℤ × ℤ) (r : ℕ) :
      Tendsto (fun N => referenceLatticeWardTransferCoefficient P χ B hB N k false r)
        atTop (𝓝 (b k r)) := by
    by_cases hk : k = 0
    · subst k
      simpa only [b, ite_true, referenceLatticeWardTransferCoefficient_zero] using hb₀ false r
    · simpa only [b, if_neg hk] using referenceLatticeWardTransferCoefficient_tendsto_explicitChain_of_gaussianWidth
        P hP (hδ.trans_le hw) χ K hK hdet hvol S hS V hV hB k hk false r
  have hbB (k : ℤ × ℤ) (r : ℕ) : ‖b k r‖ ≤ C * c ^ r := by
    by_cases hk : k = 0
    · simp only [b, hk, ite_true]
      exact (hb₀B false r).trans (mul_le_mul (le_max_left _ _)
        (pow_le_pow_left₀ hc₀.le (le_max_left _ _) _) (by positivity) hC.le)
    · simp only [b, if_neg hk]
      exact (hchain B hB k hk false r).trans (mul_le_mul (le_max_right _ _)
        (pow_le_pow_left₀ hc₁.le (le_max_right _ _) _) (by positivity) hC.le)
  obtain ⟨φ, hφ, _, hzeroFree⟩ :=
    referenceLatticeWardPartition_limit_zeroFree_of_transferLimits_of_gaussianWidth P hP
      (hδ.trans_le hw) χ B hB hU ha.le hC.le hc.le hR hRγ hRc b hb hbB
  obtain ⟨_, d, hd, hdN⟩ := referenceLatticeWardVacuum_eventually_norm_ge_of_zeroFree
    P χ B hB hU hs hsR hRγ φ hφ hzeroFree
  refine ⟨d, hd, ?_⟩
  filter_upwards [hdN] with N hN g hg
  have hgn : ‖(Δ : ℂ) * g‖ ≤ s := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ, mul_comm]
    exact (le_div_iff₀ hΔ).mp hg
  have hread : (∑' n, coeff n (referenceLatticeWardVacuumSeries P χ B hB N) * ((Δ : ℂ) * g) ^ n) =
      referenceLatticeTorusPartition χ B hB N g
        (fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)) ∅ := by
    let D := referenceLatticeDatum χ B hB N
    let v := fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
    let vol := referenceLatticeVolume B
    let hV₀ := (referenceLatticeVolume_pos B hB).ne'
    have h := referenceLatticeCarrierWardTwoSourceSeries_tsum_eq_unitCarrier P D vol hV₀ rfl v
      (fun _ => ∅) ∅ ((Δ : ℂ) * g)
    dsimp only at h
    simp only [Finset.card_empty, pow_zero, Finset.prod_empty, Subalgebra.coe_one, one_mul] at h
    rw [referenceLatticeWardCouplingMultiplier_eq P] at h
    have hΔ₀ : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    rw [← mul_assoc, inv_mul_cancel₀ hΔ₀, one_mul, referenceLatticeCarrierWardInsertion_one] at h
    exact h
  rw [← hread]
  exact hN _ hgn

end TiltedIsing.Impl.RG
