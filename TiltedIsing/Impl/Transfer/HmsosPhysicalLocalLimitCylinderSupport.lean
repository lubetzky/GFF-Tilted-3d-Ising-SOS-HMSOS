-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointStatement
import TiltedIsing.Impl.Transfer.PhysicalPalmLimit

/-! # Support of the limiting HMSOS window laws

The countable discrete window values in §6.3.1 [`sec:hmsos-reconstruction`] allow
arbitrarily large finite-volume realizations of each finite cylinder
seen in a typical limit sample.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge
noncomputable section

/-- Restrict the raw matching and complete window-list observations to
finitely many coordinates of each kind. -/
def hmsosCylinderRecord
    (E : Finset (HexVertex × HexVertex)) (W : Finset (Finset HexVertex))
    (ω : HmsosCommonDiagonalData) : (E → Bool) × (W → HmsosCommonMarkedList) :=
  (fun e => ω.1 e.1, fun A => ω.2 A.1)

theorem hmsosCylinderRecord_continuous
    (E : Finset (HexVertex × HexVertex)) (W : Finset (Finset HexVertex)) :
    Continuous (hmsosCylinderRecord E W) :=
  (continuous_pi fun e => (continuous_apply e.1).comp continuous_fst).prodMk
    (continuous_pi fun A => (continuous_apply A.1).comp continuous_snd)

/-- Every finite part of the raw configuration occurs in complete
finite-volume observations at arbitrarily large indices. -/
def HmsosCylinderApproximable (n Θ₁ Θ₂ : ℕ → ℕ+)
    (observe : ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (ω : HmsosCommonDiagonalData) : Prop :=
  ∀ (E : Finset (HexVertex × HexVertex)) (W : Finset (Finset HexVertex)) (N : ℕ),
    ∃ k : ℕ, N ≤ k ∧ ∃ q : PhysicalHmsosDiagonalOrbit (n k) (Θ₁ k) (Θ₂ k),
      hmsosCylinderRecord E W (physicalPalmDiagonalObservation
        (observe (n k) (Θ₁ k) (Θ₂ k)) q) = hmsosCylinderRecord E W ω

/-- Each finite cylinder of a typical raw sample is seen in a complete
periodic history at arbitrarily large indices of the same approximants.
The matching and all the selected window lists agree simultaneously. -/
theorem hmsosJointLimit_cylinderSupport_ae
    (β θ₁ θ₂ : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ → ℕ+)
    (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (observe : ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hQ : HmsosCommonDiagonalConverges β θ₁ θ₂ observe Q) :
    ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosCylinderApproximable n Θ₁ Θ₂ observe ω := by
  simp only [HmsosCylinderApproximable, ae_all_iff]
  intro E W N
  let C : Set HmsosCommonDiagonalData := hmsosCylinderRecord E W ⁻¹'
    {v | ∃ k : ℕ, N ≤ k ∧ ∃ q : PhysicalHmsosDiagonalOrbit (n k) (Θ₁ k) (Θ₂ k),
      hmsosCylinderRecord E W (physicalPalmDiagonalObservation
        (observe (n k) (Θ₁ k) (Θ₂ k)) q) = v}
  have hC : IsClopen C :=
    (isClopen_discrete _).preimage (hmsosCylinderRecord_continuous E W)
  let μ : ℕ → ProbabilityMeasure HmsosCommonDiagonalData := fun k =>
    physicalPalmDiagonalLaw β hβ (observe (n k) (Θ₁ k) (Θ₂ k))
  have hvanish : ∀ᶠ k in atTop, μ k Cᶜ = 0 := by
    filter_upwards [eventually_ge_atTop N] with k hk
    have ha (q : PhysicalHmsosDiagonalOrbit (n k) (Θ₁ k) (Θ₂ k)) :
        physicalPalmDiagonalObservation (observe (n k) (Θ₁ k) (Θ₂ k)) q ∉ Cᶜ :=
      fun h => h ⟨k, hk, q, rfl⟩
    apply ENNReal.coe_injective
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    change physicalPalmDiagonalMeasure β (observe (n k) (Θ₁ k) (Θ₂ k)) Cᶜ = ↑(0 : NNReal)
    simp [physicalPalmDiagonalMeasure, Measure.smul_apply, Measure.sum_apply _ hC.compl.2.measurableSet,
      Measure.dirac_apply' _ hC.compl.2.measurableSet, ha]
  have hlim := physicalPalm_tendsto_measure_clopen (hQ.2 hβ n Θ₁ Θ₂ hw).1 Cᶜ hC.compl
  change (fun k => μ k Cᶜ) =ᶠ[atTop] (fun _ => 0) at hvanish
  have hzero : Q Cᶜ = 0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hvanish.symm)
  have hz : (Q : Measure HmsosCommonDiagonalData) Cᶜ = 0 := by
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hzero, ENNReal.coe_zero]
  exact (ae_iff (p := fun ω => ω ∈ C)).mpr hz

end
end TiltedIsing.Impl.Transfer
end
