-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuumAnchoredScalar
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import Mathlib.Tactic

/-! # Ordinary sampled vacuum row masses from the incoming jet chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Recover the coefficient of a sampled quotient site word directly
from its incoming ordinary jet chart. -/
@[expose] noncomputable def witnessEndpointSampledOrdinaryCoefficient
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ)
    (u : FiniteVolumeJetChart Γ) {d : ℕ} (i : FiniteVolumeBBFSiteWordIndex Γ d) : ℂ :=
  finiteVolumeBBFSiteWordCoefficient Γ τ (finiteVolumeJetChartDecode Γ κ ρ s u)
    (fun k => (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)) i

set_option backward.isDefEq.respectTransparency false in
/-- For a fixed ordered colour word, the actual ordinary site coefficient
is translation invariant and its rescaled pinned mass is the chart's
colour mass. The same statement handles a transported occurrence
length and pivot, as used by the sampled scalar (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledOrdinaryRow_pinned_mass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (u : FiniteVolumeJetChart Γ) {d n : ℕ} (k : Fin (2 * d)) (hlen : n = k.val + 2)
    (b : Fin (k.val + 2) → Bool) (he : Even (k.val + 2)) :
    let K (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) :=
      let y (j : Fin (k.val + 2)) := (α (Fin.cast hlen.symm j), x (Fin.cast hlen.symm j))
      if ∀ j, decide ((y j).1.1.val % 2 = 0) = b j then
        witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ s u
          ⟨k, (finiteVolumeBBFSiteWordCoordinates Γ _).symm y⟩
      else 0
    (∀ α x t, K α (fun j => x j + t) = K α x) ∧
    (∑ y : {y : Fin n → JetLeg × Q[Γ] // (y (Fin.cast hlen.symm 0)).2 = 0},
      ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2)) *
        ‖witnessEndpointRescaledVacuumRow s ρ K
          (fun j => (y.val j).1) (fun j => (y.val j).2)‖) =
      finiteVolumeJetChartColorMass Γ u k.val b := by
  subst n
  intro K
  have hK (α : Fin (k.val + 2) → JetLeg) (x : Fin (k.val + 2) → Q[Γ]) :
      K α x = ((k.val + 2).factorial : ℂ)⁻¹ *
        finiteVolumeBBFPhysicalInput Γ τ κ ρ s u k.val b α x := by
    let y (j : Fin (k.val + 2)) := (α j, x j)
    let i : FiniteVolumeBBFSiteWordIndex Γ d :=
      ⟨k, (finiteVolumeBBFSiteWordCoordinates Γ _).symm y⟩
    have hi : finiteVolumeBBFSiteWordCoordinates Γ _ i.2 = y :=
      Equiv.apply_symm_apply _ _
    have hcoeff := finiteVolumeBBFSiteWordCoefficient_eq_physicalInput Γ τ κ ρ s u i
    change witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ s u i =
      ((k.val + 2).factorial : ℂ)⁻¹ *
      finiteVolumeBBFPhysicalInput Γ τ κ ρ s u k.val
        (fun j => decide (((finiteVolumeBBFSiteWordCoordinates Γ _ i.2) j).1.1.val % 2 = 0))
        (fun j => ((finiteVolumeBBFSiteWordCoordinates Γ _ i.2) j).1)
        (fun j => ((finiteVolumeBBFSiteWordCoordinates Γ _ i.2) j).2) at hcoeff
    rw [hi] at hcoeff
    change (if ∀ j, decide ((α j).1.val % 2 = 0) = b j then
      witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ s u i else 0) = _
    by_cases hb : ∀ j, decide ((α j).1.val % 2 = 0) = b j
    · rw [ite_eq_left hb]
      simpa only [y, funext hb] using hcoeff
    · have hb' : ¬ jetKernelOneStepWordColorMask b α :=
        fun h => hb (congrFun ((jetKernelOneStepWordColorMask_iff b α).mp h))
      simp only [ite_eq_right hb, finiteVolumeBBFPhysicalInput, ite_eq_right hb', mul_zero]
  constructor
  · intro α x t
    simp only [hK, finiteVolumeBBFPhysicalInput, add_sub_add_right_eq_sub]
  · have hu (α : Fin (k.val + 2) → JetLeg) (x : Fin (k.val + 2) → Q[Γ]) :
        witnessEndpointRescaledVacuumRow s ρ K α x =
          ((k.val + 2).factorial : ℂ)⁻¹ *
            finiteVolumeBBFRescaledInput Γ τ κ s u k.val b α x := by
      rw [witnessEndpointRescaledVacuumRow, hK,
        finiteVolumeBBFRescaledInput_eq_scaled_physical Γ τ κ ρ s hρ hs u k.val he,
        Finset.prod_pow_eq_pow_sum, ← jetWordOrder]
      push_cast
      rw [mul_pow]
      ring
    simp only [hu, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum := finiteVolumeBBFRescaledInput_pinned_mass Γ τ hτ κ s hs u k.val b 0
    rw [tsum_fintype] at hsum
    change (∑ y : {y : Fin (k.val + 2) → JetLeg × Q[Γ] // (y 0).2 = 0}, _) = _
    simp_rw [mul_left_comm ((s ^ 2)⁻¹ * _)]
    rw [← Finset.mul_sum, hsum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- The ordinary mass of the finite site-word input is bounded by the
incoming chart norm, with no degree or colour multiplicity cost. -/
theorem witnessEndpoint_sampledOrdinaryColourMass_total_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (u : FiniteVolumeJetChart Γ) (d : ℕ) :
    (∑ z : WitnessEndpointSampledWordColour d, finiteVolumeJetChartColorMass Γ u z.1.val z.2) ≤
      ‖u‖ := by
  rw [Fintype.sum_sigma]
  simp only [finiteVolumeJetChartColorMass_sum]
  obtain ⟨hs, hnorm⟩ := finiteVolumeJetChartDegreeMass_tsum Γ u
  let e : Fin (2 * d) ↪ ℕ := ⟨Fin.val, fun _ _ h => Fin.ext h⟩
  change (∑ z : Fin (2 * d), finiteVolumeJetChartDegreeMass Γ u (e z)) ≤ ‖u‖
  rw [← Finset.sum_map Finset.univ e, ← hnorm]
  exact hs.sum_le_tsum _ (fun j _ => finiteVolumeJetChartDegreeMass_nonneg Γ u j)

/-- The normalized absolute input mass of the distinguished row in a
single degree and colour sector. The sum includes the displacement
from its fixed insertion anchor to the first occurrence. -/
@[expose] noncomputable def witnessEndpointSampledMarkedColourMass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (κ ρ s : ℝ) (anchor : Q[Γ])
    (z : WitnessEndpointSampledWordColour d) : ℝ :=
  let K (α : Fin (z.1.val + 2) → JetLeg) (x : Fin (z.1.val + 2) → Q[Γ]) :=
    if ∀ j, decide ((α j).1.val % 2 = 0) = z.2 j then
      mark ⟨z.1, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (fun j => (α j, x j))⟩
    else 0
  ∑ y : Fin (z.1.val + 2) → JetLeg × Q[Γ],
    (((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y j).2)) *
      finiteVolumeJetBBFLineWeight Γ κ s (anchor - (y 0).2)) *
      ‖witnessEndpointRescaledVacuumRow s ρ K (fun j => (y j).1) (fun j => (y j).2)‖

private theorem sampledMarkedColourMass_transport
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d n : ℕ}
    (mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (κ ρ s : ℝ) (anchor : Q[Γ])
    (z : WitnessEndpointSampledWordColour d) (hlen : n = z.1.val + 2) :
    let K (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) :=
      let y (j : Fin (z.1.val + 2)) := (α (Fin.cast hlen.symm j), x (Fin.cast hlen.symm j))
      if ∀ j, decide ((y j).1.1.val % 2 = 0) = z.2 j then
        mark ⟨z.1, (finiteVolumeBBFSiteWordCoordinates Γ _).symm y⟩
      else 0
    (∑ y : Fin n → JetLeg × Q[Γ],
      (((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y j).2)) *
        finiteVolumeJetBBFLineWeight Γ κ s (anchor - (y (Fin.cast hlen.symm 0)).2)) *
        ‖witnessEndpointRescaledVacuumRow s ρ K (fun j => (y j).1) (fun j => (y j).2)‖) =
      witnessEndpointSampledMarkedColourMass Γ mark κ ρ s anchor z := by
  subst n
  rfl

/-- The input mass of one marked colour sector uses the diameter of
the complete word with the insertion site adjoined. -/
@[expose] noncomputable def witnessEndpointSampledRootClusterColourMass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (κ ρ s : ℝ) (anchor : Q[Γ])
    (z : WitnessEndpointSampledWordColour d) : ℝ :=
  let K (α : Fin (z.1.val + 2) → JetLeg) (x : Fin (z.1.val + 2) → Q[Γ]) :=
    if ∀ j, decide ((α j).1.val % 2 = 0) = z.2 j then
      mark ⟨z.1, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (fun j => (α j, x j))⟩
    else 0
  ∑ y : Fin (z.1.val + 2) → JetLeg × Q[Γ],
    ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor (fun j => (y j).2))) *
      ‖witnessEndpointRescaledVacuumRow s ρ K (fun j => (y j).1) (fun j => (y j).2)‖

private theorem sampledRootClusterColourMass_transport
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d n : ℕ}
    (mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (κ ρ s : ℝ) (anchor : Q[Γ])
    (z : WitnessEndpointSampledWordColour d) (hlen : n = z.1.val + 2) :
    let K (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) :=
      let y (j : Fin (z.1.val + 2)) := (α (Fin.cast hlen.symm j), x (Fin.cast hlen.symm j))
      if ∀ j, decide ((y j).1.1.val % 2 = 0) = z.2 j then
        mark ⟨z.1, (finiteVolumeBBFSiteWordCoordinates Γ _).symm y⟩
      else 0
    (∑ y : Fin n → JetLeg × Q[Γ],
      ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor (fun j => (y j).2))) *
        ‖witnessEndpointRescaledVacuumRow s ρ K (fun j => (y j).1) (fun j => (y j).2)‖) =
      witnessEndpointSampledRootClusterColourMass Γ mark κ ρ s anchor z := by
  subst n
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- For the actual ordinary chart coefficients, every required
fibre bound is given by the ordinary colour mass and the absolute
anchored mass of the distinguished coefficient (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledAnchoredRows_of_chart
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (anchor : Q[Γ])
    (u : FiniteVolumeJetChart Γ) {d r : ℕ} (mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (root : Fin (r + 1)) (z : Fin (r + 1) → WitnessEndpointSampledWordColour d)
    (he : ∀ i, Even ((z i).1.val + 2)) :
    WitnessEndpointSampledAnchoredRows Γ (fun i => (z i).1) (fun i => (z i).2)
      (witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ s u) mark root κ ρ s anchor
      (fun i => if i = root then witnessEndpointSampledRootClusterColourMass Γ mark κ ρ s anchor (z i)
        else finiteVolumeJetChartColorMass Γ u (z i).1.val (z i).2) := by
  unfold WitnessEndpointSampledAnchoredRows
  intro U degree slot role q hb σ a hlen pivot K Ku W
  refine ⟨?_, ?_, ?_⟩
  · intro i hi α x t
    have h := (witnessEndpoint_sampledOrdinaryRow_pinned_mass Γ τ hτ κ ρ s hρ hs u
      (z i).1 (hlen i) (z i).2 (he i)).1 α x t
    simpa only [K, U, ite_eq_right hi] using congrArg norm h
  · intro i hi
    have h := (witnessEndpoint_sampledOrdinaryRow_pinned_mass Γ τ hτ κ ρ s hρ hs u
      (z i).1 (hlen i) (z i).2 (he i)).2
    simpa only [Ku, K, U, W, pivot, ite_eq_right hi] using h.le
  · have h := sampledRootClusterColourMass_transport Γ mark κ ρ s anchor (z root) (hlen root)
    simpa only [Ku, K, U, W, pivot, ite_eq_left rfl, ite_true] using h.le

end TiltedIsing.Impl.Transfer
