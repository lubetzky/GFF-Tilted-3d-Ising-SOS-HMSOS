-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticFeedback
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledIrrelevantCarry
import Mathlib.Tactic

/-! # Phase-weighted local source jets of sampled marked words -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Project the marked coefficients onto the derivative-free quadratic
rows and collapse their positions to the anchor with their twist phases.
For balanced input this retains the ordered black and white labels. -/
@[expose] noncomputable def witnessEndpointSampledLocalJet
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (anchor : Q[Γ])
    (lift : (i : FiniteVolumeBBFSiteWordIndex Γ d) → Fin (i.1.val + 2) → ℤ × ℤ)
    (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (i : FiniteVolumeBBFSiteWordIndex Γ d) : ℂ :=
  if witnessEndpointSampledIsQuadraticJet i then
    witnessEndpointSampledAnchorCoefficient Γ τ anchor m lift i
  else 0

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The local jet projection is contractive in the
anchored norm at each creation shell. Both the phase summation and the
restriction of the derivative orders use constants independent of the
quotient, the twist, and the support. -/
theorem witnessEndpoint_sampledLocalJet_mass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ a x, ‖τ a x‖ = 1)
    (anchor : Q[Γ]) (κ ρ s : ℝ) (hκ : 0 ≤ κ)
    (lift : (i : FiniteVolumeBBFSiteWordIndex Γ d) → Fin (i.1.val + 2) → ℤ × ℤ)
    (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) :
    let W (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor (i.1.val + 2)
        (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    (∑ i, W i * ‖witnessEndpointSampledLocalJet Γ τ anchor lift m i‖) ≤
      ∑ i, W i * ‖m i‖ := by
  intro W
  refine le_trans ?_ (witnessEndpoint_sampledAnchorCoefficient_anchoredMass_le
    Γ τ hτ anchor κ ρ s hκ m lift)
  apply Finset.sum_le_sum
  intro i _
  unfold witnessEndpointSampledLocalJet
  split_ifs
  · exact le_rfl
  · rw [norm_zero, mul_zero]
    unfold witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
    positivity

/-- The spatial collapse commutes with the degree and derivative selector
because its fiber varies only positions. -/
theorem witnessEndpoint_sampledLocalJet_eq_anchorMasked
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (anchor : Q[Γ])
    (lift : (i : FiniteVolumeBBFSiteWordIndex Γ d) → Fin (i.1.val + 2) → ℤ × ℤ)
    (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (i : FiniteVolumeBBFSiteWordIndex Γ d) :
    witnessEndpointSampledLocalJet Γ τ anchor lift m i =
      witnessEndpointSampledAnchorCoefficient Γ τ anchor
        (fun j => if witnessEndpointSampledIsQuadraticJet j then m j else 0) lift i := by
  let coords := finiteVolumeBBFSiteWordCoordinates Γ i.1.val
  let y := coords i.2
  let original (x : Fin (i.1.val + 2) → Q[Γ]) : FiniteVolumeBBFSiteWordIndex Γ d :=
    ⟨i.1, coords.symm (fun l => ((y l).1, x l))⟩
  have hsame (x : Fin (i.1.val + 2) → Q[Γ]) :
      witnessEndpointSampledIsQuadraticJet (original x) ↔ witnessEndpointSampledIsQuadraticJet i := by
    unfold witnessEndpointSampledIsQuadraticJet
    simp only [original, coords, Equiv.apply_symm_apply, y]
  unfold witnessEndpointSampledLocalJet witnessEndpointSampledAnchorCoefficient
  dsimp only
  change (if witnessEndpointSampledIsQuadraticJet i then
      (if ∀ l, (y l).2 = anchor then ∑ x, m (original x) *
        (witnessEndpointSampledWordPhase τ (fun l => (y l).1) (lift (original x)))⁻¹ else 0) else 0) =
    (if ∀ l, (y l).2 = anchor then
      ∑ x, (if witnessEndpointSampledIsQuadraticJet (original x) then m (original x) else 0) *
        (witnessEndpointSampledWordPhase τ (fun l => (y l).1) (lift (original x)))⁻¹ else 0)
  by_cases h : witnessEndpointSampledIsQuadraticJet i <;> simp [hsame, h]

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The local jet and the nonlocal quadratic
remainder have exact complementary coefficients at the anchor.
The chosen lift is zero on a row already at the anchor, as for the
shortest representatives used in the finite-volume comparison. -/
theorem witnessEndpoint_sampledLocalJet_idempotent
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (anchor : Q[Γ])
    (lift : (i : FiniteVolumeBBFSiteWordIndex Γ d) → Fin (i.1.val + 2) → ℤ × ℤ)
    (hzero : ∀ (i : FiniteVolumeBBFSiteWordIndex Γ d),
      (∀ j, (finiteVolumeBBFSiteWordCoordinates Γ i.1.val i.2 j).2 = anchor) → ∀ j, lift i j = 0)
    (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (i : FiniteVolumeBBFSiteWordIndex Γ d) :
    witnessEndpointSampledLocalJet Γ τ anchor lift
        (witnessEndpointSampledLocalJet Γ τ anchor lift m) i =
      witnessEndpointSampledLocalJet Γ τ anchor lift m i := by
  by_cases hj : witnessEndpointSampledIsQuadraticJet i
  · unfold witnessEndpointSampledLocalJet
    simp only [ite_eq_left hj]
    let coords := finiteVolumeBBFSiteWordCoordinates Γ i.1.val
    let y := coords i.2
    by_cases hy : ∀ l, (y l).2 = anchor
    · rw [show witnessEndpointSampledAnchorCoefficient Γ τ anchor m lift i =
          witnessEndpointSampledLocalJet Γ τ anchor lift m i by
          simp only [witnessEndpointSampledLocalJet, ite_eq_left hj]]
      unfold witnessEndpointSampledAnchorCoefficient
      dsimp only
      rw [ite_eq_left hy]
      let original (x : Fin (i.1.val + 2) → Q[Γ]) : FiniteVolumeBBFSiteWordIndex Γ d :=
        ⟨i.1, coords.symm (fun l => ((y l).1, x l))⟩
      let a : Fin (i.1.val + 2) → Q[Γ] := fun _ => anchor
      have hsame : original a = i := by
        have hcoords : coords.symm (fun l => ((y l).1, a l)) = i.2 := by
          apply coords.injective
          rw [Equiv.apply_symm_apply]
          funext l
          exact Prod.ext rfl (hy l).symm
        exact congrArg (fun j => (⟨i.1, j⟩ : FiniteVolumeBBFSiteWordIndex Γ d)) hcoords
      change (∑ x, witnessEndpointSampledLocalJet Γ τ anchor lift m (original x) *
          (witnessEndpointSampledWordPhase τ (fun l => (y l).1) (lift (original x)))⁻¹) = _
      rw [Finset.sum_eq_single a]
      · have hlocal : ∀ l, (finiteVolumeBBFSiteWordCoordinates Γ
            (original a).1.val (original a).2 l).2 = anchor := by
          simp [original, coords, a]
        have hp : witnessEndpointSampledWordPhase τ (fun l => (y l).1) (lift (original a)) = 1 := by
          unfold witnessEndpointSampledWordPhase
          exact Finset.prod_eq_one fun l _ => by
            rw [hzero (original a) hlocal l]
            split_ifs <;> simp
        rw [hp, inv_one, mul_one, hsame]
      · intro x _ hxa
        have hx : ¬ (∀ l, x l = anchor) := fun h => hxa (funext h)
        unfold witnessEndpointSampledLocalJet witnessEndpointSampledAnchorCoefficient
        dsimp only [original, coords]
        simp only [Equiv.apply_symm_apply, ite_eq_right hx, ite_self, zero_mul]
      · simp
    · have h : ¬ ∀ l, ((finiteVolumeBBFSiteWordCoordinates Γ i.1.val) i.2 l).2 = anchor := hy
      simp only [witnessEndpointSampledAnchorCoefficient, ite_eq_right h]
  · simp only [witnessEndpointSampledLocalJet, ite_eq_right hj]

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Subtracting the local jet from the marked
coefficient leaves a remainder with zero phase-weighted local jet.
The remainder includes the derivative and higher-degree coefficients. -/
theorem witnessEndpoint_sampledLocalJet_sub_eq_zero
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (anchor : Q[Γ])
    (lift : (i : FiniteVolumeBBFSiteWordIndex Γ d) → Fin (i.1.val + 2) → ℤ × ℤ)
    (hzero : ∀ (i : FiniteVolumeBBFSiteWordIndex Γ d),
      (∀ j, (finiteVolumeBBFSiteWordCoordinates Γ i.1.val i.2 j).2 = anchor) → ∀ j, lift i j = 0)
    (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (i : FiniteVolumeBBFSiteWordIndex Γ d) :
    witnessEndpointSampledLocalJet Γ τ anchor lift
      (fun j => m j - witnessEndpointSampledLocalJet Γ τ anchor lift m j) i = 0 := by
  let L := witnessEndpointSampledLocalJet Γ τ anchor lift
  have hsub (m₁ m₂ : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) :
      L (fun j => m₁ j - m₂ j) i = L m₁ i - L m₂ i := by
    simp only [L, witnessEndpointSampledLocalJet, witnessEndpointSampledAnchorCoefficient]
    split_ifs <;> simp only [sub_mul, Finset.sum_sub_distrib, sub_self]
  change L (fun j => m j - L m j) i = 0
  rw [hsub m (L m)]
  exact sub_eq_zero.mpr (witnessEndpoint_sampledLocalJet_idempotent Γ τ anchor lift hzero m i).symm

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The local jet extracted from a carried marked
history is the sum of the jets at creation, rescaled as bilinears. This
uses the same phase-weighted extraction at each shell. -/
theorem witnessEndpoint_sampledLocalJet_sum_mul
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (anchor : Q[Γ])
    (lift : (i : FiniteVolumeBBFSiteWordIndex Γ d) → Fin (i.1.val + 2) → ℤ × ℤ)
    {K : Type*} (scales : Finset K) (field : K → ℂ)
    (born : K → FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (i : FiniteVolumeBBFSiteWordIndex Γ d) :
    witnessEndpointSampledLocalJet Γ τ anchor lift
        (fun p => ∑ k ∈ scales, field k ^ (p.1.val + 2) * born k p) i =
      ∑ k ∈ scales, field k ^ 2 * witnessEndpointSampledLocalJet Γ τ anchor lift (born k) i := by
  by_cases h : witnessEndpointSampledIsQuadraticJet i
  · simp only [witnessEndpointSampledLocalJet, ite_eq_left h]
    have hdegree : i.1.val + 2 = 2 := h.1
    simpa only [hdegree] using witnessEndpoint_sampledAnchorCoefficient_sum_mul Γ τ anchor lift
      scales (fun k p => field k ^ (p.val + 2)) born i
  · simp only [witnessEndpointSampledLocalJet, ite_eq_right h, mul_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.Transfer
