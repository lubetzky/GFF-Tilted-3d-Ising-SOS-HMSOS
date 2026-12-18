-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelCarrierPathBridge
public import TiltedIsing.Impl.Ising.ContourKernelFullLatticeCarrier
public import TiltedIsing.Impl.Ising.PlanarContourPathBudget

import Mathlib.Tactic

/-! # Restricted planar contour-gas comparison

The local spin law on the full lattice is controlled by the generic hard-core switching event and
the planar contour path budget (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

/-- Contours whose zero-end fillings affect at least one observed cube. -/
def planarContourWindowTypes (A : Finset Cube) : Set PlanarContour :=
  {γ | ∃ v ∈ A, γ.filling v = true}

/-- Reference spin plus the parity of all contour fillings through a cube. -/
def planarContourWindowSpins (reference : Cube → Bool) (A : Finset Cube)
    (X : Finset PlanarContour) : A → Bool :=
  fun v => Bool.xor (reference v)
    (decide ((X.filter fun γ => γ.filling v = true).card % 2 = 1))

/-- An event on the planar contour-gas family induced by the spin window. -/
def planarContourSpinEvent (reference : Cube → Bool) (A : Finset Cube)
    (E : Set (A → Bool)) : Set (Finset PlanarContour) :=
  {X | planarContourWindowSpins reference A X ∈ E}

/-- Total variation of two planar contour-gas spin windows, expressed through their event
probabilities. -/
def planarContourWindowTV {z : PlanarContour → NNReal} {C C' : Set PlanarContour}
    (π : ContourGas.Law (G := fullLatticeContourGas) z C)
    (ρ : ContourGas.Law (G := fullLatticeContourGas) z C')
    (reference : Cube → Bool) (A : Finset Cube) : ℝ :=
  sSup (Set.range fun E : Set (A → Bool) =>
    |ContourGas.expectation π (ContourGas.eventObservable (planarContourSpinEvent reference A E)) -
      ContourGas.expectation ρ (ContourGas.eventObservable (planarContourSpinEvent reference A E))|)

/-- The reconstructed spin window depends only on contours whose fillings meet the window. -/
theorem planarContourWindowSpins_local (reference : Cube → Bool) (A : Finset Cube)
    (X Y : Finset PlanarContour)
    (heq : (X : Set PlanarContour) ∩ planarContourWindowTypes A =
      (Y : Set PlanarContour) ∩ planarContourWindowTypes A) :
    planarContourWindowSpins reference A X = planarContourWindowSpins reference A Y := by
  funext v
  have hfilter : (X.filter fun γ => γ.filling v = true) =
      (Y.filter fun γ => γ.filling v = true) := by
    ext γ
    by_cases hfill : γ.filling v = true
    · have htype : γ ∈ planarContourWindowTypes A := ⟨v, v.property, hfill⟩
      have h := Set.ext_iff.mp heq γ
      simpa only [Set.mem_inter_iff, htype, and_true, Finset.mem_coe,
        Finset.mem_filter, hfill] using h
    · simp [hfill]
  simp only [planarContourWindowSpins, hfilter]

/-- The planar-window TV bound from the generic switching estimate. -/
theorem planarContourWindowTV_le_removedComponent
    {z : PlanarContour → NNReal} {S S' : Set PlanarContour} (hS' : S' ⊆ S)
    (π : ContourGas.Law (G := fullLatticeContourGas) z S)
    (ρ : ContourGas.Law (G := fullLatticeContourGas) z S')
    (reference : Cube → Bool) (A : Finset Cube) :
    planarContourWindowTV π ρ reference A ≤
      ∑' p : ContourGas.GasAllowedPair (G := fullLatticeContourGas) S S',
        if ContourGas.removedComponentEvent (G := fullLatticeContourGas)
            S S' (planarContourWindowTypes A) p then
          ContourGas.pairProbability π ρ p else 0 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨E, rfl⟩
  have hobs : ContourGas.ObservableOn (G := fullLatticeContourGas)
      (planarContourWindowTypes A)
      (ContourGas.eventObservable (planarContourSpinEvent reference A E)) := by
    intro X Y hXY
    have h := planarContourWindowSpins_local reference A X Y hXY
    change (if planarContourWindowSpins reference A X ∈ E then (1 : ℝ) else 0) =
      (if planarContourWindowSpins reference A Y ∈ E then (1 : ℝ) else 0)
    rw [h]
  have hh := ContourGas.eventDifference_le_exceptionalProbability π ρ
    (planarContourWindowTypes A) (planarContourSpinEvent reference A E) hobs
  have hsum :
      (∑' p : ContourGas.GasAllowedPair (G := fullLatticeContourGas) S S',
        if ContourGas.gasSwitchExceptional (G := fullLatticeContourGas)
            (planarContourWindowTypes A) p then
          ContourGas.pairProbability π ρ p else 0) =
      ∑' p : ContourGas.GasAllowedPair (G := fullLatticeContourGas) S S',
        if ContourGas.removedComponentEvent (G := fullLatticeContourGas) S S'
            (planarContourWindowTypes A) p then
          ContourGas.pairProbability π ρ p else 0 := by
    apply tsum_congr
    intro p
    rw [← ContourGas.exceptional_iff_removedComponent (G := fullLatticeContourGas) hS'
      (planarContourWindowTypes A) p]
  exact hh.trans_eq hsum

/-- The planar finite-box activity as an NNReal contour-gas weight. -/
def planarContourBoltzmannActivity (β : ℝ) : PlanarContour → NNReal :=
  fun γ => ⟨Real.exp (-β * (planarContourSize γ : ℝ)), by positivity⟩

/-- The planar transfer matrix on a finite contour family. -/
def planarContourBoxTransfer (β : ℝ) (S : Finset PlanarContour) :
    {γ : PlanarContour // γ ∈ S} → {γ : PlanarContour // γ ∈ S} → ℝ :=
  fun γ δ => if planarContourIncompatible γ.val δ.val then
    planarContourPathActivity β δ.val else 0

/-- The full-lattice gas incompatibility is exactly touching of planar contour boundaries. -/
private theorem planarPlaquetteAdj_symm {p q : Bond}
    (h : TiltedIsing.PlaquetteAdj p q) : TiltedIsing.PlaquetteAdj q p := by
  rcases h with ⟨hne, c, i, j, hij, hp, hq⟩
  exact ⟨hne.symm, c, i, j, hij, hq, hp⟩

theorem planarContourIncompatible_iff_not_compatible (γ δ : PlanarContour) :
    planarContourIncompatible γ δ ↔ ¬ ContourGas.Compatible fullLatticeContourGas γ δ := by
  classical
  unfold planarContourIncompatible ContourGas.Compatible fullLatticeContourGas
  simp only [ContourGasCarrier.compatible, planarPlaquetteGraph,
    SimpleGraph.fromRel_adj, not_not]
  constructor
  · rintro ⟨p, hp, q, hq, hrel | hadj⟩
    · exact ⟨p, hp, q, hq, Or.inl hrel⟩
    · rcases hadj with ⟨hne, hadj | hadj⟩
      · exact ⟨p, hp, q, hq, Or.inr hadj⟩
      · exact ⟨p, hp, q, hq, Or.inr (planarPlaquetteAdj_symm hadj)⟩
  · rintro ⟨p, hp, q, hq, hrel | hadj⟩
    · exact ⟨p, hp, q, hq, Or.inl hrel⟩
    · exact ⟨p, hp, q, hq, Or.inr ⟨hadj.1, Or.inl hadj⟩⟩

/-- A Boltzmann activity is bounded by its path activity at nonnegative inverse temperature. -/
theorem planarContourBoltzmann_le_pathActivity {β : ℝ} (hβ : 0 ≤ β)
    (γ : PlanarContour) :
    (planarContourBoltzmannActivity β γ : ENNReal) ≤
      ENNReal.ofReal (planarContourPathActivity β γ) := by
  have hs : 0 ≤ (planarContourSize γ : ℝ) := Nat.cast_nonneg _
  have hx : 0 ≤ β / 8 * (planarContourSize γ : ℝ) := by positivity
  have hexp : 1 ≤ Real.exp (β / 8 * (planarContourSize γ : ℝ)) := by
    linarith [Real.add_one_le_exp (β / 8 * (planarContourSize γ : ℝ))]
  have hreal : Real.exp (-β * (planarContourSize γ : ℝ)) ≤
      planarContourPathActivity β γ := by
    rw [planarContourPathActivity, planarContourActivity]
    exact (le_mul_iff_one_le_right (Real.exp_pos _)).2 hexp
  let left : NNReal := ⟨Real.exp (-β * (planarContourSize γ : ℝ)), by positivity⟩
  let right : NNReal := ⟨planarContourPathActivity β γ, by
    rw [planarContourPathActivity, planarContourActivity]
    positivity⟩
  have hnn : left ≤ right := by
    apply NNReal.coe_le_coe.mpr
    exact hreal
  change (left : ENNReal) ≤ ENNReal.ofReal (planarContourPathActivity β γ)
  rw [ENNReal.ofReal_eq_coe_nnreal (by
    rw [planarContourPathActivity, planarContourActivity]
    positivity)]
  exact_mod_cast hnn

end TiltedIsing.Impl.Ising
end

