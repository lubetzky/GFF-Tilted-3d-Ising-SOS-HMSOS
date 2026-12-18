-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchorAverage
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorChiralSymmetry
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorWordSupport
import Mathlib.Tactic

/-! # Averaged anchored quadratic jets

An anchored opposite-color pair of one chirality gives the diagonal
local momentum polynomial. For total derivative order at most one,
either leg can carry the derivative. This is the local quadratic
identification, with the jet convention of GMT20 (6.37).
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

variable (c0 L : ℝ)

/-- The averaged anchored pair is exactly a quadratic value or a
coordinate slope, with the derivative allowed on either leg. -/
theorem taylorGridAverage_jetPair_localQuadratic {N : ℕ} (hL : L ≠ 0)
    (hN : 0 < N) (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (w : ℤˣ) (j : Fin N × Fin N) (a b : TaylorJetOrder)
    (horder :
      (a = 0 ∧ b = 0) ∨ (a = (1, 0) ∧ b = 0) ∨ (a = (0, 1) ∧ b = 0) ∨
        (a = 0 ∧ b = (1, 0)) ∨ (a = 0 ∧ b = (0, 1))) :
    let ν v : ℂ := if v = w ∧ a = 0 ∧ b = 0 then 1 else 0
    let γ v : ℂ × ℂ :=
      (if v = w ∧ (a = (1, 0) ∨ b = (1, 0)) then 1 else 0,
        if v = w ∧ (a = (0, 1) ∨ b = (0, 1)) then 1 else 0)
    (L : ℂ)^2 • taylorGridAverage c0 L N
      (taylorJetReadout c0 L N
        (taylorJetGenerator N true ((j, w), a) * taylorJetGenerator N false ((j, w), b))) =
      localQuadratic c0 L ν γ := by
  classical
  dsimp only
  rw [map_mul, taylorJetReadout_generator, taylorJetReadout_generator,
    taylorGridAverage_modeWeightedPair c0 L hL hN hgrid, localQuadratic]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_eq_single w]
  · congr 1
    have h₁ : (0 : TaylorJetOrder) ≠ (1, 0) := by decide
    have h₂ : (0 : TaylorJetOrder) ≠ (0, 1) := by decide
    rcases horder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [taylorJetMultiplier, h₁, h₂]
  · intro v _ hv
    simp [hv]
  · intro hnot
    exact (hnot (Finset.mem_univ w)).elim

/-- A nonzero quadratic basis coefficient of a chirally invariant jet
polynomial has opposite colors and a single chirality. -/
theorem taylorJetPair_labels_of_chiral_invariant {N : ℕ}
    (Y : Algebra (taylorJetDim N))
    (hY : ∀ u, siteScaleBy (taylorJetChiralWeight u) Y = Y)
    (a b : TaylorTrimLeg N) (hne : a.index ≠ b.index)
    (h : (monomialBasis (taylorJetDim N)).coord ({a.index, b.index} :
      Finset (Fin (2*taylorJetDim N))) Y ≠ 0) :
    a.plus ≠ b.plus ∧ a.site.1.2 = b.site.1.2 := by
  classical
  let two : ℂˣ := Units.mk0 2 (by norm_num)
  have hpair (u : ℤˣ → ℂˣ) :
      (if a.plus then (↑(u a.site.1.2) : ℂ)⁻¹ else ↑(u a.site.1.2)) *
        (if b.plus then (↑(u b.site.1.2) : ℂ)⁻¹ else ↑(u b.site.1.2)) = 1 := by
    have hprod := prod_taylorJetChiralWeight_eq_one_of_invariant Y hY _ h u
    rw [Finset.prod_insert (by simpa using hne), Finset.prod_singleton] at hprod
    simp only [taylorJetChiralWeight, TaylorTrimLeg.genSite_index,
      TaylorTrimLeg.genBlack_index, Equiv.symm_apply_apply] at hprod
    cases ha : a.plus <;> cases hb : b.plus <;> simpa [ha, hb] using hprod
  have hc : a.plus ≠ b.plus := by
    intro hab
    have ht := hpair (fun _ => two)
    rw [hab] at ht
    cases hb : b.plus <;> norm_num [two, hb] at ht
  refine ⟨hc, ?_⟩
  by_contra hn
  have ht := hpair (fun w => if w = a.site.1.2 then two else 1)
  have hn' : b.site.1.2 ≠ a.site.1.2 := Ne.symm hn
  cases ha : a.plus <;> norm_num [two, hn', ha] at ht

end TiltedIsing.Impl.Reference.GMT20Parameters
