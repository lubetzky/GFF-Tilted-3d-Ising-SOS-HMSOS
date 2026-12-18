-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondFoldedWords
public import TiltedIsing.Impl.Reference.GMT17PrintedFunctionalTrajectory
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementD4
import Mathlib.Tactic

/-! # Signed reassembly of the second printed shell on checkerboard placements -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- An arbitrary physical displacement is a parity and an integer
checkerboard cell displacement. Each relative translation is changed
independently, after removing the one common physical translation. -/
def checkerboardPlacement : Fin 2 × Position ≃ Position where
  toFun b := chartCellSite ⟨b.1.val, b.1.isLt.trans (by decide)⟩ b.2
  invFun x := (⟨(chartSiteParity x).toNat, by
    have h₀ : 0 ≤ chartSiteParity x := Int.emod_nonneg _ (by decide)
    have h₁ : chartSiteParity x < 2 := Int.emod_lt_of_pos _ (by decide)
    omega⟩, chartSiteCell x)
  left_inv := by
    rintro ⟨b, x⟩
    fin_cases b <;>
      simp [chartCellSite_parity, chartSiteCell_cellSite]
  right_inv x := by
    apply chartCellSite_siteCell
    change chartSiteParity x = ((((chartSiteParity x).toNat % 2 : ℕ)) : ℤ)
    have h₀ : 0 ≤ chartSiteParity x := Int.emod_nonneg _ (by decide)
    have h₁ : chartSiteParity x < 2 := Int.emod_lt_of_pos _ (by decide)
    omega

/-- Joint placement indices in checkerboard coordinates, with the
parity of each child translation retained. -/
def ShellTree.CellPlacements : (j : ℕ) → ShellTree j → Type
  | 0, ⟨s, _⟩ => Fin s → Fin 2 × Position
  | j + 1, .inl τ => CellPlacements j τ
  | j + 1, .inr ⟨s, children⟩ =>
    let P := fun c : Unit ⊕ ShellTree j =>
      match c with
      | .inl _ => Unit
      | .inr τ => CellPlacements j τ
    P (children 0) × (∀ i : Fin (s + 1), (Fin 2 × Position) × P (children i.succ))

/-- The decoder keeps all local and inherited child assignments. -/
def ShellTree.cellPlacementsEquiv :
    (j : ℕ) → (τ : ShellTree j) → τ.CellPlacements j ≃ τ.Positions j
  | 0, ⟨s, _⟩ =>
    (Equiv.piCongrRight fun _ : Fin s => checkerboardPlacement).trans
      ⟨fun p => ((), fun i => (p i, ())), fun p i => (p.2 i).1, fun _ => rfl,
        fun _ => Prod.ext (Subsingleton.elim _ _)
          (funext fun _ => Prod.ext rfl (Subsingleton.elim _ _))⟩
  | j + 1, .inl τ => cellPlacementsEquiv j τ
  | j + 1, .inr ⟨s, children⟩ =>
    let e : (c : Unit ⊕ ShellTree j) →
        (match c with | .inl _ => Unit | .inr τ => τ.CellPlacements j) ≃
        (match c with | .inl _ => Unit | .inr τ => τ.Positions j)
      | .inl _ => Equiv.refl Unit
      | .inr τ => cellPlacementsEquiv j τ
    (e (children 0)).prodCongr
      (Equiv.piCongrRight fun i : Fin (s + 1) => checkerboardPlacement.prodCongr (e (children i.succ)))

/-- The tested contribution in checkerboard coordinates. The lines in
both contracted generations are evaluated by their folded Fourier
formula. The signed external determinant still tests the full remainder
fields, including those at half-integer charge coordinates. -/
noncomputable def secondFoldedTerm (a w z : ℝ) (d : ℕ) (τ : ShellTree 1)
    (q : Probe 2 (2 * (d + 1))) (p : τ.CellPlacements 1) : ℂ :=
  torusPairing q ((secondFoldedWords a w z τ 0 (τ.cellPlacementsEquiv 1 p)).symbol d q.color)

/-- Absolute summability at each fixed tree transfers to checkerboard
placements. There is no reordering of individual Wick pairings. -/
theorem secondFoldedTerm_summable_norm_of_guards (a w z : ℝ)
    (hz : ‖(z : ℂ)‖ < 1)
    (hZ : ∀ i : Fin 2, 1 + (![(bareCoordinate a, 0), (w, z)] i).2 ≠ 0)
    (hD : ∀ i : Fin 2, dressingDefined i.val (![(bareCoordinate a, 0), (w, z)] i).2)
    (d : ℕ) (τ : ShellTree 1) (q : Probe 2 (2 * (d + 1))) :
    Summable (fun p => ‖secondFoldedTerm a w z d τ q p‖) := by
  have h := (treePlacement_summable_at a 1 ![(bareCoordinate a, 0), (w, z)]
    hZ hD d (Sum.inr τ) q).1
  change Summable (fun p : τ.Positions 1 =>
    ‖torusPairing q ((τ.words a 1 ![(bareCoordinate a, 0), (w, z)] 0 p).symbol d q.color)‖) at h
  have hp := h.comp_injective (τ.cellPlacementsEquiv 1).injective
  simp only [secondFoldedTerm, secondFoldedWords_eq_words a w z hz]
  exact hp

/-- The checkerboard placement sum of a whole tree has its actual
relational value. The equality retains the signed shuffled words. -/
theorem secondFoldedTerm_tsum_eq_of_treeValue {a w z : ℝ} (hz : ‖(z : ℂ)‖ < 1)
    (d : ℕ) (τ : ShellTree 1) (q : Probe 2 (2 * (d + 1))) (t : ℂ)
    (ht : TreeValue a 1 ![(bareCoordinate a, 0), (w, z)] d (Sum.inr τ) q t) :
    (∑' p, secondFoldedTerm a w z d τ q p) = t := by
  have hp := (treeValue_iff_hasSum_placedTreeTest.mp ht).2
  let f (p : τ.Positions 1) :=
    torusPairing q ((τ.words a 1 ![(bareCoordinate a, 0), (w, z)] 0 p).symbol d q.color)
  change HasSum f t at hp
  simp only [secondFoldedTerm, secondFoldedWords_eq_words a w z hz]
  exact (Equiv.tsum_eq (τ.cellPlacementsEquiv 1) f).trans hp.tsum_eq

/-- All nonlocal second-shell terms, placed on checkerboard cells with
their physical parity and evaluated with both folded lines, sum to the
actual printed successor minus the isolated quartic endpoint. -/
theorem secondFoldedTerm_hasSum_of_step {a w z : ℝ} {U : Action 2}
    (hz : ‖(z : ℂ)‖ < 1)
    (hZ : ∀ i : Fin 2, 1 + (![(bareCoordinate a, 0), (w, z)] i).2 ≠ 0)
    (hU : Functional.Step a 1 ![(bareCoordinate a, 0), (w, z)] U)
    (d : ℕ) (q : Probe 2 (2 * (d + 1))) :
    HasSum (fun τ : ShellTree 1 => ∑' p, secondFoldedTerm a w z d τ q p)
      (U d q - localQuartic 2 w d q) := by
  have h := (Step.inner_iff_explicit_carry.mp ((Functional.step_iff_relational hZ).mp hU)) d q
  obtain ⟨t, ht, hs⟩ := h
  change HasSum t (U d q - localQuartic 2 w d q) at hs
  exact hs.congr_fun fun τ => secondFoldedTerm_tsum_eq_of_treeValue hz d τ q (t τ) (ht τ)

/-- The actual printed second readouts with the complete signed
checkerboard placement sum. The propagated quartic uses the ratio
measured from the assembled output of this step. -/
theorem Functional.HasPrintedTrajectory.secondFolded_readouts :
    ∃ r > 0, ∀ a : ℝ, 0 < |a| → |a| < r →
      ∀ w : ℕ → ℝ, Functional.HasPrintedTrajectory a w →
      ∃ (U₁ : Action 1) (U₂ : Action 2) (ell₁ z₁ ell₂ z₂ : ℝ),
        Jets 1 U₁ ell₁ z₁ ∧ w 1 = ell₁ / (1 + z₁)^2 ∧
        (z₁ : ℂ) = planeRatio (planeFastContribution 0 (planeBare a)) ∧
        z₁ ≠ 0 ∧ ‖(z₁ : ℂ)‖ ≤ 1 / 2 ∧
        (∀ d q, HasSum (fun τ : ShellTree 1 => ∑' p, secondFoldedTerm a (w 1) z₁ d τ q p)
          (U₂ d q - localQuartic 2 (w 1) d q)) ∧
        Jets 2 U₂ ell₂ z₂ ∧ 1 + z₂ ≠ 0 ∧ w 2 = ell₂ / (1 + z₂)^2 := by
  obtain ⟨r, C, hr, _, H⟩ := GMT17Printed.HasPrintedTrajectory.second_preparation_regression
  refine ⟨r, hr, fun a ha har w hw => ?_⟩
  obtain ⟨U₁, U₂, ell₁, z₁, ell₂, z₂, _, hJ₁, hz, hn, hhalf, _, hq₁,
    hT, hJ₂, hZ₂, hβ, _, _⟩ := H a ha har w (Functional.hasPrintedTrajectory_iff_relational.mp hw)
  have hBeta : w 2 = ell₂ / (1 + z₂)^2 := by
    have h := hβ.trans (show _ = ell₂ / (1 + z₂)^2 - w 1 by
      field_simp [hZ₂]
      <;> ring)
    linarith only [h]
  refine ⟨U₁, U₂, ell₁, z₁, ell₂, z₂, hJ₁, hq₁, hz, hn, hhalf, ?_, hJ₂, hZ₂, hBeta⟩
  intro d q
  obtain ⟨t, ht, hs⟩ := hT d q
  exact hs.congr_fun fun τ =>
    secondFoldedTerm_tsum_eq_of_treeValue (hhalf.trans_lt (by norm_num)) d τ q (t τ) (ht τ)

end TiltedIsing.Impl.Reference.GMT17Printed
