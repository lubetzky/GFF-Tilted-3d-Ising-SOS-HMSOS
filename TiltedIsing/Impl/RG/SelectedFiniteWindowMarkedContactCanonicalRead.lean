-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRunningContactCap
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim
import TiltedIsing.Impl.Reference.PositionContactAtomReadout
import Mathlib.Tactic

/-! # Canonical local atoms for the one-mark transfer read -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann PlaneContract

/-- The restored atom in the one-mark Taylor batch has the same signed
coordinate as its sum over canonical contact labels. The source transfer
is common to every term and the outgoing divisor is applied once. -/
theorem finiteWindowOneMarkRestoredAtom_coord_eq_canonicalContacts
    (w : Window) {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 1 dirs) (G : NativePositionTrimGeometry)
    (β : Fin f → Bool × Bool) (ζ : ℂ) (U : VM f 1)
    (q : Fin 1 → ℤ × ℤ) (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let labels := nativePositionLocalWordLabels
    let row := finiteWindowOneMarkTrimBranch trim G ζ U (.inr ())
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    (basis _).coord u (finiteWindowTransferWord w β row.1 q row.2) =
      ∑ p : NativePositionLocalLabel 1, (basis _).coord u
        (finiteWindowTransferWord w (labels.colors 1 p) (labels.directions 1 p) q
          (VectorMeasure.dirac (0 : Pos (labels.degree 1 p) 1) (nativePositionContactAmplitude trim G β ζ U p))) := by
  classical
  intro c T labels row hNeutral
  cases trim with
  | keep hk =>
    have hAmp (p : NativePositionLocalLabel 1) :
        nativePositionContactAmplitude (NativePositionTrim.keep hk) G β ζ U p = 0 := by
      unfold nativePositionContactAmplitude
      split <;> simp [NativePositionTrim.contactAmplitudes]
    dsimp only [row, finiteWindowOneMarkTrimBranch]
    rw [finiteWindowTransferWord_coord_dirac_zero w β (fun _ => []) q _ u hNeutral]
    simp only [mul_zero]
    symm
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [hAmp, finiteWindowTransferWord_coord_dirac_zero w
      (labels.colors 1 p) (labels.directions 1 p) q 0 u hNeutral, mul_zero, mul_zero]
  | quadratic _ hm _ => cases hm
  | slope _ hm _ => cases hm
  | quartic _ hm _ => cases hm
  | marked hf hm hd =>
    subst f
    let trim : NativePositionTrim 2 1 dirs := .marked rfl hm hd
    let FC := nativePositionTrimFirstContact G (.inr (Fin.cast hm.symm 0)) U
    have hAmp (p : NativePositionLocalLabel 1) :
        nativePositionContactAmplitude trim G β ζ U p =
          ζ⁻¹ * (nativePositionQuadraticContactSign β p (fun _ => []) (fun _ => []) * FC) := by
      have hList : trim.contactAmplitudes G U = [(fun _ => [], FC)] := rfl
      unfold nativePositionContactAmplitude
      rw [hList, dite_eq_left (show (2 : ℕ) = nativePositionLocalWordLabels.degree 1 p from rfl)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [dite_eq_left trivial]
      have hcast (h : 2 = 2) : Fin.cast h = id := by funext i; rfl
      simp only [hcast, Function.comp_id, show (2 : ℕ)/2 = 1 by decide, pow_one]
      rfl
    dsimp only [row, finiteWindowOneMarkTrimBranch]
    change _ = ∑ p : NativePositionLocalLabel 1, (basis _).coord u
      (finiteWindowTransferWord w (labels.colors 1 p) (labels.directions 1 p) q
        (VectorMeasure.dirac (0 : Pos (labels.degree 1 p) 1) (nativePositionContactAmplitude trim G β ζ U p)))
    rw [finiteWindowTransferWord_coord_dirac_zero w β (fun _ => []) q _ u hNeutral]
    simp only [show (2 : ℕ)/2 = 1 by decide, pow_one]
    have hEval (p : NativePositionLocalLabel 1) :=
      finiteWindowTransferWord_coord_dirac_zero w
        (labels.colors 1 p) (labels.directions 1 p) q (nativePositionContactAmplitude trim G β ζ U p) u hNeutral
    simp only [hEval]
    simp only [hAmp]
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let read := (basis (irDim c w.L)).coord u
    change (T : ℂ)^2 * (nativeOrdinaryLabelledRetainedRead c w.L T a read β (fun _ => []) 0 *
      (ζ⁻¹ * FC)) = ∑ p : Fin 2 → Bool × Bool,
        (T : ℂ)^2 * (nativeOrdinaryLabelledRetainedRead c w.L T a read p (fun _ => []) 0 *
          (ζ⁻¹ * (nativePositionQuadraticContactSign β p (fun _ => []) (fun _ => []) * FC)))
    have h0 : (0 : Fin 2 → ℝ × ℝ) = fun _ => 0 := rfl
    rw [h0, nativeOrdinaryLabelledRetainedRead_pair_eq_signedSum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring

/-- On the original first-source cut index the canonical contact prices
read the restored part of the actual first-source Taylor batch. -/
theorem finiteWindowGroupedMarkedRestoredTerm_coord_eq_raw
    (w : Window) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords) (col : Fin 1 → Fin 3)
    (p : Σ r : ℕ, FiniteWindowFirstCutIndex r)
    (q : Fin 1 → ℤ × ℤ) (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    haveI : Fact (0 < T) := ⟨hT⟩
    haveI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let ζ := 1 + zAt w g (j+1)
    let K := finiteWindowGroupedCut p.2.2.1 p.2.2.2
    let dirs := fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2
    let ν := finiteWindowGroupedCutMeasure w g j U col (fun _ => p.2.1) p.2.2.1 p.2.2.2
    let trim := nativePositionTrimOfPositiveAtMostTwo (K.directions dirs)
      K.degree_even K.degree_pos (show 1 ≤ 2 by decide)
    let row := finiteWindowOneMarkTrimBranch trim (nativePositionTrimGeometryT T R hR) ζ ν (.inr ())
    let labels := nativePositionLocalWordLabels
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    (basis _).coord u (finiteWindowTransferWord w K.colors row.1 q row.2) =
      ∑ l : NativePositionLocalLabel 1, (basis _).coord u
        (finiteWindowTransferWord w (labels.colors 1 l) (labels.directions 1 l) q
          (VectorMeasure.dirac (0 : Pos (labels.degree 1 l) 1) (finiteWindowGroupedMarkedRestoredTerm w g j U col l p))) := by
  intro c T R hR hT ζ K dirs ν trim row labels hNeutral
  have : Fact (0 < T) := ⟨hT⟩
  have : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  have hTrim : trim = K.trim dirs (nativePositionSourceDegree_le 1) := by
    unfold trim nativePositionTrimOfPositiveAtMostTwo NativePositionRetainedSubset.trim
    simp only [dite_eq_left le_rfl]
  simpa only [row, hTrim, finiteWindowGroupedMarkedRestoredTerm] using
    finiteWindowOneMarkRestoredAtom_coord_eq_canonicalContacts w trim
      (nativePositionTrimGeometryT T R hR) K.colors ζ ν q u hNeutral

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
