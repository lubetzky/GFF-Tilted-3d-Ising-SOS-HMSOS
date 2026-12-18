-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedContactCanonicalRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim

/-! # Signed readback of the aggregate one-mark contact block -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann PlaneContract

/-- The separate restored atoms of the first-source Taylor batch sum to
the read of the signed canonical aggregate. Each source transfer uses
the same aggregate amplitudes. -/
theorem finiteWindowGroupedMarkedRestoredReads_hasSum_of_summableAmplitudes
    (w : Window) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords) (col : Fin 1 → Fin 3)
    (q : Fin 1 → ℤ × ℤ) (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    haveI : Fact (0 < T) := ⟨hT⟩
    haveI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let ζ := 1 + zAt w g (j+1)
    let I := Σ r : ℕ, FiniteWindowFirstCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.2.1 p.2.2.2
    let dirs (p : I) := fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2
    let ν (p : I) := finiteWindowGroupedCutMeasure w g j U col (fun _ => p.2.1) p.2.2.1 p.2.2.2
    let trim (p : I) := nativePositionTrimOfPositiveAtMostTwo ((K p).directions (dirs p))
      (K p).degree_even (K p).degree_pos (show 1 ≤ 2 by decide)
    let row (p : I) := finiteWindowOneMarkTrimBranch (trim p) (nativePositionTrimGeometryT T R hR)
      ζ (ν p) (.inr ())
    let labels := nativePositionLocalWordLabels
    let read (l : NativePositionLocalLabel 1) (x : ℂ) :=
      (basis _).coord u (finiteWindowTransferWord w (labels.colors 1 l) (labels.directions 1 l) q
        (VectorMeasure.dirac (0 : Pos (labels.degree 1 l) 1) x))
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    (∀ l, Summable (finiteWindowGroupedMarkedRestoredTerm w g j U col l)) →
    HasSum (fun p => (basis _).coord u (finiteWindowTransferWord w (K p).colors (row p).1 q (row p).2))
      (∑ l, read l (finiteWindowGroupedMarkedRestoredAmplitude w g j U col l)) := by
  intro c T R hR hT ζ I K dirs ν trim row labels read hNeutral hSum
  have hRead (l : NativePositionLocalLabel 1) :
      HasSum (fun p => read l (finiteWindowGroupedMarkedRestoredTerm w g j U col l p))
        (read l (finiteWindowGroupedMarkedRestoredAmplitude w g j U col l)) := by
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let cₗ : ℂ := (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c w.L T a ((basis _).coord u)
      (labels.colors 1 l) (fun k => (labels.directions 1 l k).map ![(1,0),(0,1)]) 0
    have hEval (x : ℂ) : read l x = cₗ * x := by
      unfold read
      rw [finiteWindowTransferWord_coord_dirac_zero w _ _ q x u hNeutral, mul_assoc]
    simp only [hEval, finiteWindowGroupedMarkedRestoredAmplitude]
    exact (hSum l).hasSum.mul_left cₗ
  exact (hasSum_sum fun l _ => hRead l).congr_fun fun p =>
    finiteWindowGroupedMarkedRestoredTerm_coord_eq_raw w g j U col p q u hNeutral

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
