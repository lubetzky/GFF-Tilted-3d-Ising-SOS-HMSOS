-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseRemainder
public import TiltedIsing.Impl.RG.SelectedFiniteWindowKineticContacts
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim
import TiltedIsing.Impl.Reference.LabelledQuadraticContacts

/-! # Restored slope contacts in the staged ordinary norm -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock TiltedIsing.Impl.Grassmann

/-- The staged ordinary cost is exactly the labelled ordinary mass at
equal engineering and spatial radii in the physical window. -/
theorem stagedOrdinaryMass_eq_ordinaryJetMass (w : Window) (H κ : ℝ) (j : ℕ)
    {f : ℕ} (dirs : Fin f → List (Fin 2)) (U : VM f 0) :
    let s := stagedScale j
    let T := packet7InitialRadius w.D / 2 * w.L
    letI : Fact (0 < s * T) :=
      ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)⟩
    stagedOrdinaryMass w H κ j dirs U = ordinaryJetMass T κ H s s dirs U := by
  intro s T
  unfold stagedOrdinaryMass stagedAnchoredVariation ordinaryJetMass
  rw [mul_pow, ← ENNReal.ofReal_mul' (inv_nonneg.mpr (sq_nonneg (stagedScale j)))]
  rfl

/-- A residual diagonal slope has an exact restored-word presentation
with one derivative. The signed finite-period amplitude and the kinetic
subtraction at the actual window ratio are combined before taking its mass. -/
theorem exists_stagedOrdinaryResidualSlope
    (w : Window) (g H κ : ℝ) (j : ℕ) (χ : Bool) (axis : Fin 2) (a : ℂ) :
    let c := packet7InitialRadius w.D
    let T := c / 2 * w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let b := finiteWindowKineticContacts (zAt w g j) 0 (nativePositionKineticLabel χ axis)
    let dirs := nativePositionQuadraticContactDirs (some (1, axis))
    ∃ t : StagedTerm w,
      (∀ u, (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) = 1) →
        t.ordinaryValue u =
          (T : ℂ) ^ 2 * (nativeOrdinaryLabelledRetainedRead c w.L T (stagedFieldUnit w)
            ((basis _).coord u) (nativePositionLocalPairColors χ)
            (fun l => (dirs l).map ![(1,0),(0,1)]) 0 * (a - b))) ∧
      ‖t.coeff‖ₑ * stagedOrdinaryMass w H κ j t.dirs t.kernel =
        ENNReal.ofReal (H ^ 2) * ‖a - b‖ₑ := by
  intro c T b dirs
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let μ : VM 2 0 := VectorMeasure.dirac 0 (a - b)
  have hμ : IsFiniteMeasure μ.variation := by
    unfold μ
    rw [VectorMeasure.variation_dirac]
    exact ⟨by simp⟩
  let t : StagedTerm w :=
    { f := 2
      two_le := le_rfl
      even_f := by decide
      β := nativePositionLocalPairColors χ
      dirs := dirs
      kernel := μ
      coeff := 1
      dirs_len := by
        intro l
        simp only [dirs, nativePositionQuadraticContactDirs]
        split <;> simp
      finite_variation := hμ }
  refine ⟨t, ?_, ?_⟩
  · intro u hNeutral
    simpa only [t, StagedTerm.ordinaryValue, one_mul, μ, stagedFieldUnit] using
      TwoRun.finiteWindowTransferWord_coord_dirac_zero w (nativePositionLocalPairColors χ) dirs
        (m := 0) Fin.elim0 (a - b) u (fun x => by simpa using hNeutral x)
  · change ‖(1 : ℂ)‖ₑ * stagedOrdinaryMass w H κ j dirs μ = _
    rw [enorm_one, one_mul, stagedOrdinaryMass_eq_ordinaryJetMass]
    let s := stagedScale j
    letI : Fact (0 < s * T) := ⟨mul_pos (stagedScale_pos j) Fact.out⟩
    have hOrder : ordinaryJetOrder dirs = 1 := by
      simp [dirs, ordinaryJetOrder, Fin.sum_univ_two, nativePositionQuadraticContactDirs]
    exact ordinaryJetMass_kinetic_contact_error T κ H s s (stagedScale_pos j) dirs hOrder a b

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
