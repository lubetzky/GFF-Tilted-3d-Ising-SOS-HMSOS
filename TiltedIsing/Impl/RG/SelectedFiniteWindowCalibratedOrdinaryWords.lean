-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeWordIndex
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreVariation
public import TiltedIsing.Impl.RG.SelectedPlaneTaylorLocalizedActivity
import TiltedIsing.Impl.RG.JetKernelLocalWords

/-! # Grouping the calibrated ordinary seed on the prepared carrier -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Bare orders and kinetic subtractions enter the ordinary table with
their original colour ordering and zero derivatives. -/
@[expose] def auxiliaryCompensatedSectorWord (p : AuxiliaryCompensatedWord) : SectorWord 0 :=
  ⟨auxiliaryCompensatedDegree p, (fun l => (auxiliaryCompensatedColors p l, JetMultiIndex.zero)),
    Fin.elim0⟩

/-- Native and auxiliary seed rows have the same prepared label, before
adding together the orders in a fibre. -/
theorem auxiliaryCompensatedSectorWord_eq_native (p : AuxiliaryCompensatedWord) :
    auxiliaryCompensatedSectorWord p =
      ⟨nativeCenteredZeroDegree (auxiliaryCompensatedWordNativeEquiv p),
        (fun l => (nativeCenteredZeroColors (auxiliaryCompensatedWordNativeEquiv p) l,
          JetMultiIndex.zero)), Fin.elim0⟩ := by
  cases p <;> rfl

/-- The original seed index retains every positive bare order and both
kinetic subtractions. The prepared table sums these signed measures by
ordered colour and degree, and its price is the sum over that same fibre. -/
theorem finiteWindowCalibratedOrdinaryWords_of_seedMass
    (row : ∀ p, VM (auxiliaryCompensatedDegree p) 0)
    (w : ∀ f, Pos f 0 → ℝ≥0∞) (hw : ∀ f x, 1 ≤ w f x)
    (M : AuxiliaryCompensatedWord → ℝ≥0∞) (hM : (∑' i, M i) ≠ ⊤)
    (hRow : ∀ i, (∫⁻ x, w (auxiliaryCompensatedDegree i) x ∂(row i).variation) ≤ M i) :
    ∃ U : SelectedPlaneWords, ∀ q : SectorWord 0,
      let A := U q.1 0 q.2.1 q.2.2
      (∫⁻ x, w q.1 x ∂A.variation) ≤
        (∑' i : auxiliaryCompensatedSectorWord ⁻¹' {q}, M i.val) ∧
      ∀ E, MeasurableSet E →
        HasSum (fun i : auxiliaryCompensatedSectorWord ⁻¹' {q} =>
          (cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
            (show auxiliaryCompensatedSectorWord i.val = q from i.property)) (row i.val)) E)
          (A E) := by
  classical
  let F (q : SectorWord 0) := auxiliaryCompensatedSectorWord ⁻¹' {q}
  let R (q : SectorWord 0) (i : F q) : VM q.1 0 :=
    cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
      (show auxiliaryCompensatedSectorWord i.val = q from i.property)) (row i.val)
  have hR (q : SectorWord 0) (i : F q) :
      (∫⁻ x, w q.1 x ∂(R q i).variation) ≤ M i.val := by
    obtain ⟨i,hi⟩ := i
    change auxiliaryCompensatedSectorWord i = q at hi
    subst q
    exact hRow i
  have hF (q : SectorWord 0) : (∑' i : F q, M i.val) ≠ ⊤ :=
    ne_top_of_le_ne_top hM (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective M)
  choose U huv hus using fun q => exists_receivingWord_of_weightedHistoryMass
    (R q) (w q.1) (hw q.1) _ (hF q) (ENNReal.tsum_le_tsum (hR q))
  let V (f m : ℕ) (a : Fin f → SelectedPlaneLeg) (c : Fin m → Fin 3) : VM f m :=
    if h : m = 0 then h.symm ▸ U ⟨f,a,Fin.elim0⟩ else 0
  refine ⟨V, ?_⟩
  rintro ⟨f,a,c⟩
  have hc : c = Fin.elim0 := Subsingleton.elim _ _
  subst c
  simpa only [V, dite_true] using
    And.intro (huv ⟨f,a,Fin.elim0⟩) (hus ⟨f,a,Fin.elim0⟩)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
