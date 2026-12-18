-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedScalarTuples
import all TiltedIsing.Impl.RG.FiniteWindowMarkedModeShape
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarProfileWick
import TiltedIsing.Impl.RG.ReferenceUVTorusLiftQuotient
import TiltedIsing.Impl.Reference.LabelledRetainedRead

/-! # Colour balance of the allocated scalar words -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- A transfer-tested tuple whose fast colour counts differ contributes zero to the
scalar shell. The counts use the original ordered fields at all vertices. -/
theorem packet9MarkedTransferScalar_eq_zero_of_unbalanced
    (w : Window) (g : ℝ) (j : ℕ) {r : ℕ} {f m : Fin (r + 1) → ℕ}
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (q : ∀ i, Fin (m i) → ℤ × ℤ) (U : ∀ i, VM (f i) (m i))
    (hFin : ∀ i, IsFiniteMeasure (U i).variation) :
    let enum := jetKernelOneStepInputEnum f
    let black (k : Fin (Fintype.card (Σ i, Fin (f i)))) : Prop :=
      (β (enum.symm k).1 (enum.symm k).2).2 = true
    Fintype.card {k // ¬ black k} ≠ Fintype.card {k // black k} →
    let C := (packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) w.L j (zAt w g j)
    scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (finiteWindowTransferWord w (β i) (dirs i) (q i) (U i)))))) = 0 := by
  classical
  intro enum black hColour C
  let c := packet7InitialRadius w.D
  let T := c / 2 * w.L
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  letI : ∀ i, IsFiniteMeasure (U i).variation := hFin
  let G (i : Fin (r + 1)) (y : Pos (f i) (m i)) :=
    ∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q i l))⁻¹
  have hG (i : Fin (r + 1)) : Measurable (G i) := by
    refine Finset.measurable_prod _ fun l _ => ?_
    simp only [PlaneContract.markedTransferCharacter_eq_densityPhase]
    exact (continuous_densityPhase T _).measurable.comp
      ((referenceUV_toSquareTorus_measurable T).comp (measurable_pi_apply _))
  have hBound (i : Fin (r + 1)) (y : Pos (f i) (m i)) : ‖G i y‖ ≤ 1 := by
    simp [G, PlaneContract.markedTransferCharacter_eq_densityPhase, norm_prod, referenceUV_densityPhase]
  let role := referenceUV_torusPlacedRole β (fun _ _ => (none : Option (Fin 0)))
  have hWhite (k) : role k = .fastWhite ↔ ¬ black k := by
    change (if black k then FirstTreeFieldRole.fastBlack else .fastWhite) = _ ↔ _
    by_cases h : black k <;> simp [h]
  have hBlack (k) : role k = .fastBlack ↔ black k := by
    change (if black k then FirstTreeFieldRole.fastBlack else .fastWhite) = _ ↔ _
    by_cases h : black k <;> simp [h]
  have hRole : firstTreeRoleCount role .fastWhite ≠ firstTreeRoleCount role .fastBlack := by
    unfold firstTreeRoleCount
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hWhite),
      Fintype.card_congr (Equiv.subtypeEquivRight hBlack)]
    exact hColour
  have h := packet8_finiteWindow_profileScalarCumulant_eq_zero_of_unbalanced w g j
    β dirs U G hG (fun _ => 1) hBound hRole
  let a : ℂ := (Real.sqrt ((c / 2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
  let W (i : Fin (r + 1)) (y : Pos (f i) (m i)) :=
    ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
      nativeOrdinaryOccurrenceJet c w.L T a (β i l)
        ((dirs i l).map ![(1, 0), (0, 1)]) (y (.inl l)))
  let V (i : Fin (r + 1)) := ∑ u : Finset (Fin (4 * irDim c w.L)),
    (∫ᵛ y, G i y * (basis _).coord u (W i y)
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U i)]) • basis _ u
  have hV : V = fun i => finiteWindowTransferWord w (β i) (dirs i) (q i) (U i) :=
    funext fun i => PlaneContract.markedTransferWord_eq_integrated w (β i) (dirs i) (q i) (U i)
  change scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
    (fun i => splitAlg (substitute (V i))))) = 0 at h
  rw [hV] at h
  exact h

/-- At fixed logarithmic order, the allocated scalar sum may be restricted to tuples
with equal fast-colour counts. The source allocation and the ordered words are preserved. -/
theorem packet9MarkedScalarOrder_hasSum_balanced_of_allocated
    (w : Window) (g : ℝ) (j r : ℕ) {m : ℕ} (U : SelectedPlaneWords)
    (col : Fin m → Fin 3) (q : Fin m → ℤ × ℤ) (value : ℂ) :
    let I := Σ _ : Fin m → Fin (r + 1), Fin (r + 1) → SelectedScalarInputWord
    let C := (packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) w.L j (zAt w g j)
    let balanced (p : I) :=
      let f (i : Fin (r + 1)) := (p.2 i).1.val
      let enum := jetKernelOneStepInputEnum f
      let black (k : Fin (Fintype.card (Σ i, Fin (f i)))) : Prop :=
        ((p.2 (enum.symm k).1).2 (enum.symm k).2).1.2 = true
      Fintype.card {k // ¬ black k} = Fintype.card {k // black k}
    let read (p : I) := ((r + 1).factorial : ℂ)⁻¹ * scalarPart (phiEmbed
      (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => splitAlg (substitute
        (finiteWindowAllocatedTransferWord w U col q p.1 i (p.2 i))))))
    (∀ (p : I) i,
      let n := finiteWindowAllocationDegree p.1 i
      let slot (l : Fin n) := (finiteWindowAllocationSlots p.1).symm ⟨i, l⟩
      IsFiniteMeasure (U (p.2 i).1.val n (p.2 i).2 (col ∘ slot)).variation) →
    HasSum read value → HasSum (fun p : {p : I // balanced p} => read p) value := by
  intro I C balanced read hFin hSum
  have hSupport : Function.support read ⊆ {p | balanced p} := by
    intro p hp
    by_contra hBad
    have hBad' : ¬ balanced p := hBad
    let f (i : Fin (r + 1)) := (p.2 i).1.val
    let n (i : Fin (r + 1)) := finiteWindowAllocationDegree p.1 i
    let slot (i : Fin (r + 1)) (l : Fin (n i)) := (finiteWindowAllocationSlots p.1).symm ⟨i, l⟩
    have hZero := packet9MarkedTransferScalar_eq_zero_of_unbalanced w g j
      (fun i => Prod.fst ∘ (p.2 i).2) (fun i => selectedPlaneDirections ∘ (p.2 i).2)
      (fun i => q ∘ slot i) (fun i => U (f i) (n i) (p.2 i).2 (col ∘ slot i))
      (hFin p) hBad'
    apply hp
    change _ * _ = 0
    exact mul_eq_zero_of_right _ hZero
  exact (hasSum_subtype_iff_of_support_subset hSupport).mpr hSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
