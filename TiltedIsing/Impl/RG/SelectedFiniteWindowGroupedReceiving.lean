-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedTransfer
public import TiltedIsing.Impl.RG.SelectedScalarAllocatedTuple
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore

/-! # Grouped receiving words on the positive even vertex index -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem finiteWindowTransferWord_zero
    (w : Window) {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (q : Fin m → ℤ × ℤ) :
    finiteWindowTransferWord w β dirs q 0 = 0 := by
  let T := packet7InitialRadius w.D / 2 * w.L
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let : IsFiniteMeasure (0 : VM f m).variation := by
    rw [VectorMeasure.variation_zero]
    infer_instance
  have hzero : referenceUV_restoreCoefficient T (0 : VM f m) = 0 := by
    simpa only [zero_smul] using referenceUV_restoreCoefficient_smul T (0 : ℂ) (0 : VM f m)
  unfold finiteWindowTransferWord
  change (∑ u, (∫ᵛ y, _ ∂[ContinuousLinearMap.mul ℝ ℂ;
    referenceUV_restoreCoefficient T (0 : VM f m)]) • basis _ u) = _
  simp only [hzero, VectorMeasure.integral_zero_vectorMeasure, zero_smul, Finset.sum_const_zero]

private def groupedReceivingLabel {m : ℕ} (χ : Fin m → Fin 3)
    (v : SelectedScalarInputWord) : SectorWord m := ⟨v.1.val, v.2, χ⟩

private theorem groupedReceivingLabel_injective {m : ℕ} (χ : Fin m → Fin 3) :
    Function.Injective (groupedReceivingLabel χ) := by
  rintro ⟨⟨f,hf⟩,β⟩ ⟨⟨f',hf'⟩,β'⟩ e
  change (⟨f, β, χ⟩ : SectorWord m) = ⟨f', β', χ⟩ at e
  have ef : f = f' := congrArg Sigma.fst e
  subst f'
  have hβ : β = β' :=
    congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
  subst β'
  rfl

private theorem groupedReceiving_hasSum_on_vertexIndex
    {I : Type*} {m : ℕ} (χ : Fin m → Fin 3) (p : I → SelectedScalarInputWord)
    (row : ∀ i, VM (p i).1.val m)
    (v : ∀ y : SectorWord m, VM y.1 m)
    (hSetwise : ∀ y E, MeasurableSet E → HasSum
      (fun i : (groupedReceivingLabel χ ∘ p) ⁻¹' {y} =>
        (cast (congrArg (fun z : SectorWord m => VM z.1 m)
          (show groupedReceivingLabel χ (p i.val) = y from i.property)) (row i.val)) E) (v y E))
    (test : ∀ y : SectorWord m, VM y.1 m → ℂ)
    (hZero : ∀ y, test y 0 = 0) (B : ℂ)
    (hGroup : HasSum (fun y => test y (v y)) B) :
    HasSum (fun a : SelectedScalarInputWord =>
      test (groupedReceivingLabel χ a) (v (groupedReceivingLabel χ a))) B := by
  classical
  let el := Equiv.ofInjective (groupedReceivingLabel χ) (groupedReceivingLabel_injective χ)
  have hSupport : Function.support (fun y => test y (v y)) ⊆ range (groupedReceivingLabel χ) := by
    intro y hy
    by_contra hn
    have : IsEmpty ((groupedReceivingLabel χ ∘ p) ⁻¹' ({y} : Set (SectorWord m))) :=
      ⟨fun i => hn ⟨p i.val, i.property⟩⟩
    have hz : v y = 0 := by
      ext E hE
      rw [← (hSetwise y E hE).tsum_eq, tsum_empty, zero_apply]
    exact hy (show test y (v y) = 0 by rw [hz, hZero])
  exact el.hasSum_iff.mpr ((hasSum_subtype_iff_of_support_subset hSupport).mpr hGroup)

/-- A signed batch with one ordered choice of source colours produces the
same masked sum over the positive even vertex index used in the shell
cumulant. The grouped measure is chosen before the transfers and the
tested coordinate. The bound uses the full batch mass. -/
theorem finiteWindowGroupedReceiving_hasSum_of_transferRows
    {I : Type*} [Countable I] {m : ℕ}
    (w : Window) (j : ℕ) (κ ρ s r : ℝ)
    [Fact (0 < r*(packet7InitialRadius w.D / 2*w.L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (χ : Fin m → Fin 3) (p : I → SelectedScalarInputWord)
    (row : ∀ i, VM (p i).1.val m)
    (X : (Fin m → ℤ × ℤ) → Alg (irDim (packet7InitialRadius w.D) w.L)) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let Q := nativeReceivingLowModeProjection c w.L j
    let label (y : SelectedScalarInputWord) : SectorWord m := ⟨y.1.val, y.2, χ⟩
    let dirs (v : SelectedScalarInputWord) := selectedPlaneDirections ∘ v.2
    let mass := nativeJetFamilyMass (fun i => (p i).1.val) T κ ρ s r (fun i => dirs (p i)) row
    let word (v : SelectedScalarInputWord) (q : Fin m → ℤ × ℤ) (V : VM v.1.val m) :=
      finiteWindowTransferWord w (Prod.fst ∘ v.2) (dirs v) q V
    mass < ⊤ →
    (∀ q u, HasSum (fun i => (basis _).coord u (Q (word (p i) q (row i))))
      ((basis _).coord u (Q (X q)))) →
    ∃ v : ∀ y : SectorWord m, VM y.1 m,
      nativeJetFamilyMass (fun y : SectorWord m => y.1) T κ ρ s r
        (fun y => selectedPlaneDirections ∘ y.2.1) v ≤ mass ∧
      (∀ y E, MeasurableSet E → HasSum
        (fun i : (label ∘ p) ⁻¹' {y} =>
          (cast (congrArg (fun z : SectorWord m => VM z.1 m)
            (show label (p i.val) = y from i.property)) (row i.val)) E) (v y E)) ∧
      ∀ q u, HasSum (fun y => (basis _).coord u (Q (word y q (v (label y)))))
        ((basis _).coord u (Q (X q))) := by
  classical
  intro c T Q label dirs mass word hMass hRead
  let p' := label ∘ p
  obtain ⟨v, hSetwise, hv⟩ := finiteWindowPreparedFibreMass_of_gradedRows T κ ρ s r hκ hρ hs
    p' (fun i => (p i).1.property.2) (fun i => dirs (p i)) row (fun _ => rfl) hMass
  refine ⟨v, hv, hSetwise, fun q u => ?_⟩
  let test (y : SectorWord m) (V : VM y.1 m) :=
    (basis (irDim c w.L)).coord u (Q (finiteWindowTransferWord w (Prod.fst ∘ y.2.1)
      (selectedPlaneDirections ∘ y.2.1) q V))
  have hGroup : HasSum (fun y => test y (v y)) (∑' i, test (p' i) (row i)) :=
    (finiteWindowGroupedTransfer_hasSum_of_mass w j κ ρ s r hκ hρ hs p'
      (fun i => (p i).1.property.2) row v q u hMass hv hSetwise).1
  have hZero (y : SectorWord m) : test y 0 = 0 := by
    unfold test
    rw [finiteWindowTransferWord_zero, map_zero, map_zero]
  have hGrouped := groupedReceiving_hasSum_on_vertexIndex χ p row v hSetwise test hZero _ hGroup
  replace hRead := hRead q u
  change HasSum (fun i => test (p' i) (row i)) ((basis (irDim c w.L)).coord u (Q (X q))) at hRead
  rw [hRead.tsum_eq] at hGrouped
  exact hGrouped

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
