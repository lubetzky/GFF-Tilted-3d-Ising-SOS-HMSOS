-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYColorSlots
import TiltedIsing.Impl.RG.JetKernelOneStepWickColorSlice

/-! # Restore a complete colour test from unmasked external field tests -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Classical Packet3 Weak51 Weak51.FiniteWindow.TwoRun

/-- An arbitrary colour-word mask is a finite sum of tests at fixed colour
words. The restriction is implemented on the low functions so it retains
all derivative labels. -/
theorem sourceRGRawPairing_colorMask_eq_of_unmasked
    (D : AdaptedInfraredCutoffData) (j n : ℕ) (U V : SourceRGRawKernel)
    (h : ∀ φ : JetLowFamily Real.pi n,
      (∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
      (∑ α, ∑' x, U n α x * ∏ l, φ.jetValue l (α l) (x l)) =
      ∑ α, ∑' x, V n α x * ∏ l, φ.jetValue l (α l) (x l))
    (ok : (Fin n → Fin 4) → Prop) (φ : JetLowFamily Real.pi n)
    (hφ : ∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion D j) :
    (∑ α, ∑' x, (if ok (fun l => (α l).1) then U n α x else 0) *
        ∏ l, φ.jetValue l (α l) (x l)) =
    ∑ α, ∑' x, (if ok (fun l => (α l).1) then V n α x else 0) *
        ∏ l, φ.jetValue l (α l) (x l) := by
  classical
  let ψ (β : Fin n → Fin 4) : JetLowFamily Real.pi n :=
    fun l a => if a = β l then φ l a else JetLowFunction.zeroSpectral Real.pi a
  let colour (α : Fin n → JetLeg) : Fin n → Fin 4 := fun l => (α l).1
  have hψ (β : Fin n → Fin 4) (l : Fin n) (a : Fin 4) :
      ∀ᵐ q ∂(ψ β l a).spectralMeasure, q ∈ jetAdaptedLowRegion D j := by
    unfold ψ
    split_ifs
    · exact hφ l a
    · simp [JetLowFunction.zeroSpectral]
  have hValue (β : Fin n → Fin 4) (l : Fin n) (a : JetLeg) (x : ℤ × ℤ) :
      (ψ β).jetValue l a x = (φ.restrictLabels (fun l a => a = β l)).jetValue l a x := by
    rw [JetLowFamily.restrictLabels_jetValue]
    unfold JetLowFamily.jetValue ψ
    split_ifs
    · rfl
    · rw [JetLowFunction.value_eq_integral_phase, (jetKernelOneStep_jet_spectrum _ _).1]
      exact integral_zero_measure _
  have hProd (β : Fin n → Fin 4) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      (∏ l, (ψ β).jetValue l (α l) (x l)) =
        if colour α = β then ∏ l, φ.jetValue l (α l) (x l) else 0 := by
    simp only [hValue]
    rw [JetLowFamily.restrictLabels_product]
    by_cases he : colour α = β
    · rw [ite_eq_left he, ite_eq_left (congrFun he)]
    · rw [ite_eq_right he, ite_eq_right (fun h => he (funext h))]
  let tested (W : SourceRGRawKernel) (β : Fin n → Fin 4) (α : Fin n → JetLeg) :=
    ∑' x, W n α x * ∏ l, (ψ β).jetValue l (α l) (x l)
  have hSplit (W : SourceRGRawKernel) :
      (∑ β, if ok β then ∑ α, tested W β α else 0) =
        ∑ α, ∑' x, (if ok (colour α) then W n α x else 0) *
          ∏ l, φ.jetValue l (α l) (x l) := by
    calc
      _ = ∑ β, ∑ α, if ok β then tested W β α else 0 := by
        exact Finset.sum_congr rfl fun β _ => by by_cases hβ : ok β <;> simp [hβ]
      _ = ∑ α, ∑ β, if ok β then tested W β α else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro α _
        rw [Finset.sum_eq_single (colour α)]
        · by_cases hα : ok (colour α) <;> simp [hα, tested, hProd]
        · intro β _ hβ
          by_cases hOk : ok β <;> simp [hOk, tested, hProd, Ne.symm hβ]
        · simp
  rw [← hSplit U, ← hSplit V]
  exact Finset.sum_congr rfl fun β _ => by
    by_cases hβ : ok β
    · rw [ite_eq_left hβ, ite_eq_left hβ]
      exact h (ψ β) (hψ β)
    · rw [ite_eq_right hβ, ite_eq_right hβ]

variable {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- A complete adapted pairing for each positive source word gives the
outgoing colour clause, with the native child in the signed lattice units. -/
theorem p8YColorAdaptedPairingAt_of_unmasked (j : ℕ)
    (h : ∀ {m : ℕ}, 0 < m → ∀ (e : Fin m → CoefficientRgEdge)
      {n : ℕ}, 2 ≤ n → Even n → ∀ (φ : JetLowFamily Real.pi n),
      (∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion T.native j) →
      (∑ α, ∑' x, (packet8NativeRunYPhysical T).toPrimitive.sourcePrepared j (List.ofFn e) n α x *
        ∏ l, φ.jetValue l (α l) (x l)) =
      ∑ α, ∑' x, T.signedLatticeReadout j n α x e * ∏ l, φ.jetValue l (α l) (x l)) :
    P8YColorAdaptedPairingAt T j := by
  intro m hm e n hn he ok φ hφ
  have hRead (α : Fin n → JetLeg) x :
      T.runningVacuumChild j (fun α => ok (fun l => (α l).1)) α x e =
        if ok (fun l => (α l).1) then T.signedLatticeReadout j n α x e else 0 := by
    rw [T.signedLatticeReadout_eq_fieldDifference j n α x hm e]
    simp only [Packet8NativeTrajectoryAt.runningVacuumChild, hm.ne', ite_false]
  simp only [hRead]
  exact sourceRGRawPairing_colorMask_eq_of_unmasked T.native j n
    ((packet8NativeRunYPhysical T).toPrimitive.sourcePrepared j (List.ofFn e))
    (fun k α x => T.signedLatticeReadout j k α x e) (h hm e hn he) ok φ hφ

end TiltedIsing.Impl.RG
