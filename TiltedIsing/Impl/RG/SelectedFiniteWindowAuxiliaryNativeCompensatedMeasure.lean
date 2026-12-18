-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeSeedBridge
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeWordIndex
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedCutoff

/-! # Native indexing of the complete compensated first-shell input -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- Convert every compensated auxiliary input to the native ordered word
with the same field units. The positive words use the common bare cutoff
limits and both kinetic subtraction words use the same kernel at period T. -/
theorem auxiliaryCompensatedLimitMeasure_eq_native_of_seedCutoffLimits
    (D : AdaptedInfraredCutoffData) (g : ℝ) (z : ℂ)
    (A : ∀ k : ℕ, ℕ → (Fin (2*(k+1)) → Bool × Bool) → VM (2*(k+1)) 0)
    (U V : ∀ f : ℕ, 2 ≤ f → (Fin f → Bool × Bool) → ℕ → VM f 0) :
    let t := packet7InitialRadius D/2
    let ht := packet7InitialRadius_half_pos D
    let S := {L : ℝ // max 1 t⁻¹ ≤ L}
    let w (p : S × ℕ) : Window :=
      ⟨D,p.1.val,zero_lt_one.trans_le ((le_max_left _ _).trans p.1.property),p.2⟩
    (∀ k n β, Tendsto (fun p : S × ℕ => VectorMeasure.etvDist
      (lift (w p) (n+1) Fin.elim0 β (.inl ⟨0, Nat.mul_pos (by decide) (Nat.succ_pos k)⟩)).plane
      (A k n β)) ((atTop : Filter S).curry (atTop : Filter ℕ)) (𝓝 0)) →
    (∀ f hf β, OrdinaryUVSeedOrderLimits t ht f hf β (U f hf β) (V f hf β)) →
    ∀ (T : ℝ) (p : AuxiliaryCompensatedWord),
      let Q := packet7C3Parameters D
      let a : ℂ := (Real.sqrt (t^3*Q.sqrtDisc) : ℂ)⁻¹
      let K := nativeCenteredC3KineticCoefficient Q t T 0 z a
      cast (congrArg (fun f => VM f 0)
        (nativeCenteredZeroDegree_auxiliaryCompensatedWordNativeEquiv p))
        (nativeCenteredZeroMeasure z ((g : ℂ)/(Q.discriminant : ℂ)) U K
          (auxiliaryCompensatedWordNativeEquiv p)) =
      auxiliaryCompensatedLimitMeasure D g T z
        (fun k n β => (A k n β).map (fun x => t • x)) p := by
  intro t ht S w hLift hNative T p Q a K
  cases p with
  | inr v => rfl
  | inl p =>
    rcases p with ⟨k,n,β⟩
    let o : Slots (2*(k+1)) 0 := .inl ⟨0, by omega⟩
    let F (p : S × ℕ) := (lift (w p) (n+1) Fin.elim0 β o).plane
    obtain ⟨ν,_,hν,hEq⟩ := finiteWindow_auxiliaryPositivePlaneLimit_of_nativeCutoffLimits
      D g z k n β (U (2*(k+1)) (by omega) β) (V (2*(k+1)) (by omega) β) (hNative _ _ _)
    have hA : Tendsto (fun p => VectorMeasure.etvDist (F p) (A k n β))
        ((atTop : Filter S).curry (atTop : Filter ℕ)) (𝓝 0) := hLift k n β
    have hν' : Tendsto (fun p => VectorMeasure.etvDist (F p) ν)
        ((atTop : Filter S).curry (atTop : Filter ℕ)) (𝓝 0) := hν
    let : Nonempty S := ⟨⟨_,le_rfl⟩⟩
    have : IsDirectedOrder S := ⟨fun x y =>
      ⟨⟨max x.val y.val,x.property.trans (le_max_left _ _)⟩,le_max_left _ _,le_max_right _ _⟩⟩
    let : ((atTop : Filter S).curry (atTop : Filter ℕ)).NeBot := by
      apply Filter.neBot_iff.2
      intro he
      have hh : ∀ᶠ _ : S × ℕ in (atTop : Filter S).curry (atTop : Filter ℕ), False := by
        rw [he]
        simp
      exact (eventually_curry_iff.mp hh).exists.choose_spec.exists.choose_spec
    have hAν : A k n β = ν := by
      apply (VectorMeasure.etvDist_eq_zero_iff _ _).mp
      have h := hA.add hν'
      simp only [zero_add] at h
      refine le_antisymm (ge_of_tendsto h (Eventually.of_forall fun p => ?_)) zero_le
      rw [VectorMeasure.etvDist_comm (F p) (A k n β)]
      exact VectorMeasure.etvDist_triangle _ _ _
    change ((1+z)⁻¹ ^ ((2*(k+1))/2) *
      ((g : ℂ)/(Q.discriminant : ℂ))^(n+1)) • U (2*(k+1)) (by omega) β (n+1) =
      auxiliaryPositiveBareWordFactor D g z k n β • (A k n β).map (fun x => t • x)
    rw [hAν, show (2*(k+1))/2 = k+1 by omega]
    exact hEq

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
