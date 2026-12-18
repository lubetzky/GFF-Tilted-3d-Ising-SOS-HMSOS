-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeOrderSum
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeWordIndex

/-! # Ordered native kinetic tuples indexed by the auxiliary words -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem kineticRead_cast_degree {r : ℕ} {f F : Fin (r+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (B : {B : ℝ // 0 < B}) (z : ℂ)
    (β : ∀ k, Fin (f k) → Bool × Bool) (γ : ∀ k, Fin (F k) → Bool × Bool)
    (U : ∀ k, VM (f k) 0) (V : ∀ k, VM (F k) 0)
    (h : ∀ k, f k = F k)
    (hc : ∀ k j, γ k (Fin.cast (h k) j) = β k j)
    (hU : ∀ k, cast (congrArg (fun n => VM n 0) (h k)) (U k) = V k) :
    selectedAuxiliaryBareWordKineticRead D B z β U =
      selectedAuxiliaryBareWordKineticRead D B z γ V := by
  cases funext h
  have hβ : γ = β := funext fun k => funext (hc k)
  have hV : U = V := funext hU
  rw [hβ, hV]

/-- Reindexing each entry of a native ordered tuple preserves its signed
kinetic read, including the two distinct kinetic subtraction words. -/
theorem selectedAuxiliaryBareWordKineticRead_eq_nativeReindexed
    (D : AdaptedInfraredCutoffData) (B : {B : ℝ // 0 < B}) (z : ℂ)
    (V : ∀ l : NativeCenteredZeroIndex, VM (nativeCenteredZeroDegree l) 0)
    (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord) :
    let e := auxiliaryCompensatedWordNativeEquiv
    selectedAuxiliaryBareWordKineticRead D B z
      (fun k => auxiliaryCompensatedColors (p k))
      (fun k => cast (congrArg (fun n => VM n 0)
        (nativeCenteredZeroDegree_auxiliaryCompensatedWordNativeEquiv (p k))) (V (e (p k)))) =
    selectedAuxiliaryBareWordKineticRead D B z
      (fun k => nativeCenteredZeroColors (e (p k))) (fun k => V (e (p k))) := by
  intro e
  symm
  exact kineticRead_cast_degree D B z _ _ _ _
    (fun k => nativeCenteredZeroDegree_auxiliaryCompensatedWordNativeEquiv (p k))
    (fun k j => by
      let h := nativeCenteredZeroDegree_auxiliaryCompensatedWordNativeEquiv (p k)
      have hh := nativeCenteredZeroColors_auxiliaryCompensatedWordNativeEquiv (p k)
        (Fin.cast h j)
      simpa only [Fin.cast_cast, Fin.cast_eq_self] using hh.symm)
    (fun _ => rfl)

/-- The native first kinetic stencil has its signed sum on the auxiliary
ordered tuple carrier when the native input coordinates have their sums. -/
theorem selectedAuxiliaryKineticOrder_hasSum_of_reindexedNativeCoordinates
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (V : ∀ l : NativeCenteredZeroIndex, VM (nativeCenteredZeroDegree l) 0)
    [∀ l, IsFiniteMeasure (V l).variation]
    (hMode : ∀ q ∈ ({(0,0),(0,-1),(-1,0),(-1,-1)} : Finset (ℤ × ℤ)),
      q ∈ irModes (packet7InitialRadius D) L) (r : ℕ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt ((c/2)^3*Q.sqrtDisc) : ℂ)⁻¹
    let z := nativeStepRatio D g 0
    let J := rescaleEven (1+z)⁻¹
      (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
        nativeCenteredKinetic Q c L 0 z)
    let Y l := nativeCenteredPairedWord c L T a (nativeCenteredZeroColors l) (V l)
    let e := auxiliaryCompensatedWordNativeEquiv
    (∀ u, Summable (fun l => ‖(basis _).coord u (Y l)‖)) →
    (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u J)) →
    HasSum (fun p : Fin (r+1) → AuxiliaryCompensatedWord =>
      selectedAuxiliaryBareWordKineticRead D ⟨L,hL⟩ z (fun k => auxiliaryCompensatedColors (p k))
        (fun k => cast (congrArg (fun n => VM n 0)
          (nativeCenteredZeroDegree_auxiliaryCompensatedWordNativeEquiv (p k))) (V (e (p k)))))
      (nativeKineticTestTwo c L (nativeCenteredLogCoefficient D g 1 L 0 0 0 (r+1))) := by
  intro c T Q a z J Y e hAbs hSigned
  let E := Equiv.piCongrRight (fun _ : Fin (r+1) => e)
  have h := selectedAuxiliaryKineticOrder_hasSum_of_nativeCoordinates
    D g L hL nativeCenteredZeroColors V hMode r hAbs hSigned
  refine (E.hasSum_iff.mpr h).congr_fun fun p => ?_
  exact selectedAuxiliaryBareWordKineticRead_eq_nativeReindexed D ⟨L,hL⟩ z V r p

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
