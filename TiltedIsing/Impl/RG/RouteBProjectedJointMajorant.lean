-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedFirstFullRows
public import TiltedIsing.Impl.RG.RouteBReferenceSingletonDiscPropagation

/-! # Joint anchor and relative-position majorants -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- An absolutely summable anchor profile and relative row remain summable after
translating the row separately at each anchor. -/
theorem packet8RouteB_joint_translated_majorant
    {A X : Type*} [AddGroup X] (shift : A → X) (f : A → ℝ) (g : X → ℝ)
    (hf₀ : ∀ a, 0 ≤ f a) (hg₀ : ∀ x, 0 ≤ g x)
    (hf : Summable f) (hg : Summable g) :
    Summable (fun p : A × X => f p.1 * g (p.2 - shift p.1)) := by
  let E : A × X ≃ A × X :=
    { toFun := fun p => (p.1, p.2 - shift p.1)
      invFun := fun p => (p.1, p.2 + shift p.1)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  have hprod : Summable (fun p : A × X => f p.1 * g p.2) := by
    apply (summable_prod_of_nonneg (fun p => mul_nonneg (hf₀ _) (hg₀ _))).2
    refine ⟨fun a => hg.mul_left (f a), ?_⟩
    simpa only [tsum_mul_left] using hf.mul_right (∑' x, g x)
  exact hprod.comp_injective E.injective

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
