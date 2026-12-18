-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryExchangeRows
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryRegroupHasSum

/-! # Sums over the jet-forgetful classes, regrouped by allocation datum, and the exchange

The sum over the jet-forgetful classes of shapes of a summable family regroups, by the allocation
datum, into the sum over the datum of the finite fibre sums. The charge exchange identifies the
classes with retained legs `γ` with those with the flipped retained legs, and the sum of the
profile rows with the flipped words. -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Flip the second chirality bit of every retained leg. -/
@[expose] def routeBFlipColours {f : ℕ} (γ : Fin f → Bool × Bool) : Fin f → Bool × Bool :=
  fun i => ((γ i).1, !(γ i).2)

theorem routeBFlipWords_flipWords (B : SelectedPlaneWords) :
    routeBFlipWords (routeBFlipWords B) = B := by
  funext f n β co
  simp only [routeBFlipWords, Bool.not_not, Prod.eta]

/-- The jet-zero predicate on shapes. -/
@[expose] def RouteBJetZero {t m : ℕ} {out : Fin t → SelectedPlaneLeg}
    (s : SelectedPlaneShape (m := m) out) : Prop := ∀ v l, (s.legs v l).2 = JetMultiIndex.zero

/-- The jet-forgetful classes of shapes with the allocation datum `k`. -/
@[expose] def RouteBKeyedFibre {f : ℕ} (n : ℕ) (γ : Fin f → Bool × Bool) (k : RouteBShapeKey n) :
    Type :=
  {s : SelectedPlaneShape (m := n) (routeBJetLegs γ fun _ => JetMultiIndex.zero) //
    routeBShapeKeyOf s = k ∧ RouteBJetZero s}

noncomputable instance routeBKeyedFibre_finite {f : ℕ} (n : ℕ) (γ : Fin f → Bool × Bool)
    (k : RouteBShapeKey n) : Finite (RouteBKeyedFibre n γ k) := by
  haveI := routeBShape_keyed_finite (routeBJetLegs γ fun _ => JetMultiIndex.zero) k
  exact Finite.of_injective (fun c : RouteBKeyedFibre n γ k => (⟨c.1, c.2.1⟩ :
    {s : SelectedPlaneShape (m := n) (routeBJetLegs γ fun _ => JetMultiIndex.zero) //
      routeBShapeKeyOf s = k}))
    (fun a b h => Subtype.ext (by simpa using h))

/-- The classes are the disjoint union over the allocation datum of the keyed fibres. -/
@[expose] def routeBClassKeyedEquiv {f : ℕ} (n : ℕ) (γ : Fin f → Bool × Bool) :
    (Σ k : RouteBShapeKey n, RouteBKeyedFibre n γ k) ≃ RouteBJetlessShape n γ where
  toFun x := ⟨x.2.1, x.2.2.2⟩
  invFun c := ⟨routeBShapeKeyOf c.1, ⟨c.1, rfl, c.2⟩⟩
  left_inv := by
    rintro ⟨k, s, hk, hz⟩
    subst hk
    rfl
  right_inv c := rfl

/-- A summable family on the classes regroups over the allocation datum. -/
theorem routeB_class_hasSum_keyed {f n : ℕ} (γ : Fin f → Bool × Bool)
    (F : SelectedPlaneShape (m := n) (routeBJetLegs γ fun _ => JetMultiIndex.zero) → ℂ) {a : ℂ}
    (h : HasSum (fun c : RouteBJetlessShape n γ => F c.1) a) :
    HasSum (fun k : RouteBShapeKey n => ∑' c : RouteBKeyedFibre n γ k, F c.1) a := by
  classical
  have h1 := (routeBClassKeyedEquiv n γ).hasSum_iff.2 h
  refine HasSum.sigma h1 fun k => ?_
  exact (Summable.of_finite).hasSum

/-- The flipped retained legs of the classes. -/
theorem routeBJetLegs_flip {f : ℕ} (γ : Fin f → Bool × Bool) (k : Fin f) :
    routeBFlipLeg (routeBJetLegs γ (fun _ => JetMultiIndex.zero) k) =
      routeBJetLegs (routeBFlipColours γ) (fun _ => JetMultiIndex.zero) k := rfl

/-- The charge exchange of the jet-forgetful classes. -/
@[expose] noncomputable def routeBClassExchangeEquiv {f : ℕ} (n : ℕ) (γ : Fin f → Bool × Bool) :
    RouteBJetlessShape n γ ≃ RouteBJetlessShape n (routeBFlipColours γ) :=
  let e := routeBExchangeEquiv (m := n) (routeBJetLegs γ fun _ => JetMultiIndex.zero)
    (routeBJetLegs (routeBFlipColours γ) fun _ => JetMultiIndex.zero)
    (fun k => routeBJetLegs_flip γ k)
    (fun k => by simp [routeBJetLegs, routeBFlipLeg, routeBFlipColours])
  { toFun := fun c => ⟨e c.1, fun v l => c.2 v l⟩
    invFun := fun c => ⟨e.symm c.1, fun v l => c.2 v l⟩
    left_inv := fun c => Subtype.ext (e.symm_apply_apply c.1)
    right_inv := fun c => Subtype.ext (e.apply_symm_apply c.1) }

/-- The sum over the matchings of the rows of the exchanged class is the sum over the matchings of
the rows of the class with the flipped words. -/
theorem routeB_rows_classExchange
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {f n : ℕ} (γ : Fin f → Bool × Bool)
    (κ : Fin f ⊕ Fin n → ReferenceSamplingPlane) (hκ : ∑ a, κ a = 0)
    (B : SelectedPlaneWords) (col : Fin n → Fin 3) (c : RouteBJetlessShape n γ) :
    ∑ σ : Equiv.Perm (Fin (routeBClassExchangeEquiv n γ c).1.q),
        routeBFieldProfileJetRow D g j (routeBClassExchangeEquiv n γ c).1 κ B col σ =
      ∑ σ : Equiv.Perm (Fin c.1.q),
        routeBFieldProfileJetRow D g j c.1 κ (routeBFlipWords B) col σ := by
  classical
  change ∑ σ : Equiv.Perm (Fin c.1.q), routeBFieldProfileJetRow D g j
    (c.1.exchange _ (fun k => routeBJetLegs_flip γ k)) κ B col σ = _
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  have h := routeBFieldProfileJetRow_exchange D g j c.1 _ (fun k => routeBJetLegs_flip γ k) κ hκ B
    col σ⁻¹
  erw [inv_inv] at h
  exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
