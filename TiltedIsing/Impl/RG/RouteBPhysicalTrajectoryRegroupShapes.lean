-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryFieldJetRow

/-! # Jet-forgetful classes of selected shapes with retained legs

The shapes of a fixed jet-forgetful retained word `α`, summed over the retained jets `δ`, are in
bijection with pairs of a zero-jet representative and a full jet assignment on all field legs.
This is the finite regrouping which sums the jets inside the leaves. -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Retained legs with prescribed chiralities and colours and jets `δ`. -/
@[expose] def routeBJetLegs {t : ℕ} (α : Fin t → Bool × Bool) (δ : Fin t → JetMultiIndex) :
    Fin t → SelectedPlaneLeg := fun k => (α k, δ k)

/-- The jet-forgetful class representatives: shapes with zero jets on every leg. -/
@[expose] def RouteBJetlessShape {t : ℕ} (m : ℕ) (α : Fin t → Bool × Bool) : Type :=
  {c : SelectedPlaneShape (m := m) (routeBJetLegs α fun _ => JetMultiIndex.zero) //
    ∀ v l, (c.legs v l).2 = JetMultiIndex.zero}

/-- A jet assignment on all field legs of a class. -/
@[expose] def RouteBShapeJets {t m : ℕ} {α : Fin t → Bool × Bool} (c : RouteBJetlessShape m α) :
    Type := ∀ v, Fin (c.1.fields v) → JetMultiIndex

noncomputable instance {t m : ℕ} {α : Fin t → Bool × Bool} (c : RouteBJetlessShape m α) :
    Fintype (RouteBShapeJets c) := by unfold RouteBShapeJets; infer_instance

/-- The jets on the retained legs of a jet assignment. -/
@[expose] def routeBShapeOutJets {t m : ℕ} {α : Fin t → Bool × Bool} (c : RouteBJetlessShape m α)
    (δ : RouteBShapeJets c) : Fin t → JetMultiIndex :=
  fun k => δ (c.1.pick (.inr (.inr k))).1 (c.1.pick (.inr (.inr k))).2

/-- A class with a jet assignment whose retained jets are `δ0` is a shape with output `δ0`. -/
@[expose] def routeBShapeOfJets {t m : ℕ} {α : Fin t → Bool × Bool} (c : RouteBJetlessShape m α)
    (δ : RouteBShapeJets c) (δ0 : Fin t → JetMultiIndex) (h : routeBShapeOutJets c δ = δ0) :
    SelectedPlaneShape (m := m) (routeBJetLegs α δ0) :=
  { c.1 with
    legs := fun v l => ((c.1.legs v l).1, δ v l)
    black := c.1.black
    white := c.1.white
    output := fun k => by
      have hk := c.1.output k
      have h1 : (c.1.legs (c.1.pick (.inr (.inr k))).1 (c.1.pick (.inr (.inr k))).2).1 = α k :=
        congrArg Prod.fst hk
      exact Prod.ext h1 (congrFun h k) }

/-- Forgetting the jets of a shape. -/
@[expose] def routeBShapeForget {t m : ℕ} {α : Fin t → Bool × Bool} (δ0 : Fin t → JetMultiIndex)
    (d : SelectedPlaneShape (m := m) (routeBJetLegs α δ0)) :
    Σ c : RouteBJetlessShape m α, RouteBShapeJets c :=
  ⟨⟨{ d with
      legs := fun v l => ((d.legs v l).1, JetMultiIndex.zero)
      black := d.black
      white := d.white
      output := fun k => by
        have hk := d.output k
        have h1 : (d.legs (d.pick (.inr (.inr k))).1 (d.pick (.inr (.inr k))).2).1 = α k :=
          congrArg Prod.fst hk
        exact Prod.ext h1 rfl }, fun _ _ => rfl⟩,
    fun v l => (d.legs v l).2⟩

theorem routeBShapeOutJets_forget {t m : ℕ} {α : Fin t → Bool × Bool} (δ0 : Fin t → JetMultiIndex)
    (d : SelectedPlaneShape (m := m) (routeBJetLegs α δ0)) :
    routeBShapeOutJets (routeBShapeForget δ0 d).1 (routeBShapeForget δ0 d).2 = δ0 :=
  funext fun k => congrArg Prod.snd (d.output k)

theorem routeBShape_legs_congr {t m : ℕ} {out : Fin t → SelectedPlaneLeg}
    (d : SelectedPlaneShape (m := m) out) (legs' : ∀ i, Fin (d.fields i) → SelectedPlaneLeg)
    (h : legs' = d.legs)
    (b : ∀ k, let p := d.pick (.inl k); (legs' p.1 p.2).1.2 = true)
    (w : ∀ k, let p := d.pick (.inr (.inl k)); (legs' p.1 p.2).1.2 = false)
    (o : ∀ k, let p := d.pick (.inr (.inr k)); legs' p.1 p.2 = out k) :
    ({ d with legs := legs', black := b, white := w, output := o } :
      SelectedPlaneShape (m := m) out) = d := by
  revert legs' h b w o
  cases d
  intro legs' h
  subst legs'
  intro b w o
  rfl

/-- The fibre of the retained jets over `δ0` is the set of shapes with output `δ0`. -/
@[expose] def routeBFibreEquiv {t m : ℕ} (α : Fin t → Bool × Bool) (δ0 : Fin t → JetMultiIndex) :
    {e : Σ c : RouteBJetlessShape m α, RouteBShapeJets c //
      routeBShapeOutJets e.1 e.2 = δ0} ≃
    SelectedPlaneShape (m := m) (routeBJetLegs α δ0) where
  toFun e := routeBShapeOfJets e.1.1 e.1.2 δ0 e.2
  invFun d := ⟨routeBShapeForget δ0 d, routeBShapeOutJets_forget δ0 d⟩
  left_inv := by
    rintro ⟨⟨⟨c, hc⟩, δ⟩, h⟩
    apply Subtype.ext
    refine Sigma.ext (Subtype.ext ?_) HEq.rfl
    refine routeBShape_legs_congr c _ ?_ _ _ _
    exact funext fun v => funext fun l => Prod.ext rfl (hc v l).symm
  right_inv d := rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
