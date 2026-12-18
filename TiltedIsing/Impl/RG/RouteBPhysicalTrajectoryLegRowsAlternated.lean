-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryLegJetRowAlt
import TiltedIsing.Impl.RG.RouteBReferenceContractedSumRegroup

/-! # Exterior-leg rows are invariant under the local alternation of the vertex words

For a keyed fibre of shapes with `t` retained legs (closed under local field permutations), the
sum over the shapes and the matchings of the jet-summed rows of the flipped and alternated table is
the same sum for the table itself. This is the analogue, with retained legs and jets, of
`routeB_scalarProfileAllocation_eq_alternated`. -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The alternated vertex measure, expanded over local permutations. -/
theorem routeB_alternatedFlip_input_eq
    {ℓ m : ℕ} {out : Fin ℓ → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (Z : SelectedPlaneWords) (col : Fin m → Fin 3) (v : Fin (s.r+1))
    (δ : Fin (s.fields v) → JetMultiIndex) :
    routeBReceiverAlternated (routeBFlipWords Z) (s.fields v) (s.sources v)
        (fun l => ((s.legs v l).1, δ l)) (fun i => col (s.sourceSlots.symm ⟨v,i⟩)) =
      ∑ τ : Equiv.Perm (Fin (s.fields v)), ((τ.sign : ℂ) / (s.fields v).factorial) •
        (Z (s.fields v) (s.sources v) (fun l => ((s.legs v (τ l)).1, δ (τ l)))
          (fun i => col (s.sourceSlots.symm ⟨v,i⟩))).map (fun x => x ∘ Sum.map τ.symm id) := by
  simp only [routeBReceiverAlternated, routeBFlipWords, Bool.not_not, Prod.eta]

/-- The sum over the keyed fibre of the rows of the flipped, alternated table equals the sum of
the rows of the table. -/
theorem routeB_legRows_sum_alternated
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {ℓ m : ℕ} {out : Fin ℓ → SelectedPlaneLeg}
    (P : SelectedPlaneShape (m := m) out → Prop)
    (hP : ∀ (s : SelectedPlaneShape (m := m) out) π, P s ↔ P (s.permuteLegFields π))
    (key : RouteBShapeKey m) (κ : Fin ℓ ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ a, κ a = 0)
    (Z : SelectedPlaneWords) (col : Fin m → Fin 3) :
    ∑' c : {s : SelectedPlaneShape (m := m) out // routeBShapeKeyOf s = key ∧ P s},
        ∑ σ, routeBFieldProfileJetRow D g j c.1 κ
          (routeBReceiverAlternated (routeBFlipWords Z)) col σ =
      ∑' c : {s : SelectedPlaneShape (m := m) out // routeBShapeKeyOf s = key ∧ P s},
        ∑ σ, routeBFieldProfileJetRow D g j c.1 κ Z col σ := by
  classical
  let S := {s : SelectedPlaneShape (m := m) out // routeBShapeKeyOf s = key ∧ P s}
  haveI : Finite S := by
    haveI := routeBShape_keyed_finite out key
    exact Finite.of_injective (fun c : S => (⟨c.1, c.2.1⟩ :
      {s : SelectedPlaneShape (m := m) out // routeBShapeKeyOf s = key}))
      (fun a b h => Subtype.ext (by simpa using h))
  letI : Fintype S := Fintype.ofFinite S
  let Pm (k : RouteBShapeKey m) := ∀ v, Equiv.Perm (Fin (k.2.1 v))
  let order (s : S) : Pm key ≃ (∀ v, Equiv.Perm (Fin (s.val.fields v))) :=
    Equiv.cast (congrArg Pm s.property.1.symm)
  let pick (π : Pm key) : S ≃ S := routeBLegFieldPermEquiv P hP key (fun v => (π v).symm)
  have hOrder (s : S) (π : Pm key) :
      order s (fun v => (π v).symm) = fun v => (order s π v).symm := by
    have h (k l : RouteBShapeKey m) (e : k = l) (p : Pm k) :
        Equiv.cast (congrArg Pm e) (fun v => (p v).symm) =
          (fun v => ((Equiv.cast (congrArg Pm e)) p v).symm) := by
      cases e
      rfl
    exact h key _ s.property.1.symm π
  let matching (π : Pm key) (s : S) : Equiv.Perm (Fin s.val.q) ≃
      Equiv.Perm (Fin (pick π s).val.q) :=
    routeBLegMatchingPermEquiv s.val (order s (fun v => (π v).symm))
  let WdZ (u : SelectedPlaneShape (m := m) out) (W : SelectedPlaneWords) v
      (δ : Fin (u.fields v) → JetMultiIndex) : VM (u.fields v) (u.sources v) :=
    W (u.fields v) (u.sources v) (fun l => ((u.legs v l).1, δ l))
      (fun i => col (u.sourceSlots.symm ⟨v,i⟩))
  let right (s : S) (σ : Equiv.Perm (Fin s.val.q)) : ℂ :=
    routeBLegJetRowRaw D g j s.val κ (WdZ s.val Z) σ
  let left (π : Pm key) (s : S) (σ : Equiv.Perm (Fin s.val.q)) : ℂ :=
    let θ := order s (fun v => (π v).symm)
    (∏ v, ((θ v).sign : ℂ)) * routeBLegJetRowRaw D g j s.val κ
      (fun v δ => (WdZ (pick π s).val Z v (fun l => δ ((θ v).symm l))).map
        (fun x => x ∘ Sum.map (θ v) id)) σ
  have hRow (π : Pm key) (s : S) (σ : Equiv.Perm (Fin s.val.q)) :
      left π s σ = right (pick π s) (matching π s σ) :=
    (routeB_legJetRowRaw_permuteFields D g j s.val (order s (fun v => (π v).symm)) σ κ hκ
      (WdZ (pick π s).val Z)).symm
  have hRegroup := routeB_contractedSum_regroup (Fin (key.1+1)) key.2.1
    (fun _ => S) S (fun _ s => Equiv.Perm (Fin s.val.q)) (fun s => Equiv.Perm (Fin s.val.q))
    pick matching left right hRow
  simp only [tsum_fintype]
  have hRight : ∑ s : S, ∑ σ, routeBFieldProfileJetRow D g j s.1 κ Z col σ =
      ∑ s : S, ∑ σ, right s σ := rfl
  rw [hRight, ← hRegroup]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hFields : (∏ v, ((key.2.1 v).factorial : ℂ)⁻¹) =
      ∏ v, ((s.val.fields v).factorial : ℂ)⁻¹ :=
    (congrArg (fun k : RouteBShapeKey m => ∏ v, ((k.2.1 v).factorial : ℂ)⁻¹)
      s.property.1).symm
  rw [hFields]
  let colour (v : Fin (s.val.r+1)) (i : Fin (s.val.sources v)) := col (s.val.sourceSlots.symm ⟨v,i⟩)
  let Uτ (τ : ∀ v, Equiv.Perm (Fin (s.val.fields v))) v
      (δ : Fin (s.val.fields v) → JetMultiIndex) : VM (s.val.fields v) (s.val.sources v) :=
    (Z (s.val.fields v) (s.val.sources v) (fun l => ((s.val.legs v (τ v l)).1, δ (τ v l)))
      (colour v)).map (fun x => x ∘ Sum.map (τ v).symm id)
  have e (π : Pm key) (v : Fin (s.val.r+1)) :
      order s (fun v => (π v).symm) v = (order s π v).symm := congrFun (hOrder s π) v
  have hlegs (π : Pm key) (v : Fin (s.val.r+1)) (l : Fin (s.val.fields v)) :
      (pick π s).val.legs v l = s.val.legs v (order s π v l) := by
    change s.val.legs v (((order s (fun v => (π v).symm)) v).symm l) = _
    rw [e]
    simp
  have hpoint (π : Pm key) :
      left π s σ = (∏ v, ((order s π v).sign : ℂ)) *
        routeBLegJetRowRaw D g j s.val κ (fun v δ => Uτ (order s π) v δ) σ := by
    change (∏ v, ((order s (fun v => (π v).symm) v).sign : ℂ)) * _ = _
    simp only [e, Equiv.Perm.sign_symm]
    congr 1
    refine congrArg (fun W => routeBLegJetRowRaw D g j s.val κ W σ) ?_
    funext v δ
    have hfun : (fun l : Fin (s.val.fields v) =>
        (((pick π s).val.legs v l).1, δ ((order s π v).symm.symm l))) =
        fun l => ((s.val.legs v (order s π v l)).1, δ (order s π v l)) := by
      funext l
      rw [hlegs π v l]
      simp
    exact congrArg (fun f => (Z (s.val.fields v) (s.val.sources v) f (colour v)).map
      (fun x => x ∘ Sum.map (order s π v).symm id)) hfun
  let U' (v : Fin (s.val.r+1)) (τ : Equiv.Perm (Fin (s.val.fields v)))
      (δ : Fin (s.val.fields v) → JetMultiIndex) : VM (s.val.fields v) (s.val.sources v) :=
    (Z (s.val.fields v) (s.val.sources v) (fun l => ((s.val.legs v (τ l)).1, δ (τ l)))
      (colour v)).map (fun x => x ∘ Sum.map τ.symm id)
  have hAlt : routeBFieldProfileJetRow D g j s.1 κ
      (routeBReceiverAlternated (routeBFlipWords Z)) col σ =
      ∑ τ : ∀ v, Equiv.Perm (Fin (s.val.fields v)),
        (∏ v, (((τ v).sign : ℂ) / (s.val.fields v).factorial)) *
          routeBLegJetRowRaw D g j s.val κ (fun v δ => U' v (τ v) δ) σ := by
    rw [routeBFieldProfileJetRow_eq_raw]
    have hW : (fun v δ => routeBReceiverAlternated (routeBFlipWords Z) (s.val.fields v)
        (s.val.sources v) (fun l => ((s.val.legs v l).1, δ l)) (colour v)) =
        fun v δ => ∑ τ : Equiv.Perm (Fin (s.val.fields v)),
          ((τ.sign : ℂ) / (s.val.fields v).factorial) • U' v τ δ := by
      funext v δ
      exact routeB_alternatedFlip_input_eq s.val Z col v δ
    exact (congrArg (fun W => routeBLegJetRowRaw D g j s.val κ W σ) hW).trans
      (routeB_legJetRowRaw_sum_fieldPermutations D g j hz s.val κ σ U'
        (fun v τ => (τ.sign : ℂ) / (s.val.fields v).factorial))
  rw [hAlt]
  simp_rw [hpoint]
  have hr := (order s).sum_comp (fun τ => (∏ v, ((s.val.fields v).factorial : ℂ)⁻¹) *
    ((∏ v, ((τ v).sign : ℂ)) * routeBLegJetRowRaw D g j s.val κ (fun v δ => Uτ τ v δ) σ))
  refine Eq.trans ?_ hr.symm
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hU : routeBLegJetRowRaw D g j s.val κ (fun v δ => U' v (τ v) δ) σ =
      routeBLegJetRowRaw D g j s.val κ (fun v δ => Uτ τ v δ) σ := rfl
  rw [hU, Finset.prod_div_distrib]
  simp only [div_eq_mul_inv, Finset.prod_inv_distrib]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
