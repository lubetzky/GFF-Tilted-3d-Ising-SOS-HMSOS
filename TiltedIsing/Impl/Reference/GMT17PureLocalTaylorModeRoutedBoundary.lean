-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeShapeConservation
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeBoundary
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRecursiveModeGraphs
import all TiltedIsing.Impl.RG.FirstTreesRoleSupport

/-! # Constrained line sums of the signed shell

At fixed shape, the signed shell boundary coefficient factors over the children
and the diagonal shell lines. The surviving terms satisfy one momentum
conservation equation per vertex (GMT20 Appendix B, arXiv:1904.07526).
-/

public section

open Classical

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters

/-- Signed shell multiplier times the child boundaries at the paired labels. -/
@[expose] noncomputable def wickModeLineWeight {D : ℝ → ℕ}
    (W : ℕ → OrderedModeExpansion D) (L : ℝ) (u : PositiveIncomingOrders)
    (a : ModeChildShapes W u) (E : BalancedWickChoice (modeChildColour W u a)) (σ : ModePairings E)
    (g : Fin (D L) → ℂ) :
    let role := firstTreeChoiceRole (modeChildColour W u a) E.val
    (Fin (firstTreeRoleCount role .external) → Fin (D L)) →
      (Fin (firstTreeRoleCount role .fastBlack) → Fin (D L)) → ℂ :=
  fun ext line =>
    let f := balancedWickFamily (orderedModeOccurrenceFamily (modeChildValence W u a)) E
    let c := (((u.1+1).factorial : ℂ)⁻¹ * f.wickSign) * ((Equiv.Perm.sign σ : ℤ) : ℂ)
    (c * ∏ k, g (line k)) *
      ∏ i, (W (u.2 i)).boundaryWeight L (a i)
        (fun k => wickPairedSlotLabels E σ line ext (finSigmaFinEquiv ⟨i,k⟩))

/-- Vertex equations with the original orientation of the signed Wick pairing. -/
@[expose] noncomputable def wickModeVertexLaw {D : ℝ → ℕ}
    {A : Type*} [AddCommGroup A] (W : ℕ → OrderedModeExpansion D)
    (u : PositiveIncomingOrders) (a : ModeChildShapes W u)
    (E : BalancedWickChoice (modeChildColour W u a)) (σ : ModePairings E) :
    let colour := modeChildColour W u a
    let role := firstTreeChoiceRole colour E.val
    (Fin (firstTreeRoleCount role .external) → A) →
      (Fin (firstTreeRoleCount role .fastBlack) → A) → Prop :=
  fun ext line =>
    let role := firstTreeChoiceRole (modeChildColour W u a) E.val
    let s := firstTreeRoleExternalSlot role E.property
    let f := balancedWickFamily (orderedModeOccurrenceFamily (modeChildValence W u a)) E
    ∀ v, wickLineDivergence f.blackVertex f.whiteVertex σ line v =
      ∑ k, if (modeOwner W u a (s k)).1 = v then orientedMomentum (modeChildColour W u a (s k)) (ext k)
        else 0

/-- Factor the actual shell coefficient over diagonal lines and child
boundaries, with all the vertex equations imposed. -/
theorem OrderedModeExpansion.Conserves.boundaryWeight_shell_eq_constrained
    {D : ℝ → ℕ} {A : Type*} [AddCommGroup A] {p : (L : ℝ) → Fin (D L) → A}
    (W : ℕ → OrderedModeExpansion D) (hW : ∀ n, (W n).Conserves p)
    (g : (L : ℝ) → Fin (D L) → ℂ) (n : ℕ) (L : ℝ) (j : ModeOrderTuple n)
    (a : ModeChildShapes W j.val) (E : BalancedWickChoice (modeChildColour W j.val a))
    (σ : ModePairings E) :
    let u := j.val
    let role := firstTreeChoiceRole (modeChildColour W u a) E.val
    let f := balancedWickFamily (orderedModeOccurrenceFamily (modeChildValence W u a)) E
    ∀ ext : Fin (firstTreeRoleCount role .external) → Fin (D L),
      (OrderedModeExpansion.shell W g n).boundaryWeight L ⟨j,a,E,σ⟩ ext =
        if (diracWickContractionGraph f.blackVertex f.whiteVertex σ).reachableSetoid = ⊤ then
          ∑ line : Fin (firstTreeRoleCount role .fastBlack) → Fin (D L),
            if wickModeVertexLaw W u a E σ (p L ∘ ext) (p L ∘ line) then
              wickModeLineWeight W L u a E σ (g L) ext line
            else 0
        else 0 := by
  intro u role f ext
  let c := (((u.1+1).factorial : ℂ)⁻¹ * f.wickSign) * ((Equiv.Perm.sign σ : ℤ) : ℂ)
  let M i := (W (u.2 i)).Assignment L (a i)
  let mFinite (i : Fin (u.1+1)) : Fintype (M i) := (W (u.2 i)).finiteAssignment L (a i)
  let lbl (i : Fin (u.1+1)) (m : M i) k := genSite ((W (u.2 i)).label L (a i) m k)
  let weight (i : Fin (u.1+1)) (m : M i) := (W (u.2 i)).weight L (a i) m
  let connected := (diracWickContractionGraph f.blackVertex f.whiteVertex σ).reachableSetoid = ⊤
  let lblAll (m : (i : Fin (u.1+1)) → M i) (k : Fin (∑ i, modeChildValence W u a i)) :=
    let y := modeOwner W u a k
    lbl y.1 (m y.1) y.2
  let boundary := @wickBoundaryCoefficient _ (Fin (D L)) ((i : Fin (u.1+1)) → M i)
    ((OrderedModeExpansion.shell W g n).finiteAssignment L ⟨j,a,E,σ⟩) inferInstance
    _ E σ lblAll
  have hpre (m : (i : Fin (u.1+1)) → M i) :
      ((((u.1+1).factorial : ℂ)⁻¹ * ∏ i, weight i (m i)) *
        f.wickSign * ((Equiv.Perm.sign σ : ℤ) : ℂ)) = c * ∏ i, weight i (m i) := by
    dsimp only [c]
    ac_rfl
  calc
    _ = boundary (fun m => c * ∏ i, weight i (m i)) (g L) ext connected :=
      (OrderedModeExpansion.boundaryWeight_shell_eq_wickBoundaryCoefficient
        W g n L j a E σ ext).trans
        (congrArg (fun F => boundary F (g L) ext connected) (funext hpre))
    _ = if connected then
          ∑ line : Fin (firstTreeRoleCount role .fastBlack) → Fin (D L),
            (c * ∏ k, g L (line k)) *
              ∏ i, (W (u.2 i)).boundaryWeight L (a i)
                (fun k => wickPairedSlotLabels E σ line ext (finSigmaFinEquiv ⟨i,k⟩))
        else 0 := by
      have hprod := @wickBoundaryCoefficient_eq_prod_children (u.1+1)
        (modeChildValence W u a) M mFinite (Fin (D L)) inferInstance inferInstance
        (modeChildColour W u a) E σ lbl weight (g L) c ext connected
      simpa only [boundary, lblAll, modeOwner, OrderedModeExpansion.boundaryWeight,
        OrderedModeExpansion.shell, lbl, weight] using hprod
    _ = _ := by
      change (if connected then _ else _) = (if connected then _ else _)
      split_ifs
      · let owner i := (modeOwner W u a i).1
        have hb : f.blackVertex = owner ∘ firstTreeRoleBlackSlot role E.property := rfl
        have hw : f.whiteVertex = owner ∘ firstTreeRoleWhiteSlot role E.property := rfl
        simp only [wickModeVertexLaw, wickModeLineWeight, Function.comp_apply]
        change (∑ _, _) = ∑ line, if ∀ v, wickLineDivergence f.blackVertex f.whiteVertex σ (p L ∘ line) v =
            ∑ k, if owner (firstTreeRoleExternalSlot role E.property k) = v then
              orientedMomentum (modeChildColour W u a (firstTreeRoleExternalSlot role E.property k))
                (p L (ext k)) else 0
          then _ else 0
        rw [hb, hw]
        exact OrderedModeExpansion.Conserves.sum_childBoundary_eq_sum_vertexEquations
          W hW L u a E σ ext (fun line => c * ∏ k, g L (line k))
      · rfl

end TiltedIsing.Impl.Reference.SiteCluster
