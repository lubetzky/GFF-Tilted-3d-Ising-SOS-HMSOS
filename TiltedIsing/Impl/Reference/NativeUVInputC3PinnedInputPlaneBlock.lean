-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3NativePlacementPlaneLimit
public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputActivePair
public import TiltedIsing.Impl.RG.ReferencePlanarPlacedHistorySlots
public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellNative
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian

/-! # Plane limit of a source-free signed occupied block -/

public section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Read the rooted histories of a placement indexed by an occupied arity. -/
@[expose] noncomputable def nativeUVC3PlanarPlacementReadoutOnArity
    {b d f : ℕ} (f' q' : Fin b → ℕ)
    (β : ∀ i, Fin (f' i) → Bool × Bool) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (L : ℝ) [Fact (0 < L)] (h : ℤ) (j : Fin f ⊕ Fin 0)
    (F : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℂ) (root : Fin b)
    (p : Fin (firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .external) ≃ Fin f)
    (μ : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ) : ℂ := by
  cases b with
  | zero => exact Fin.elim0 root
  | succ b => exact nativeUVC3PlanarPlacementReadout f' q' β κ E u hc L h j F root p μ

/-- The signed plane readout of the active placements in a source-free
occupied block, with the factorial attached to its bare labels. -/
@[expose] noncomputable def nativeUVC3PlanarShellBlockReadout
    {r B d : ℕ} (a : ℝ) (top : NativeUVC3TopDilation) (M h : ℕ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+0)) B)) (hS : S.Nonempty)
    (layout : ReferenceUVIncomingBlockEnumeration (r := r) (q := 0) S)
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin 0) (L₀ : ℝ) [Fact (0 < L₀)]
    (F : ((Fin u.card ⊕ Fin 0) → ℝ × ℝ) → ℂ) (_hF : Measurable F)
    (C : ℝ) (_hC : ∀ x, ‖F x‖ ≤ C) : ℂ := by
  classical
  let b := Fintype.card S
  let ι : Fin b ≃ S := (Fintype.equivFin S).symm
  let R (i : Fin b) := layout.couplingOrder (ι i)
  let Q (i : Fin b) := layout.sourceOrder (ι i)
  let G (i : Fin b) := (ι i).val.2.val
  let root : Fin b := ⟨0, by simpa only [b, Fintype.card_coe] using Finset.card_pos.mpr hS⟩
  let E (l : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl l)
  let weight := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ) * ((0 : ℕ).factorial : ℝ) * (u.card.factorial : ℝ))
  exact if hocc : ∀ i, 0 < G i + Q i ∧ Even (G i) then
    (weight : ℂ) * ∑ β : ∀ i, Fin (G i) → Bool × Bool,
      ∑ κ : ∀ i, Fin (G i) → Option (Fin u.card),
        if hk : referenceUV_hasUniquePlacementLabels κ then
          let e := referenceUV_placedSlotEquiv κ hk
          if (∀ l, α l = β (e l).1 (e l).2.val) ∧ (¬ ∀ i l, (κ i l).isSome) then
            if hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
                firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack then
              let p := (referencePlanar_placedHistory_externalOrder β κ hc e).choose
              let j₀ (i : Fin b) : Fin (G i) ⊕ Fin (Q i) :=
                finSumFinEquiv.symm ⟨0, (hocc i).1⟩
              let P (i : Fin b) := nativeUVC3TopPlaneCoefficient (r := R i) top a (h+1) M
                (Fin.elim0 ∘ layout.sourceLabels (ι i)) (β i) (j₀ i)
              nativeUVC3PlanarPlacementReadoutOnArity G Q β κ E u hc L₀ (h+1 : ℕ) j F root p P
            else 0
          else 0
        else 0
  else 0

private theorem placement_nativeChildren_pair_tendsto
    {b d f : ℕ} (a : ℝ) (ha : 0 < a) (top : NativeUVC3TopDilation)
    (M h : ℕ) (hM : h+1 ≤ M) (r' f' q' : Fin b → ℕ)
    [∀ i, Nonempty (Fin (r' i + q' i))]
    (β : ∀ i, Fin (f' i) → Bool × Bool) (χ : ∀ i, Fin (q' i) → Bool)
    (j₀ : ∀ i, Fin (f' i) ⊕ Fin (q' i)) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin 0 ≃ Σ i, Fin (q' i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d))) (j : Fin f ⊕ Fin 0)
    (heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (L₀ : ℝ) [Fact (0 < L₀)] (F : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (K : ℝ) (hK : 0 ≤ K) (hFb : ∀ x, ‖F x‖ ≤ K) (root : Fin b) :
    let L := referencePlanar_side
    let hL := referencePlanar_side_pos
    letI (k : ℕ) : Fact (0 < L k) := ⟨hL k⟩
    let T k i := nativeUVC3TopCoefficient (L k) a (hL k) ha top (h+1) M (r' i) (χ i) (β i) (j₀ i)
    let P i := nativeUVC3TopPlaneCoefficient (r := r' i) top a (h+1) M (χ i) (β i) (j₀ i)
    let V k := nativeUVC3PinnedInputPlacement (L k) (hL k) (M+1) h (h+1 : ℕ) β κ e t E u (T k)
    let p := (referencePlanar_placedHistory_externalOrder β κ hc e).choose
    Tendsto (fun k => ((L k : ℂ)^2)⁻¹ * (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_wrappedCoefficientReanchor L₀ j
        (referenceUV_wrappedCoefficientReanchor (L k) j (V k))])) atTop
      (𝓝 (nativeUVC3PlanarPlacementReadoutOnArity f' q' β κ E u hc L₀ (h+1 : ℕ) j F root p P)) := by
  cases b with
  | zero => exact Fin.elim0 root
  | succ b =>
      exact nativeUVC3PinnedInputPlacement_nativeChildren_pair_tendsto a ha top M h hM
        r' f' q' β χ j₀ κ e t E u j heven hc L₀ F hF K hK hFb root
        _ (referencePlanar_placedHistory_externalOrder β κ hc e).choose_spec

set_option backward.isDefEq.respectTransparency false in
/-- On the actual torus children, a bounded test of the signed block
converges to the explicit plane sum of its active placements. -/
theorem nativeUVC3PinnedInputShellBlock_pair_tendsto_plane
    {r B d : ℕ} (a : ℝ) (ha : 0 < a) (top : NativeUVC3TopDilation)
    (M h : ℕ) (hM : h+1 ≤ M)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+0)) B)) (hS : S.Nonempty)
    (layout : ReferenceUVIncomingBlockEnumeration (r := r) (q := 0) S)
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin 0) (L₀ : ℝ) [Fact (0 < L₀)]
    (F : ((Fin u.card ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (C : ℝ) (hC : 0 ≤ C) (hFb : ∀ x, ‖F x‖ ≤ C) :
    let L := referencePlanar_side
    let hL := referencePlanar_side_pos
    letI (k : ℕ) : Fact (0 < L k) := ⟨hL k⟩
    let ι := (Fintype.equivFin S).symm
    let block k (l : ℤ) := nativeUVC3PinnedInputShellBlock (L k) (hL k) (M+1) l (h+1 : ℕ)
      S layout u α (fun β i => nativeUVC3PinnedTorusInputs (L k) a (hL k) ha top (h+1) M
        (layout.couplingOrder (ι i)) (layout.sourceOrder (ι i)) (ι i).val.2.val
        (Fin.elim0 ∘ layout.sourceLabels (ι i)) (β i))
    Tendsto (fun k => ((L k : ℂ)^2)⁻¹ * (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_wrappedCoefficientReanchor L₀ j
          (referenceUV_wrappedCoefficientReanchor (L k) j (block k h - block k (h+1 : ℕ)))]))
      atTop (𝓝 (nativeUVC3PlanarShellBlockReadout a top M h S hS layout u α j L₀ F hF C hFb)) := by
  classical
  intro L hL ι block
  letI (k : ℕ) : Fact (0 < L k) := ⟨hL k⟩
  let b := Fintype.card S
  let R (i : Fin b) := layout.couplingOrder (ι i)
  let Q (i : Fin b) := layout.sourceOrder (ι i)
  let G (i : Fin b) := (ι i).val.2.val
  let χ (i : Fin b) : Fin (Q i) → Bool := Fin.elim0 ∘ layout.sourceLabels (ι i)
  let V k (β : ∀ i, Fin (G i) → Bool × Bool) (i : Fin b) :=
    nativeUVC3PinnedTorusInputs (L k) a (hL k) ha top (h+1) M (R i) (Q i) (G i) (χ i) (β i)
  have hside (k : ℕ) : 1 ≤ L k := by
    change 1 ≤ (k : ℝ) + 1
    linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨_, _, _, _, _, _, Hpot⟩ := nativeUVTorusPotential_uniformBounds_on_interval a a 0 ha
    le_rfl le_rfl
  have hv (k : ℕ) : Continuous (nativeUVTorusPotential (L k) a (hL k) ha) :=
    (Hpot a le_rfl le_rfl (L k) (hL k) (hside k)).continuous
  have hV k β i : IsFiniteMeasure (V k β i).variation :=
    nativeUVC3PinnedTorusInputs_finite (L k) a (hL k) ha (hv k) top (h+1) M _ _ _ _ _
  have heq (k : ℕ) := nativeUVC3PinnedInputShellBlock_pair_eq_activeSum (L k) (hL k) (M+1)
    h (h+1 : ℕ) S layout hS u α j L₀ F hF C hFb (V k) (hV k)
  dsimp only at heq
  change ∀ k : ℕ, ((L k : ℂ)^2)⁻¹ * (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ;
    referenceUV_wrappedCoefficientReanchor L₀ j
      (referenceUV_wrappedCoefficientReanchor (L k) j (block k h - block k (h+1 : ℕ)))]) = _ at heq
  unfold nativeUVC3PlanarShellBlockReadout
  dsimp only
  by_cases hocc : ∀ i : Fin b, 0 < G i + Q i ∧ Even (G i)
  · rw [dite_eq_left hocc]
    have ho := hocc
    dsimp only [b, G, Q, ι] at ho
    simp only [ite_eq_left ho] at heq
    simp_rw [heq]
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun β _ => tendsto_finsetSum _ fun κ _ => ?_)
    by_cases hk : referenceUV_hasUniquePlacementLabels κ
    swap
    · simp only [dite_eq_right hk]
      exact tendsto_const_nhds
    simp only [dite_eq_left hk]
    let e := referenceUV_placedSlotEquiv κ hk
    by_cases he : (∀ l, α l = β (e l).1 (e l).2.val) ∧ (¬ ∀ i l, (κ i l).isSome)
    swap
    · have hn : ¬ ((∀ l, α l = β (e l).1 (e l).2.val) ∧ (¬ ∀ i l, (κ i l).isSome) ∧
          firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
            firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack) :=
        fun H => he ⟨H.1, H.2.1⟩
      dsimp only [e] at he hn
      simp only [ite_eq_right he, ite_eq_right hn]
      exact tendsto_const_nhds
    dsimp only [e] at he
    simp only [ite_eq_left he]
    by_cases hb : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
        firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack
    swap
    · have hn : ¬ ((∀ l, α l = β (e l).1 (e l).2.val) ∧ (¬ ∀ i l, (κ i l).isSome) ∧
          firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
            firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack) :=
        fun H => hb H.2.2
      dsimp only [e] at hn
      simp only [dite_eq_right hb, ite_eq_right hn]
      exact tendsto_const_nhds
    have hact := And.intro he.1 (And.intro he.2 hb)
    simp only [dite_eq_left hb, ite_eq_left hact]
    haveI (i : Fin b) : Nonempty (Fin (R i + Q i)) := ⟨⟨0, layout.occupied (ι i)⟩⟩
    let j₀ (i : Fin b) : Fin (G i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
    let t : Fin 0 ≃ Σ i, Fin (Q i) := layout.sourceSlots.trans ((Equiv.sigmaCongrLeft ι).symm)
    let E (l : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl l)
    have hlim := placement_nativeChildren_pair_tendsto a ha top M h hM R G Q β χ j₀ κ e
      t E u j (fun i => (hocc i).2) hb L₀ F hF C hC hFb (⟨0, by simpa only [b, Fintype.card_coe] using Finset.card_pos.mpr hS⟩)
    refine hlim.congr' (.of_forall fun k => ?_)
    have hinput (i : Fin b) : V k β i = nativeUVC3TopCoefficient (L k) a (hL k) ha top (h+1) M
        (R i) (χ i) (β i) (j₀ i) := by
      have hRq : 0 < R i + Q i := layout.occupied (ι i)
      simp only [V, j₀, nativeUVC3PinnedTorusInputs, dite_eq_left (hocc i).1, ite_eq_left hRq]
    dsimp only

    rw [funext hinput]
  · rw [dite_eq_right hocc]
    have ho := hocc
    dsimp only [b, G, Q, ι] at ho
    simp only [ite_eq_right ho] at heq
    simp_rw [heq]
    exact tendsto_const_nhds

end TiltedIsing.Impl.Reference
