-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedContractedRegroup
public import TiltedIsing.Impl.RG.RouteBReferenceContractedRegroup
import all TiltedIsing.Impl.RG.SelectedFiniteWindowStagedContractedRegroup
import all TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedShellContact

/-! # Joint sums of contracted ordinary Taylor contacts -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private def parentFibreEquiv {I Q : Type} (tag : I → Q) {n : ℕ}
    (B : (Fin n → Q) → Type) :
    (Σ q : Σ p : Fin n → Q, B p, ∀ k, {t : I // tag t = q.1 k}) ≃ Σ t : Fin n → I, B (tag ∘ t) :=
  let F (p : Fin n → Q) : (∀ k, {t : I // tag t = p k}) ≃ {t : Fin n → I // tag ∘ t = p} :=
    { toFun := fun t => ⟨fun k => (t k).val, funext fun k => (t k).property⟩
      invFun := fun t k => ⟨t.val k,congrFun t.property k⟩
      left_inv := by intro t; rfl
      right_inv := by intro t; rfl }
  let E : (Σ p, Σ _ : B p, {t : Fin n → I // tag ∘ t = p}) ≃ Σ t : Fin n → I, B (tag ∘ t) :=
    { toFun := fun ⟨_,b,t⟩ => ⟨t.val,cast (congrArg B t.property).symm b⟩
      invFun := fun ⟨t,b⟩ => ⟨tag ∘ t,b,⟨t,rfl⟩⟩
      left_inv := by rintro ⟨p,b,⟨t,ht⟩⟩; subst p; rfl
      right_inv := by rintro ⟨t,b⟩; rfl }
  (Equiv.sigmaAssoc (β := B) (fun p _ => ∀ k, {t : I // tag t = p k})).trans
    ((Equiv.sigmaCongrRight fun p => Equiv.sigmaCongrRight fun _ => F p).trans E)

/-- Absolute summability of the native contracted contact series gives
the signed `HasSum` on the grouped contracted cuts jointly over arities. -/
theorem packet9RouteB_contractedContact_hasSum_of_native
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g : ℝ) (j : ℕ) (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 →
      ∀ {I : Fin 2 → Type} [Countable (I 0)] (L : NativePositionWordLabels I)
        (Y : NativePositionWords L) (U : SelectedPlaneWords)
        (hd : ∀ t k, (L.directions 0 t k).length ≤ 2) (lab : NativePositionLocalLabel 0),
      let tag := nativePositionGroupedWordIndex L hd
      let x (q : SelectedScalarInputWord) (t : {t // tag t = q}) : VM q.1.val 0 :=
        cast (congrArg (fun y : SelectedScalarInputWord => VM y.1.val 0) t.property) (Y 0 t.val)
      let K (r : ℕ) (t : Fin (r+1) → I 0) := {K : NativePositionRetainedSubset
        (fun k => L.degree 0 (t k)) (fun k => L.colors 0 (t k)) // 0 < K.pairs}
      let C (x : Σ r, Σ t : Fin (r+1) → I 0, K r t) :=
        nativePositionPlaneOrdinaryCutContact L (nativePositionShellGeometryP D g j) lab Y
          x.2.1 x.2.2.val
      (lab = .inr nativePositionLocalQuarticColors ∨ nativePositionLocalWordLabels.degree 0 lab = 2) →
      (∀ q, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x q t).variation) < ⊤) →
      (∀ q E, MeasurableSet E → HasSum (fun t => x q t E) (U q.1.val 0 q.2 Fin.elim0 E)) →
      Summable C →
      HasSum (fun q : Σ r, Σ p : Fin (r+1) → SelectedScalarInputWord, ContractedCut p =>
        finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D g j) 1 j U lab ⟨q.1,q.2.1,q.2.2.val⟩)
        (∑' q, C q) := by
  obtain ⟨κ₀,hκ₀,H⟩ := groupedCut_contact_of_parentFibres P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j κ hκ hcap D R hz I _ L Y U hd lab tag x K C hLab hMass hSet hC
  let z := nativeStepRatio D g j
  let Q := Σ r, Σ p : Fin (r+1) → SelectedScalarInputWord, ContractedCut p
  let N := Σ r, Σ t : Fin (r+1) → I 0, K r t
  let F (q : Q) := ∀ k : Fin (q.1+1), {t : I 0 // tag t = q.2.1 k}
  let cut (r : ℕ) (t : Fin (r+1) → I 0) : ContractedCut (tag ∘ t) ≃ K r t :=
    Equiv.subtypeEquiv (nativePositionRetainedSubsetSlotsEquiv
      (fun k => L.even 0 (t k)) (fun k => L.colors 0 (t k))) (fun _ => Iff.rfl)
  let E : (Σ q, F q) ≃ N :=
    (Equiv.sigmaAssoc (fun r q => F ⟨r,q⟩)).trans
      (Equiv.sigmaCongrRight fun r => (parentFibreEquiv tag (fun p => ContractedCut p)).trans
        (Equiv.sigmaCongrRight (cut r)))
  let A (q : Q) (t : F q) :=
    parentCutContact D z j lab q.2.1 q.2.2.val (fun k => x (q.2.1 k) (t k))
  have hA (q : Q) (t : F q) : A q t = C (E ⟨q,t⟩) := by
    obtain ⟨r,p,b⟩ := q
    suffices h : ∀ (t' : Fin (r+1) → I 0) (hp : tag ∘ t' = p),
        A ⟨r,p,b⟩ (fun k => ⟨t' k,congrFun hp k⟩) =
          C (E ⟨⟨r,p,b⟩,fun k => ⟨t' k,congrFun hp k⟩⟩) by
      exact h _ (funext fun k => (t k).property)
    intro t' hp
    subst p
    exact parentCutContact_eq_of_groupedWord L Y hd D z j lab t' b.val
  have hRaw : HasSum (fun s : Σ q, F q => A s.1 s.2) (∑' q, C q) :=
    (E.hasSum_iff.mpr hC.hasSum).congr_fun fun s => hA s.1 s.2
  change HasSum (fun q : Q => finiteWindowGroupedPlaneOrdinaryContact D z 1 j U lab
    ⟨q.1,q.2.1,q.2.2.val⟩) (∑' q, C q)
  apply hRaw.sigma
  intro q
  exact H i g j z κ hκ hcap hz hz ⟨q.2.1,q.2.2.val⟩
    (fun k => {t // tag t = q.2.1 k}) (fun k => x (q.2.1 k)) U
    (fun k => hMass (q.2.1 k)) (fun k => hSet (q.2.1 k)) lab hLab

/-- The native contracted activity budget pays the joint signed series
on the ordinary grouped cuts. No arity-dependent radius is used. -/
theorem packet9RouteB_contractedContact_hasSum_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∃ θ > 0, ∃ Γ ≥ 1, ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g : ℝ) (j : ℕ) (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 →
      ∀ {I : Fin 2 → Type} [Countable (I 0)] (L : NativePositionWordLabels I)
        (Y : NativePositionWords L) (U : SelectedPlaneWords)
        (hd : ∀ t k, (L.directions 0 t k).length ≤ 2) (lab : NativePositionLocalLabel 0),
      let tag := nativePositionGroupedWordIndex L hd
      let x (q : SelectedScalarInputWord) (t : {t // tag t = q}) : VM q.1.val 0 :=
        cast (congrArg (fun y : SelectedScalarInputWord => VM y.1.val 0) t.property) (Y 0 t.val)
      let A (t : I 0) := nativePositionPlaneLabelMass κ ρ R (L.directions 0 t) (Y 0 t)
      let K (r : ℕ) (t : Fin (r+1) → I 0) := {K : NativePositionRetainedSubset
        (fun k => L.degree 0 (t k)) (fun k => L.colors 0 (t k)) // 0 < K.pairs}
      (lab = .inr nativePositionLocalQuarticColors ∨ nativePositionLocalWordLabels.degree 0 lab = 2) →
      (∀ t, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(Y 0 t).variation) < ⊤) →
      (∑' t, A t) < ⊤ → ENNReal.ofReal θ * (∑' t, A t) ≤ 1/2 →
      (∀ q, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x q t).variation) < ⊤) →
      (∀ q E, MeasurableSet E → HasSum (fun t => x q t E) (U q.1.val 0 q.2 Fin.elim0 E)) →
      HasSum (fun q : Σ r, Σ p : Fin (r+1) → SelectedScalarInputWord, ContractedCut p =>
        finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D g j) 1 j U lab ⟨q.1,q.2.1,q.2.2.val⟩)
        (∑' r, ∑' t : Fin (r+1) → I 0, ∑' k : K r t,
          nativePositionPlaneOrdinaryCutContact L (nativePositionShellGeometryP D g j) lab Y t k.val) := by
  obtain ⟨κ₁,hκ₁,H⟩ := packet9RouteB_contractedContact_hasSum_of_native P
  obtain ⟨θ,Γ,κ₂,hθ,hΓ,hκ₂,S⟩ := selectedPositionPlaneOrdinaryCutContact_differenceMassAtRatio_le P
  refine ⟨min κ₁ κ₂,lt_min hκ₁ hκ₂,θ,hθ,Γ,hΓ,?_⟩
  intro i g j κ ρ hκ hcap hρ D R hz I _ L Y U hd lab tag x A K hLab hY hA ha hF hSet
  let z := nativeStepRatio D g j
  let Mass (U : NativePositionWords L) (t : I 0) :=
    nativePositionPlaneLabelMass κ ρ R (L.directions 0 t) (U 0 t)
  have hZero (t : I 0) : Mass 0 t = 0 := by simp [Mass, nativePositionPlaneLabelMass]
  have hZero' (t : I 0) :
      nativePositionPlaneLabelMass κ ρ ((2 : ℝ)^j)⁻¹ (L.directions 0 t)
        ((0 : NativePositionWords L) 0 t) = 0 := hZero t
  have hSmall : ENNReal.ofReal θ * (∑' t, max (Mass Y t) (Mass 0 t)) ≤ 1/2 := by
    simpa only [hZero, max_eq_left (zero_le : (0 : ℝ≥0∞) ≤ _)] using ha
  have hb := S i g j z hz hz κ ρ hκ (hcap.trans (min_le_right ..)) hρ L Y 0 hd hY
    (by intro t; simp) lab hLab hSmall
  let G := nativePositionShellGeometryPAtRatio D j z
  let C (p : Σ r, Σ t : Fin (r+1) → I 0, K r t) :=
    nativePositionPlaneOrdinaryCutContact L G lab Y p.2.1 p.2.2.val
  have hBound : (∑' p, ‖C p‖ₑ) ≤
      (24 * ENNReal.ofReal (((ρ/2)^4)⁻¹) + 72 * ENNReal.ofReal (((ρ/2)^2)⁻¹)) *
        (5 * ENNReal.ofReal (16*Γ/ρ^2) + 560 * ENNReal.ofReal θ * (∑' t, A t)) *
        (∑' t, A t) := by
    rw [ENNReal.tsum_sigma']
    simp_rw [ENNReal.tsum_sigma', C]
    simpa only [planeOrdinaryCutContact_zero, sub_zero, hZero',
      max_eq_left (zero_le : (0 : ℝ≥0∞) ≤ _)] using hb
  have hzC : (∑' p, ‖C p‖ₑ) < ⊤ := hBound.trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by finiteness)
      (ENNReal.add_lt_top.mpr ⟨by finiteness, ENNReal.mul_lt_top (by finiteness) hA⟩)) hA)
  have hC : Summable C := Summable.of_enorm hzC.ne
  have h := H i g j κ hκ (hcap.trans (min_le_left ..)) hz L Y U hd lab hLab hF hSet hC
  convert h using 1
  change (∑' r, ∑' t, ∑' k, C ⟨r,t,k⟩) = ∑' p, C p
  rw [hC.tsum_sigma]
  refine tsum_congr fun r => ?_
  exact (hC.sigma_factor r).tsum_sigma.symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
