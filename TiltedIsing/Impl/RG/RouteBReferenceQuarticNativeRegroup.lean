-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGroupedQuarticSeries
public import TiltedIsing.Impl.RG.RouteBReferenceNativeCarryLocal
public import TiltedIsing.Impl.RG.RouteBReferenceConservedLocalCarry
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedShellContact
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedContractedRegroup
import TiltedIsing.Impl.RG.RouteBReferenceExteriorQuartic

/-! # Regrouping the undivided quartic coefficient by native parents -/

public section

open MeasureTheory Set
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

local notation "canonical" => nativePositionLocalQuarticColors

private theorem canonical_sign_sum :
    (∑ π : Equiv.Perm (Fin 4), (π.sign : ℂ) * (if canonical = canonical ∘ π then 1 else 0)) =
      1 := by
  classical
  rw [Fintype.sum_eq_single (1 : Equiv.Perm (Fin 4))]
  · simp
  · intro π hπ
    have hne : canonical ≠ canonical ∘ π := fun h =>
      hπ (Equiv.ext fun k => nativePositionLocalQuarticEquiv.injective (congrFun h k).symm)
    simp [hne]

private theorem carry_local_eq_contact {f : ℕ} (D : AdaptedInfraredCutoffData)
    (β : ReceiverLegs f) (dirs : Fin f → List (Fin 2)) (V : VM f 0)
    (trim : NativePositionTrim f 0 dirs) :
    packet9RouteB_retainedCutLocal D canonical 0 β dirs V =
      nativePositionContactAmplitude (m := 0) trim nativePositionTrimGeometryP (Prod.fst ∘ β)
        1 V (.inr canonical) := by
  by_cases hf : f = 4
  · subst f
    simpa only [packet9RouteB_retainedCutLocal, dite_eq_left rfl, dite_true, cast_eq, inv_one,
      one_pow, one_mul, canonical_sign_sum] using
      packet9RouteB_exterior_quarticContact D 1 trim V β canonical 0
  · unfold packet9RouteB_retainedCutLocal nativePositionContactAmplitude
    rw [dite_eq_right hf]
    have hn : f ≠ nativePositionLocalWordLabels.degree 0 (.inr canonical) := hf
    dsimp only
    rw [dite_eq_right hn]

private theorem pairlessContactSum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (hm : ∀ (β : ReceiverLegs 4) a b, Integrable (fun x => ‖x a - x b‖)
      (U 4 0 β Fin.elim0).variation) :
    HasSum (fun q : {q : Σ r, FiniteWindowGroupedCutIndex r //
          ¬ 0 < (finiteWindowGroupedCut q.2.1 q.2.2).pairs} =>
        finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D g j) 1 j U
          (.inr canonical) q.val)
      (receiverLocalAction D U Fin.elim0 canonical 0) := by
  classical
  let Q := Σ r, FiniteWindowGroupedCutIndex r
  let K (q : Q) := finiteWindowGroupedCut q.2.1 q.2.2
  let A := {q : Q // (K q).degree = 4}
  let B := {q : Q // ¬ 0 < (K q).pairs}
  let φ : {q : A // ¬ 0 < (K q.val).pairs} → B :=
    fun q => ⟨q.val.val,q.property⟩
  have hφ : Function.Injective φ := by
    intro a b h
    exact Subtype.ext (Subtype.ext (congrArg (fun q : B => q.val) h))
  let C (q : B) := finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D g j) 1 j U
    (.inr canonical) q.val
  have hOff (q : B) (h : q ∉ range φ) : C q = 0 := by
    have hn : (K q.val).degree ≠ 4 := fun hd =>
      h ⟨⟨⟨q.val,hd⟩,q.property⟩,Subtype.ext rfl⟩
    unfold C finiteWindowGroupedPlaneOrdinaryContact nativePositionContactAmplitude
    exact dite_eq_right hn
  apply (Function.Injective.hasSum_iff hφ hOff).mp
  have hs := packet9RouteB_generatedPairlessLocal_hasSum D g j U
    (f := 4) (by decide) (by decide) canonical 0 (by simp) hm
  refine hs.congr_fun fun q => ?_
  have hSign : nativePositionQuarticContactSign canonical canonical = 1 := by
    rw [nativePositionQuarticContactSign_canonical]
    simpa only [mul_ite, mul_one, mul_zero] using canonical_sign_sum
  have h := packet9RouteB_ordinaryCutLocal_eq_quarticContact D g j U q.val.val
    q.val.property canonical 0
  rw [hSign, one_mul] at h
  exact h.symm

/-- The full grouped canonical quartic series equals the native undivided
contact. The pairless cut is compared by its conserved Taylor read and
the contracted cuts are regrouped at each arity. -/
theorem packet9RouteB_groupedQuartic_hasSum_nativeContact
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∃ θ > 0, ∃ Γ ≥ 1, ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g : ℝ) (j : ℕ) (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 →
      ∀ {I : Fin 2 → Type} [Countable (I 0)] (L : NativePositionWordLabels I)
        (Y : NativePositionWords L) (U : SelectedPlaneWords)
        (hd : ∀ t k, (L.directions 0 t k).length ≤ 2),
      let tag := nativePositionGroupedWordIndex L hd
      let x (q : SelectedScalarInputWord) (t : {t // tag t = q}) : VM q.1.val 0 :=
        cast (congrArg (fun q : SelectedScalarInputWord => VM q.1.val 0) t.property) (Y 0 t.val)
      let A (t : I 0) := nativePositionPlaneLabelMass κ ρ R (L.directions 0 t) (Y 0 t)
      (∀ t, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(Y 0 t).variation) < ⊤) →
      (∑' t, A t) < ⊤ → ENNReal.ofReal θ * (∑' t, A t) ≤ 1/2 →
      (∀ q, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x q t).variation) < ⊤) →
      (∀ q E, MeasurableSet E → HasSum (fun t => x q t E) (U q.1.val 0 q.2 Fin.elim0 E)) →
      (∀ (β : ReceiverLegs 4) a b, Integrable (fun x => ‖x a - x b‖) (U 4 0 β Fin.elim0).variation) →
      let C := finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D g j) 1 j U (.inr canonical)
      Summable C →
      HasSum C (nativePositionShellTaylorContacts L (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) 1 Y 0 (.inr canonical)) := by
  obtain ⟨κ₁,hκ₁,H⟩ := contractedRead_of_parentFibres P
  obtain ⟨θ,Γ,κ₂,hθ,hΓ,hκ₂,S⟩ := selectedPlaneContractedRead_summable_of_activity P
  refine ⟨min κ₁ κ₂,lt_min hκ₁ hκ₂,θ,hθ,Γ,hΓ,?_⟩
  intro i g j κ ρ hκ hk hρ D R hz I _ L Y U hd tag x A hY hA ha hMass hSet hm C hC
  let z := nativeStepRatio D g j
  let lab : NativePositionLocalLabel 0 := .inr canonical
  let G := nativePositionShellGeometryPAtRatio D j z
  let K (r : ℕ) (t : Fin (r+1) → I 0) := {K : NativePositionRetainedSubset
    (fun k => L.degree 0 (t k)) (fun k => L.colors 0 (t k)) // 0 < K.pairs}
  let Q := Σ r, FiniteWindowGroupedCutIndex r
  let B (r : ℕ) := Σ p : Fin (r+1) → SelectedScalarInputWord, ContractedCut p
  let pos : Set Q := {q | 0 < (finiteWindowGroupedCut q.2.1 q.2.2).pairs}
  let e : pos ≃ Σ r, B r :=
    { toFun := fun q => ⟨q.val.1,q.val.2.1,⟨q.val.2.2,q.property⟩⟩
      invFun := fun q => ⟨⟨q.1,q.2.1,q.2.2.val⟩,q.2.2.property⟩
      left_inv := by rintro ⟨⟨r,p,b⟩,hb⟩; rfl
      right_inv := by rintro ⟨r,p,b⟩; rfl }
  have hCarry := packet9RouteB_nativeCarryLocal_hasSum L Y hd D U
    (f := 4) (by decide) (by decide) canonical 0 R κ (by dsimp [R]; positivity) hκ hMass hSet
  have hCarry' : HasSum (fun t : I 0 => nativePositionContactAmplitude (nativePositionCarryTrim L t)
      nativePositionTrimGeometryP (L.colors 0 t) 1 (Y 0 t) lab)
      (receiverLocalAction D U Fin.elim0 canonical 0) :=
    hCarry.congr_fun (fun t => (carry_local_eq_contact D (tag t).2
      (L.directions 0 t) (Y 0 t) (nativePositionCarryTrim L t)).symm)
  have hPairless : HasSum (fun q : ↑(posᶜ) => C q.val)
      (receiverLocalAction D U Fin.elim0 canonical 0) := pairlessContactSum D g j U hm
  have hPositive : (∑' q : pos, C q.val) =
      ∑' r : ℕ, ∑' t : Fin (r+1) → I 0, ∑' k : K r t,
        nativePositionPlaneOrdinaryCutContact L G lab Y t k.val := by
    let F (q : Σ r, B r) := C (e.symm q).val
    have hF : Summable F := (hC.comp_injective Subtype.val_injective).comp_injective e.symm.injective
    rw [← e.symm.tsum_eq (fun q : pos => C q.val)]
    change ∑' q, F q = _
    rw [hF.tsum_sigma]
    refine tsum_congr fun r => ?_
    rw [(hF.sigma_factor r).tsum_sigma]
    exact H i g j z κ hκ (hk.trans (min_le_left ..)) hz hz L Y U hd r lab (Or.inl rfl) hMass hSet (S i g j z hz hz κ ρ hκ (hk.trans (min_le_right ..)) hρ L Y
        hd hY hA ha lab (Or.inl rfl) r)
  have hG : G = nativePositionShellGeometryP D g j := rfl
  convert hC.hasSum using 1
  rw [← hC.tsum_subtype_add_tsum_subtype_compl pos, hPositive, hPairless.tsum_eq,
    ← hCarry'.tsum_eq, add_comm, hG]
  exact nativePositionPlaneOrdinaryShellContact_eq_cutSeries L _ lab Y _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
