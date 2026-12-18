-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceiverTrimPrice
public import TiltedIsing.Impl.RG.RouteBReferenceReceiverRows

/-! # Grouping the priced Taylor branches and prescribed contacts -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- At fixed field degree, the prepared price pays the grouped Taylor branches.
The prescribed contacts contribute their own mass at the receiving price. -/
theorem routeB_receiverSliceActivity_le_of_prepared_and_contacts
    (D : AdaptedInfraredCutoffData) (g κ a : ℝ) (c : Fin 3 → Bool → ℂ)
    (j f m : ℕ) (V : State) (he : Even f) (hf : 0 < f) (hm : m ≤ 2)
    (hκ : 0 < κ) (ha : 0 ≤ a) :
    let R := ((2 : ℝ)^j)⁻¹
    let k := Real.sqrt 2 * κ
    let Z := ReceiverLegs f × (Fin m → Fin 3)
    (∑' z : Z, boundedSourceInputActivity 2 κ a 1 j (receiverWords D g c j (V j)) ⟨f,m,z⟩) ≤
      128 * ENNReal.ofReal (nativePositionPlaneTrimConstant k) *
        (∑' z : Z, boundedSourceInputActivity 2 k (8*a) 1 j (prepared D g j (V j)) ⟨f,m,z⟩) +
      ∑' z : Z, boundedSourceInputActivity 2 κ a 1 j (receiverContact D g c j) ⟨f,m,z⟩ := by
  classical
  intro R k Z
  let U (z : Z) := prepared D g j (V j) f m z.1 z.2
  let trim (z : Z) := receiverTrim he hf hm z.1
  let F := NativePositionTrimFamilyLabel trim
  let I := ReceiverIndex he hf hm
  let p : I → SectorWord m := receiverAddress he hf hm
  let w : ∀ i : I, VM (p i).1 m := receiverEntry he hf hm D g c j (V j)
  let dirs : ∀ i : I, Fin (p i).1 → List (Fin 2) := fun i => selectedPlaneDirections ∘ i.1.1
  let T (l : F) := nativePositionPlaneLabelMass κ a R ((trim l.1).directions l.2)
    ((trim l.1).measure nativePositionTrimGeometryP (U l.1) l.2)
  let C (z : Z) := nativePositionPlaneLabelMass κ a R
    (selectedPlaneDirections ∘ z.1) (receiverContact D g c j f m z.1 z.2)
  let s (l : F) : Z := (receiverLabel he hf hm ⟨l.1.1,l.2⟩, l.1.2)
  let e : (Σ z : Z, {l : F // s l = z}) ≃ F := Equiv.sigmaFiberEquiv s
  let e' (z : Z) : {l : F // s l = z} ≃
      {u : ReceiverBranch he hf hm // receiverLabel he hf hm u = z.1} :=
    { toFun := fun l => ⟨⟨l.val.1.1,l.val.2⟩, congrArg Prod.fst l.property⟩
      invFun := fun u => ⟨⟨(u.val.1,z.2),u.val.2⟩, Prod.ext u.property rfl⟩
      left_inv := by
        rintro ⟨⟨⟨β,col⟩,b⟩,h⟩
        have hc : col = z.2 := congrArg Prod.snd h
        subst col
        rfl
      right_inv := fun _ => rfl }
  have hMass : nativeJetPlaneFamilyMass (fun i : I => (p i).1) κ a R R dirs w =
      (∑' l, T l) + ∑' z, C z := by
    unfold nativeJetPlaneFamilyMass
    change (∑' i : I, nativePositionPlaneLabelMass κ a R (dirs i) (w i)) = _
    rw [ENNReal.tsum_sigma']
    have ht : (∑' l, T l) = ∑' z : Z, ∑' l : {l : F // s l = z}, T l.val := by
      exact (e.tsum_eq T).symm.trans
        (ENNReal.tsum_sigma' (fun l : Σ z : Z, {l : F // s l = z} => T l.2.val))
    rw [ht, ← ENNReal.tsum_add]
    apply tsum_congr
    intro z
    rw [tsum_fintype, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    congr 1
    let mass (u : {u : ReceiverBranch he hf hm // receiverLabel he hf hm u = z.1}) :=
      nativePositionPlaneLabelMass κ a R (selectedPlaneDirections ∘ z.1)
        (receiverBranchRow he hf hm (prepared D g j (V j)) z.2 u.val)
    change (∑ u, mass u) = _
    rw [← tsum_fintype (L := .unconditional _) (f := mass)]
    refine ((e' z).tsum_eq mass).symm.trans (tsum_congr fun l => ?_)
    have hLab := congrArg Prod.fst l.property
    have hCol := congrArg Prod.snd l.property
    have hOrder : ordinaryJetOrder (selectedPlaneDirections ∘ z.1) =
        ordinaryJetOrder ((trim l.val.1).directions l.val.2) :=
      (congrArg (fun β => ordinaryJetOrder (selectedPlaneDirections ∘ β)) hLab.symm).trans
        (receiverLabel_order he hf hm ⟨l.val.1.1,l.val.2⟩)
    unfold mass T nativePositionPlaneLabelMass
    rw [hOrder]
    have hRow : receiverBranchRow he hf hm (prepared D g j (V j)) z.2 ((e' z) l).val =
        (trim l.val.1).measure nativePositionTrimGeometryP (U l.val.1) l.val.2 := by
      change (trim l.val.1).measure nativePositionTrimGeometryP
        (prepared D g j (V j) f m l.val.1.1 z.2) l.val.2 = _
      rw [← hCol]
    rw [hRow]
  have hGrouped := inputActivity_slice_le_of_grouped κ a j (receiverWords D g c j (V j))
    p w dirs (fun _ => rfl) he hf hm (receiverGrouped he hf hm D g c j (V j))
  have hTrim := routeB_receiverTrimBranchMass_le_of_prepared D g κ a j f m V he hf hm hκ ha
  let q := ENNReal.ofReal ((m.factorial : ℝ)⁻¹)
  have hAct (k a : ℝ) (B : SelectedPlaneWords) (z : Z) :
      boundedSourceInputActivity 2 k a 1 j B ⟨f,m,z⟩ =
        q * nativePositionPlaneLabelMass k a R (selectedPlaneDirections ∘ z.1) (B f m z.1 z.2) :=
    inputActivity_eq_labelMass k a j B z.1 z.2 he hf hm
  calc
    _ ≤ q * ((∑' l, T l) + ∑' z, C z) := hMass ▸ hGrouped
    _ ≤ _ := by
      simp_rw [hAct]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, mul_add]
      refine add_le_add ?_ le_rfl
      rw [← mul_left_comm q]
      exact mul_le_mul' le_rfl hTrim

/-- Marked contacts have finite total activity at each shell. The contact
vanishes outside the singleton sector, so the field-degree sum is finite. -/
theorem routeB_receiverMarkedContact_activity_lt_top
    (D : AdaptedInfraredCutoffData) (g κ a : ℝ) (c : Fin 3 → Bool → ℂ)
    (j m : ℕ) (hm : 0 < m) :
    (∑' f, ∑' z : ReceiverLegs f × (Fin m → Fin 3),
      boundedSourceInputActivity 2 κ a 1 j (receiverContact D g c j) ⟨f,m,z⟩) < ⊤ := by
  classical
  let F (f : ℕ) (z : ReceiverLegs f × (Fin m → Fin 3)) :=
    boundedSourceInputActivity 2 κ a 1 j (receiverContact D g c j) ⟨f,m,z⟩
  change (∑' f, ∑' z, F f z) < ⊤
  rw [tsum_eq_single 2]
  · rw [tsum_fintype]
    refine ENNReal.sum_lt_top.mpr fun z _ => ?_
    dsimp only [F, boundedSourceInputActivity]
    split_ifs
    · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      have hDirac : ∃ v : ℂ, receiverContact D g c j 2 m z.1 z.2 = VectorMeasure.dirac 0 v := by
        unfold receiverContact
        exact ⟨_, rfl⟩
      obtain ⟨v, hv⟩ := hDirac
      rw [hv, VectorMeasure.variation_dirac, lintegral_smul_measure, smul_eq_mul]
      let H (x : Pos 2 m) := referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x)
      have hH : Measurable H := (referencePlanar_steinerWeight_measurable _).comp
        (measurable_const_smul _)
      change ‖v‖ₑ * (∫⁻ x, H x ∂Measure.dirac 0) < ⊤
      rw [lintegral_dirac' _ hH]
      exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
    · simp
  · intro f hf
    refine (tsum_congr fun z => ?_).trans tsum_zero
    have hz : receiverContact D g c j f m z.1 z.2 = 0 := by
      unfold receiverContact
      split <;> first | omega | simp
    simp [F, boundedSourceInputActivity, hz]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
