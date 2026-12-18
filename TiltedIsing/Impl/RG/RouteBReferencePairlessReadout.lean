-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePairlessShape
public import TiltedIsing.Impl.RG.RouteBReferenceOccurrenceFourier
import TiltedIsing.Impl.RG.RouteBReferenceVacuumDatum
import all TiltedIsing.Impl.RG.RouteBReferenceSeedProjection
import Mathlib.Tactic

/-! # Conserved all-source carry on the actual plane shape fibre -/

public section

open Classical MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract

private theorem pairlessPlaneShape_wickSign
    {f m : ℕ} (β : ReceiverLegs f) (he : Even f) (hf : 0 < f)
    (π : Equiv.Perm (Fin f)) :
    (selectedPlaneOccurrenceFamily (routeB_pairlessPlaneShape (m := m) β he hf π)).wickSign =
      (π.sign : ℂ) := by
  let d := routeB_pairlessPlaneShape (m := m) β he hf π
  let A := selectedPlaneOccurrenceFamily d
  let P := gaussianOccurrencePermutation _ A.partition
  let hn : d.q+d.q+f = f := Nat.zero_add f
  let e := finCongr hn
  have hw : List.ofFn P = List.ofFn (fun k : Fin f => e.symm (π.symm k)) := by
    rw [gaussianOccurrencePermutation_ofFn,
      show (Finset.univ : Finset (Fin 1)).sort (· ≤ ·) = [0] by rw [Fin.sort_univ]; rfl]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      A, routeBSelectedPlaneFamily_words]
    congr 1
    funext k
    change slotEnum 0 f (d.pick.symm ⟨0,k⟩) = e.symm (π.symm k)
    have hk : d.pick.symm ⟨0,k⟩ = .inr (.inr (π.symm k)) := by
      apply d.pick.injective
      simp [d, routeB_pairlessPlaneShape, routeB_pairlessSlots, routeB_unarySlots]
    rw [hk, slotEnum_inr_inr]
    apply Fin.ext
    simp [e]
  have hP : P = e.symm.permCongr π.symm := by
    have hFun : (P : Fin (d.q+d.q+f) → Fin (d.q+d.q+f)) =
        (e.symm.permCongr π.symm : Fin (d.q+d.q+f) → Fin (d.q+d.q+f)) := by
      apply List.ofFn_injective
      rw [hw, List.ofFn_congr hn.symm]
      rfl
    exact Equiv.ext (congrFun hFun)
  change (P.sign : ℂ) * TiltedIsing.Impl.Grassmann.pairNormalization 0 = _
  rw [hP, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_symm]
  simp [TiltedIsing.Impl.Grassmann.pairNormalization]

private theorem pairlessPlaneShape_routed
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {f m : ℕ} (β : ReceiverLegs f)
    (he : Even f) (hf : 0 < f) (π : Equiv.Perm (Fin f)) (B : SelectedPlaneWords)
    (col : Fin m → Fin 3) (κ : Slots f m → Plane) :
    let d := routeB_pairlessPlaneShape (m := m) β he hf π
    let A := selectedPlaneOccurrenceFamily d
    let dirs v l := selectedPlaneDirections (d.legs v l)
    let V := selectedPlaneVertexInput d B col
    (∏ l, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
      (κ (.inl l)) (selectedPlaneDirections (β l))) *
      (selectedPlaneOccurrenceFactor d * (A.wickSign *
        ∑ σ, planeRoutedReadoutTerm D g j A d.pick 0
          (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d) dirs d.sourceSlots V κ σ)) =
    (f.factorial : ℂ)⁻¹ * (π.sign : ℂ) *
      receiverLeaf D (B f m (β ∘ π.symm) col) (selectedPlaneDirections ∘ β ∘ π.symm)
        (κ ∘ Equiv.sumCongr π.symm (Equiv.refl (Fin m))) := by
  intro d A dirs V
  have hconn (σ : Equiv.Perm (Fin 0)) :
      (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ := by
    ext a b
    have h : a = b := (Fin.eq_zero a).trans (Fin.eq_zero b).symm
    exact ⟨fun _ => trivial, fun _ => h ▸
      (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid.refl a⟩
  have hEig (σ : Equiv.Perm (Fin 0)) : σ = 1 := Subsingleton.elim _ _
  have hMom (σ : Equiv.Perm (Fin 0)) (mm : Fin 0 → ReferenceSamplingPlane) :
      planeLegMomentum d.pick d.sourceSlots σ mm κ 0 =
        κ ∘ Equiv.sumCongr π.symm (Equiv.refl (Fin m)) := by
    funext l
    rcases l with l | l
    · change Fin f at l
      have hl : d.pick.symm ⟨0,l⟩ = .inr (.inr (π.symm l)) := by
        apply d.pick.injective
        rw [Equiv.apply_symm_apply]
        change (⟨0,l⟩ : Σ _ : Fin 1, Fin f) = ⟨0,π (π.symm l)⟩
        exact congrArg (fun a : Fin f => (⟨0,a⟩ : Σ _ : Fin 1, Fin f)) (π.apply_symm_apply l).symm
      rw [planeLegMomentum, hl] <;> rfl
    · change Fin m at l
      have hl (a : Fin m) : d.sourceSlots a = ⟨0,l⟩ ↔ a = l := by
        change (⟨0,a⟩ : Σ _ : Fin 1, Fin m) = ⟨0,l⟩ ↔ a = l
        exact ⟨congrArg (fun x : Σ _ : Fin 1, Fin m => x.2), fun h => h ▸ rfl⟩
      change (∑ a, if d.sourceSlots a = ⟨0,l⟩ then κ (.inr a) else 0) = κ (.inr l)
      rw [Finset.sum_congr rfl (fun a _ => if_congr (hl a) rfl rfl), Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ l)] <;> rfl
  have hRead (σ : Equiv.Perm (Fin 0)) :
      planeRoutedReadoutTerm D g j A d.pick 0 (selectedPlaneBlackColour d)
        (selectedPlaneWhiteColour d) dirs d.sourceSlots V κ σ =
      planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D)
        (V 0) (κ ∘ Equiv.sumCongr π.symm (Equiv.refl (Fin m))) := by
    unfold planeRoutedReadoutTerm
    have hGood : ∀ i : Fin d.q, selectedPlaneBlackColour d (σ i) = selectedPlaneWhiteColour d i := by
      intro i
      change Fin 0 at i
      exact i.elim0
    rw [dite_eq_left (hconn σ), dite_eq_left hGood]
    have hEmpty : IsEmpty {e : Fin 0 // e ∉ Set.range
        (diracWickConnectedIncidence 0 A.blackVertex A.whiteVertex σ (hconn σ)).parentLine} :=
      ⟨fun i => i.val.elim0⟩
    letI := hEmpty
    have hRoot : IsEmpty {v : Fin 1 // v ≠ (0 : Fin 1)} :=
      ⟨fun i => i.property (Fin.eq_zero i.val)⟩
    letI := hRoot
    have hσ : σ.sign = 1 := by rw [hEig σ, Equiv.Perm.sign_one]
    simp only [hσ, Units.val_one, Int.cast_one, Fintype.card_eq_zero, pow_zero, one_mul,
      Finset.univ_eq_empty, Finset.prod_empty]
    let G := diracWickConnectedIncidence 0 A.blackVertex A.whiteVertex σ (hconn σ)
    let W (k : {e : Fin 0 // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane)
        (v : Fin 1) := planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (V v)
      (planeLegMomentum d.pick d.sourceSlots σ
        (G.routeMomenta (retainedCharge (retainedVertex d.pick d.sourceSlots) κ) k) κ v)
    change (∫ k, ∏ v, W k v ∂Measure.pi (fun _ => volume)) = _
    have hW k : (∏ v, W k v) = planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D)
        (V 0) (κ ∘ Equiv.sumCongr π.symm (Equiv.refl (Fin m))) := by
      rw [Fin.prod_univ_one]
      unfold W
      rw [hMom]
    simp only [hW, integral_const, measureReal_def, Measure.pi_univ, Finset.univ_eq_empty,
      Finset.prod_empty, ENNReal.toReal_one, one_smul]
  have hFactor : selectedPlaneOccurrenceFactor d = (f.factorial : ℂ)⁻¹ := by
    simp [d, selectedPlaneOccurrenceFactor, routeB_pairlessPlaneShape]
  have hSign : A.wickSign = (π.sign : ℂ) := pairlessPlaneShape_wickSign β he hf π
  have hSum (z : ℂ) : (∑ _ : Equiv.Perm (Fin 0), z) = z := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Nat.factorial_zero, one_nsmul]
  have hr : (∑ σ : Equiv.Perm (Fin d.q),
      planeRoutedReadoutTerm D g j A d.pick 0 (selectedPlaneBlackColour d)
        (selectedPlaneWhiteColour d) dirs d.sourceSlots V κ σ) =
      planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D)
        (V 0) (κ ∘ Equiv.sumCongr π.symm (Equiv.refl (Fin m))) :=
    (Finset.sum_congr rfl (fun σ _ => hRead σ)).trans (hSum _)
  rw [hr,hSign,hFactor]
  simp only [receiverLeaf, planeLeafSymbolTerm]
  have hD := Equiv.prod_comp π.symm (fun l =>
    planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
      (κ (.inl l)) (selectedPlaneDirections (β l)))
  change
    (∏ l, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
        (κ (.inl l)) (selectedPlaneDirections (β l))) * _ =
      _ * ((∏ l, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
        (κ (.inl (π.symm l))) (selectedPlaneDirections (β (π.symm l)))) * _)
  rw [hD]
  have hV : V 0 = B f m (β ∘ π.symm) col := rfl
  rw [hV]
  ac_rfl

/-- Summed over the retained jets and the actual pairless shapes, the plane carry
has the normalized signed receiver of the sole incoming word. -/
theorem routeB_pairlessPlaneCarry_hasSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {f m : ℕ}
    (he : Even f) (hf : 0 < f) (γ : Fin f → Bool × Bool) (B : SelectedPlaneWords)
    (col : Fin m → Fin 3) (κ : Slots f m → Plane) :
    let β (δ : Fin f → JetMultiIndex) : ReceiverLegs f := fun l => (γ l, δ l)
    let I := Σ δ : Fin f → JetMultiIndex,
      {a : SelectedPlaneShape (m := m) (β δ) // a.q = 0 ∧ a.r = 0}
    HasSum (fun x : I =>
      let d := x.2.val
      let A := selectedPlaneOccurrenceFamily d
      (∏ l, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
        (κ (.inl l)) (selectedPlaneDirections (β x.1 l))) *
      (selectedPlaneOccurrenceFactor d * (A.wickSign *
        ∑ σ, planeRoutedReadoutTerm D g j A d.pick 0
          (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
          (fun v l => selectedPlaneDirections (d.legs v l)) d.sourceSlots
          (selectedPlaneVertexInput d B col) κ σ)))
      ((f.factorial : ℂ)⁻¹ * receiverAction D B col γ κ) := by
  intro β I
  let E : (Fin f → JetMultiIndex) × Equiv.Perm (Fin f) ≃ I :=
    (Equiv.sigmaEquivProd _ _).symm.trans
      (Equiv.sigmaCongrRight fun δ => routeB_pairlessPlaneShapeEquiv (β δ) he hf)
  let row (δ : Fin f → JetMultiIndex) (π : Equiv.Perm (Fin f)) : ℂ :=
    receiverLeaf D (B f m (β δ ∘ π) col) (selectedPlaneDirections ∘ β δ ∘ π)
      (κ ∘ Equiv.sumCongr π (Equiv.refl (Fin m)))
  refine E.hasSum_iff.mp ?_
  let R (x : (Fin f → JetMultiIndex) × Equiv.Perm (Fin f)) := (x.2.sign : ℂ) * row x.1 x.2.symm
  have hValue : ((f.factorial : ℂ)⁻¹ * ∑ x, R x) =
      (f.factorial : ℂ)⁻¹ * receiverAction D B col γ κ := by
    rw [receiverAction, receiverAlt_selectedJets, Fintype.sum_prod_type,
      Finset.sum_comm]
    apply congrArg ((f.factorial : ℂ)⁻¹ * ·)
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin f))) _ _ fun π => ?_
    simp only [R, row, Equiv.inv_apply, Equiv.Perm.inv_def, Equiv.Perm.sign_symm, Finset.mul_sum]
    rfl
  rw [← hValue]
  refine ((hasSum_fintype R).mul_left ((f.factorial : ℂ)⁻¹)).congr_fun fun x => ?_
  have h := pairlessPlaneShape_routed D g j (β x.1) he hf x.2 B col κ
  exact h.trans (mul_assoc _ _ _)

/-- With no fast line, the connected plane readout vanishes unless the cut has one child. -/
theorem routeB_pairlessRouted_eq_zero_of_arity
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {f m : ℕ}
    {β : ReceiverLegs f} (s : SelectedPlaneShape (m := m) β) (hq : s.q = 0) (hr : s.r ≠ 0)
    (B : SelectedPlaneWords) (col : Fin m → Fin 3) (κ : Slots f m → Plane)
    (σ : Equiv.Perm (Fin s.q)) :
    planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily s) s.pick 0
      (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
      (fun v l => selectedPlaneDirections (s.legs v l)) s.sourceSlots
      (selectedPlaneVertexInput s B col) κ σ = 0 := by
  let A := selectedPlaneOccurrenceFamily s
  have hGraph : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid ≤ ⊥ := by
    refine (diracWickContractionGraph_partition _ _ _ _).mpr fun i => ?_
    have hz : s.q = 0 := hq
    exact (Fin.cast hz i).elim0
  have hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid ≠ ⊤ := by
    intro h
    rw [h] at hGraph
    let a : Fin (s.r+1) := ⟨1,by omega⟩
    have h0 : (0 : Fin (s.r+1)) = a :=
      hGraph (show (⊤ : Setoid (Fin (s.r+1))).r 0 a from trivial)
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h0)
  exact dite_eq_right hc

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
