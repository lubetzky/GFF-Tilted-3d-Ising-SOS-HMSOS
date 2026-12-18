-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryLegShapePermute
public import TiltedIsing.Impl.Reference.PlaneInputPhase
public import TiltedIsing.Impl.RG.DiracParityIncidenceBridge
import TiltedIsing.Impl.RG.JetKernelTreeOccurrenceReindex
import TiltedIsing.Impl.Reference.PlaneWordSign
import all TiltedIsing.Impl.RG.RouteBReferenceOccurrenceFourier

/-! # Signs, momenta and lines under local field permutations of a shape with retained legs

The analogues for `t` retained legs of `routeB_scalarAllocation_permutedWickSign`,
`routeB_scalarAllocation_permutedMomentum`, `routeB_scalarAllocation_permutedLine` and
`routeB_scalarAllocation_permutedGraph`. -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Sorting changes the occurrence sign and the matching sign by reciprocal
factors. Their product transports with the product of the local field signs. -/
theorem routeB_legAllocation_permutedWickSign
    {ℓ m : ℕ} {out : Fin ℓ → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (π : ∀ v, Equiv.Perm (Fin (s.fields v))) (σ : Equiv.Perm (Fin s.q)) :
    let t := s.permuteLegFields π
    let τ := routeBLegMatchingPermEquiv s π σ
    (selectedPlaneOccurrenceFamily t).wickSign * (τ.sign : ℂ) =
      (∏ v, ((π v).sign : ℂ)) * ((selectedPlaneOccurrenceFamily s).wickSign * (σ.sign : ℂ)) := by
  classical
  intro t τ
  let e := (slotEnum s.q ℓ).symm.trans (s.pick.trans (jetKernelOneStepInputEnum s.fields))
  let π' := Equiv.Perm.sigmaCongrRight π
  let p := (jetKernelOneStepInputEnum s.fields).permCongr π'
  let b := (s.legFieldCutSorts π).1
  let w := (s.legFieldCutSorts π).2
  let sort := slotPerm b w (1 : Equiv.Perm (Fin ℓ))
  let E := sort.trans (e.symm.permCongr p)
  have hEnum : E.trans e =
      (slotEnum s.q ℓ).symm.trans (t.pick.trans (jetKernelOneStepInputEnum s.fields)) := by
    apply Equiv.ext
    intro i
    obtain ⟨k, rfl⟩ := (slotEnum s.q ℓ).surjective i
    change e (e.symm (p (e (sort (slotEnum s.q ℓ k))))) = _
    rw [Equiv.apply_symm_apply]
    simp only [e, p, sort, π', Equiv.trans_apply, slotPerm_slotEnum, Equiv.symm_apply_apply,
      Equiv.permCongr_apply]
    change _ = (jetKernelOneStepInputEnum s.fields) (t.pick ((slotEnum s.q ℓ).symm (slotEnum s.q ℓ k)))
    rw [Equiv.symm_apply_apply]
    rfl
  let A := selectedPlaneOccurrenceFamily s
  have hA : selectedPlaneOccurrenceFamily t = firstTreeOccurrenceRelabel A E := by
    change firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily s.fields)
      ((slotEnum s.q ℓ).symm.trans (t.pick.trans (jetKernelOneStepInputEnum s.fields))) = _
    rw [← hEnum]
    cases h : jetKernelOneStepInputFamily s.fields
    simp only [A, selectedPlaneOccurrenceFamily, firstTreeOccurrenceRelabel, h, e,
      List.map_map, Function.comp_def, Equiv.symm_trans, Equiv.trans_apply]
    rfl
  have hSign : (Equiv.Perm.sign E) = ((∏ v, (π v).sign) * (b.sign * w.sign)) := by
    change Equiv.Perm.sign ((e.symm.permCongr p) * sort) = _
    rw [map_mul, Equiv.Perm.sign_permCongr, sign_slotPerm, Equiv.Perm.sign_one, mul_one]
    rw [Equiv.Perm.sign_permCongr]
    have hLocalSign : Equiv.Perm.sign π' = ∏ v, (π v).sign := by
      convert sign_sigmaCongrRight π <;> apply Subsingleton.elim
    rw [hLocalSign]
  have hτ : τ.sign = (b.sign * w.sign)⁻¹ * σ.sign := by
    change Equiv.Perm.sign (b.symm * σ * w) = _
    have hInv (p : Equiv.Perm (Fin s.q)) : p.sign⁻¹ = p.sign :=
      (map_inv Equiv.Perm.sign p).symm.trans (Equiv.Perm.sign_inv p)
    rw [map_mul, map_mul, Equiv.Perm.sign_symm, mul_inv_rev, hInv, hInv]
    ac_rfl
  have hCoeff : ((Equiv.Perm.sign E) : ℂ) * (τ.sign : ℂ) =
      (∏ v, ((π v).sign : ℂ)) * (σ.sign : ℂ) := by
    have h : (Equiv.Perm.sign E) * τ.sign = (∏ v, (π v).sign) * σ.sign := by
      rw [hSign, hτ]
      group
    simpa only [Units.val_mul, Int.cast_mul, Units.coe_prod, Int.cast_prod] using
      congrArg (fun u : ℤˣ => (u : ℂ)) h
  have hWick :
      (selectedPlaneOccurrenceFamily t).wickSign =
        ((Equiv.Perm.sign E) : ℂ) * A.wickSign :=
    (congrArg (fun F : GaussianOccurrenceFamily (Fin (s.r+1)) (s.q+s.q+ℓ) => F.wickSign) hA).trans
      (jetKernelTree_wickSign_relabel (n := ℓ) A E)
  calc
    _ = (((Equiv.Perm.sign E) : ℂ) * A.wickSign) * (τ.sign : ℂ) :=
      congrArg (fun z : ℂ => z * (τ.sign : ℂ)) hWick
    _ = (((Equiv.Perm.sign E) : ℂ) * (τ.sign : ℂ)) * A.wickSign := by ring
    _ = _ := by rw [hCoeff]; ring

/-- A field permutation moves the two endpoints of each Wick line and their
momenta together. The ordered source momenta stay in their original slots. -/
theorem routeB_legAllocation_permutedMomentum
    {ℓ m : ℕ} {out : Fin ℓ → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (π : ∀ v, Equiv.Perm (Fin (s.fields v))) (σ : Equiv.Perm (Fin s.q))
    (p : Fin s.q → ReferenceSamplingPlane) (κ : Fin ℓ ⊕ Fin m → ReferenceSamplingPlane)
    (v : Fin (s.r+1)) :
    let t := s.permuteLegFields π
    let e := (s.legFieldCutSorts π).2.symm
    let τ := routeBLegMatchingPermEquiv s π σ
    planeLegMomentum t.pick t.sourceSlots τ (p ∘ e.symm) κ v ∘ Sum.map (π v) id =
      planeLegMomentum s.pick s.sourceSlots σ p κ v := by
  intro t e τ
  funext x
  rcases x with l | l
  · let i := s.pick.symm ⟨v, l⟩
    have hOld : s.pick i = ⟨v, l⟩ := s.pick.apply_symm_apply _
    cases hi : i with
    | inl b =>
      let k := σ.symm b
      have hBlack := (routeB_legMatchingPermEquiv_slots s π σ k).2
      change t.pick (.inl (τ (e k))) =
        Equiv.sigmaCongrRight π (s.pick (.inl (σ k))) at hBlack
      rw [show σ k = b from σ.apply_symm_apply _, ← hi, hOld] at hBlack
      have hNew : t.pick.symm ⟨v, π v l⟩ = .inl (τ (e k)) :=
        (t.pick.symm_apply_eq).mpr hBlack.symm
      change Sum.elim _ _ (t.pick.symm ⟨v, π v l⟩) = Sum.elim _ _ i
      rw [hNew, hi]
      change p (e.symm (τ.symm (τ (e k)))) = p k
      exact (congrArg (fun i : Fin t.q => p (e.symm i)) (τ.symm_apply_apply (e k))).trans
        (congrArg p (e.symm_apply_apply k))
    | inr w =>
      rcases w with k | k
      · have hWhite := (routeB_legMatchingPermEquiv_slots s π σ k).1
        change t.pick (.inr (.inl (e k))) =
          Equiv.sigmaCongrRight π (s.pick (.inr (.inl k))) at hWhite
        rw [← hi, hOld] at hWhite
        have hNew : t.pick.symm ⟨v, π v l⟩ = .inr (.inl (e k)) :=
          (t.pick.symm_apply_eq).mpr hWhite.symm
        change Sum.elim _ _ (t.pick.symm ⟨v, π v l⟩) = Sum.elim _ _ i
        rw [hNew, hi]
        change -p (e.symm (e k)) = -p k
        rw [e.symm_apply_apply]
      · have hRet : t.pick (.inr (.inr k)) =
            Equiv.sigmaCongrRight π (s.pick (.inr (.inr k))) := rfl
        rw [← hi, hOld] at hRet
        have hNew : t.pick.symm ⟨v, π v l⟩ = .inr (.inr k) :=
          (t.pick.symm_apply_eq).mpr hRet.symm
        change Sum.elim _ _ (t.pick.symm ⟨v, π v l⟩) = Sum.elim _ _ i
        rw [hNew, hi]
        rfl
  · rfl

/-- Each transported line has the same ordered endpoints and endpoint
chiralities. This also covers lines whose two endpoints are at one vertex. -/
theorem routeB_legAllocation_permutedLine
    {ℓ m : ℕ} {out : Fin ℓ → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (π : ∀ v, Equiv.Perm (Fin (s.fields v))) (σ : Equiv.Perm (Fin s.q)) (i : Fin s.q) :
    let t := s.permuteLegFields π
    let e := (s.legFieldCutSorts π).2.symm
    let τ := routeBLegMatchingPermEquiv s π σ
    let A := selectedPlaneOccurrenceFamily s
    let B := selectedPlaneOccurrenceFamily t
    B.blackVertex (τ (e i)) = A.blackVertex (σ i) ∧
      B.whiteVertex (e i) = A.whiteVertex i ∧
      selectedPlaneBlackColour t (τ (e i)) = selectedPlaneBlackColour s (σ i) ∧
      selectedPlaneWhiteColour t (e i) = selectedPlaneWhiteColour s i := by
  intro t e τ A B
  obtain ⟨hw, hb⟩ := routeB_legMatchingPermEquiv_slots s π σ i
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((packet9_occurrence_vertices t).1 _).trans
      ((congrArg Sigma.fst hb).trans ((packet9_occurrence_vertices s).1 _).symm)
  · exact ((packet9_occurrence_vertices t).2 _).trans
      ((congrArg Sigma.fst hw).trans ((packet9_occurrence_vertices s).2 _).symm)
  · change (t.legs (t.pick (.inl (τ (e i)))).1 (t.pick (.inl (τ (e i)))).2).1.1 = _
    rw [hb]
    change (s.legs (s.pick (.inl (σ i))).1
      ((π _).symm (π _ (s.pick (.inl (σ i))).2))).1.1 = _
    rw [Equiv.symm_apply_apply]
    rfl
  · change (t.legs (t.pick (.inr (.inl (e i)))).1 (t.pick (.inr (.inl (e i)))).2).1.1 = _
    rw [hw]
    change (s.legs (s.pick (.inr (.inl i))).1
      ((π _).symm (π _ (s.pick (.inr (.inl i))).2))).1.1 = _
    rw [Equiv.symm_apply_apply]
    rfl

/-- Relabelling local fields preserves the connected Wick graph, even if the
canonical routing chooses a different spanning tree of that graph. -/
theorem routeB_legAllocation_permutedGraph
    {ℓ m : ℕ} {out : Fin ℓ → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (π : ∀ v, Equiv.Perm (Fin (s.fields v))) (σ : Equiv.Perm (Fin s.q)) :
    let t := s.permuteLegFields π
    let τ := routeBLegMatchingPermEquiv s π σ
    let A := selectedPlaneOccurrenceFamily s
    let B := selectedPlaneOccurrenceFamily t
    diracWickContractionGraph B.blackVertex B.whiteVertex τ =
      diracWickContractionGraph A.blackVertex A.whiteVertex σ := by
  classical
  intro t τ A B
  let e := (s.legFieldCutSorts π).2.symm
  have h (i : Fin s.q) : B.blackVertex (τ (e i)) = A.blackVertex (σ i) ∧
      B.whiteVertex (e i) = A.whiteVertex i :=
    ⟨(routeB_legAllocation_permutedLine s π σ i).1,
      (routeB_legAllocation_permutedLine s π σ i).2.1⟩
  ext v w
  change (v ≠ w ∧ ∃ i, (B.blackVertex (τ i) = v ∧ B.whiteVertex i = w) ∨
      (B.blackVertex (τ i) = w ∧ B.whiteVertex i = v)) ↔
    (v ≠ w ∧ ∃ i, (A.blackVertex (σ i) = v ∧ A.whiteVertex i = w) ∨
      (A.blackVertex (σ i) = w ∧ A.whiteVertex i = v))
  constructor
  · rintro ⟨hne, i, hi⟩
    obtain ⟨l, rfl⟩ := e.surjective i
    exact ⟨hne, l, hi.imp
      (fun hh => ⟨(h l).1.symm.trans hh.1, (h l).2.symm.trans hh.2⟩)
      (fun hh => ⟨(h l).1.symm.trans hh.1, (h l).2.symm.trans hh.2⟩)⟩
  · rintro ⟨hne, i, hi⟩
    exact ⟨hne, e i, hi.imp
      (fun hh => ⟨(h i).1.trans hh.1, (h i).2.trans hh.2⟩)
      (fun hh => ⟨(h i).1.trans hh.1, (h i).2.trans hh.2⟩)⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
