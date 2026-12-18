-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceExactMatchingIntegral
public import TiltedIsing.Impl.RG.RouteBReferenceRelativeSourcePhase
public import TiltedIsing.Impl.RG.RouteBReferenceRelativeMatchingMass
public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickAliasConservation

/-! # The signed lattice scalar matching on its allocation fibre -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

private theorem scalarMatching_centerIntegral_of_exactSupport
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+0))
    (root : Fin r) (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (X : Fin r → Type*) [∀ i, Countable (X i)] (K : ∀ i, X i → ℂ)
    (hK : ∀ i, Summable (fun y => ‖K i y‖))
    (pos : ∀ v, X v → Fin (A.words v).length → ℤ × ℤ)
    (jet : ∀ v, X v → Fin (A.words v).length → JetMultiIndex)
    (owner : Fin m → Fin r) (η : Fin m → ReferenceSamplingPlane) (hη : ∑ l, η l = 0)
    (offset : (l : Fin m) → X (owner l) → Fin 2 → ℤ) :
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let labels := routedSlotLabels σ w (Fin.elim0 : Fin 0 → Fin 4)
    let angle := referenceWickAngularMomentum ∘ η
    let F := routeBMatchingIncomingSymbol A σ w Fin.elim0 Fin.elim0 X K pos jet owner angle offset
    (∀ i, (∑ l, referenceFlavorCharge (labels ((A.words i).get l))) = 0) →
    (∀ t v, (∀ e, criticalComplexShells D z true j (w e) (t e) ≠ 0) →
      let charge := (∑ l, infraredPhysicalMomenta D.shell.p (labels ∘ (A.words v).get)
        (routedSlotMomenta σ t Fin.elim0 ∘ (A.words v).get) l)
        + ∑ l, if owner l = v then angle l else 0
      InfraredReciprocalMomentum charge → F t v ≠ 0 → charge = 0) →
    (∑' y : (v : Fin r) → X v, ∑' x : {x : Fin r → (Fin 2 → ℤ) // x root = 0},
      let p l := pos (A.wordSlotsEquiv.symm l).1 (y _) (A.wordSlotsEquiv.symm l).2
      let β l := jet (A.wordSlotsEquiv.symm l).1 (y _) (A.wordSlotsEquiv.symm l).2
      let ξ : Fin (q+q) → JetLeg × (ℤ × ℤ) := Fin.append
        (fun e => ((jetBlackLabel (w (σ.symm e)), β (Fin.castAdd q e)),
          (x.val (A.blackVertex e) 0, x.val (A.blackVertex e) 1) + p (Fin.castAdd q e)))
        (fun e => ((jetWhiteLabel (w e), β (Fin.natAdd q e)),
          (x.val (A.whiteVertex e) 0, x.val (A.whiteVertex e) 1) + p (Fin.natAdd q e)))
      (∏ l, Complex.exp (referenceLatticeFourierPairing (η l) (x.val (owner l) + offset l (y _)))) *
        ((∏ v, K v (y v)) * gaussianMomentCoefficient (jetKernelOneStepCovariance
          (sourceRGShellPairing D (criticalComplexShells D z true j)).value ξ) σ)) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
          let t := referenceWickAngularMomentum ∘ G.routeMomenta
            (fun v => ∑ l, if owner l = v then η l else 0) k
          (∏ e, criticalComplexShells D z true j (w e) (t e)) * ∏ v, F t v := by
  intro G labels angle F hNeutral hExact
  have ha (v : Fin r) : A.wickCenterCharges σ D.shell.p w (Fin.elim0 : Fin 0 → Fin 4)
      (Fin.elim0 : Fin 0 → ℝ × ℝ) v = 0 := by
    have hv := referenceWordMomentum_eq_zero_of_flavorNeutral D.shell.p
      (fun l => (labels ((A.words v).get l), JetMultiIndex.zero)) (hNeutral v)
    simp only [GaussianOccurrenceFamily.wickCenterCharges, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    change referenceWickCenterMomentum
      (jetWordMomentum D.shell.p (fun l => (labels ((A.words v).get l), JetMultiIndex.zero))) = 0
    rw [hv, referenceWickCenterMomentum_zero]
  have hA : ∑ l, angle l = 0 := by
    change (∑ l, referenceWickAngularMomentumHom (η l)) = 0
    rw [← map_sum, hη, map_zero]
  have hTotal : (∑ l, infraredPhysicalMomenta D.shell.p (Fin.elim0 : Fin 0 → Fin 4)
      (Fin.elim0 : Fin 0 → ℝ × ℝ) l) + ∑ l, angle l = 0 := by simp [hA]
  have hRoute (v : Fin r) :
      referenceWickCenterMomentum (∑ l, if owner l = v then angle l else 0) =
        ∑ l, if owner l = v then η l else 0 := by
    rw [referenceWickCenterMomentum_sum]
    exact Finset.sum_congr rfl fun l _ => by
      split <;> simp [angle, referenceWickCenterMomentum_angular, referenceWickCenterMomentum_zero, *]
  have h := routeB_sourcedMatching_eq_exactIntegral_of_incomingSupport D z j hz A
    root σ w hc Fin.elim0 Fin.elim0 d hd X K hK pos jet owner angle offset
    (hTotal.symm ▸ (by exact ⟨0,0,by norm_num; rfl⟩ : InfraredReciprocalMomentum 0)) hExact
  have hA' : (∑ l, referenceWickAngularMomentum (η l)) = 0 := hA
  have hRoute' (v : Fin r) : referenceWickCenterMomentum
      (∑ l, if owner l = v then referenceWickAngularMomentum (η l) else 0) =
      ∑ l, if owner l = v then η l else 0 := hRoute v
  simpa only [ha, hTotal, ite_true, zero_add, hRoute', hA', map_zero, AddMonoidHom.zero_apply,
    Finset.sum_const_zero, Complex.exp_zero, jetSymbolPhase, Finset.univ_eq_empty, Finset.sum_empty,
    mul_zero, jetWordMultiplier, Finset.prod_empty, mul_one, one_mul, Function.comp_apply,
    referenceWickCenterMomentum_angular, angle, Fin.castAdd_zero, Fin.cast_eq_self] using h

/-- The lattice matching on the fixed colour and owner fibre has the
ordinary loop integral of its actual incoming words. Its source
profile characters are based at the first source and its child sums
are based at their first fields. -/
theorem packet9RouteB_scalarAllocationMatching_eq_integral_of_incomingSupport
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+0))
    (pivot : (i : Fin r) → Fin (A.words i).length) (owner : Fin (m+1) → Fin r)
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (col : Fin (m+1) → Fin 3) (U : SourceWord → Raw)
    (η : Fin (m+1) → ReferenceSamplingPlane) (hη : ∑ l, η l = 0) :
    let G := diracWickConnectedIncidence (owner 0) A.blackVertex A.whiteVertex σ hc
    let labels := routedSlotLabels σ w (Fin.elim0 : Fin 0 → Fin 4)
    let Child i := Item5ChildAllocation (L := JetLeg) A pivot owner i
    let K i (y : Child i) := U ((item5AllocationSlots owner i).map y.2) (A.words i).length
      (fun l => (y.1.val l).1) (fun l => (y.1.val l).2)
    let X i := {y : Child i // (∀ l, (y.1.val l).1.1 = labels ((A.words i).get l)) ∧
      ∀ l, (y.2 l).2 = col l.val}
    let g := sourceRGShellPairing D (criticalComplexShells D z true j)
    let angle := referenceWickAngularMomentum ∘ η
    let F := routeBMatchingIncomingSymbol A σ w Fin.elim0 Fin.elim0 X (fun i y => K i y.val)
      (fun _ y l => (y.val.1.val l).2) (fun _ y l => (y.val.1.val l).1.2)
      owner angle (fun l y => (finTwoArrowEquiv ℤ).symm (anchor (y.val.2 ⟨l,rfl⟩)))
    (∀ i, Summable (fun y => ‖K i y‖)) →
    (∀ a b : JetLeg, Summable (fun x : Pt => ‖g.value (a,x) (b,0)‖)) →
    (∀ i, (∑ l, referenceFlavorCharge (labels ((A.words i).get l))) = 0) →
    (∀ t v, (∀ e, criticalComplexShells D z true j (w e) (t e) ≠ 0) →
      let charge := (∑ l, infraredPhysicalMomenta D.shell.p (labels ∘ (A.words v).get)
        (routedSlotMomenta σ t Fin.elim0 ∘ (A.words v).get) l)
        + ∑ l, if owner l = v then angle l else 0
      InfraredReciprocalMomentum charge → F t v ≠ 0 → charge = 0) →
    (∑' y : ((i : Fin r) → X i) × {x : Fin r → Pt // x (owner 0) = 0},
      let child i := (y.1 i).val
      let place (l : Fin (q+q+0)) :=
        let s := (child (A.owner l)).1.val (A.wordSlot l)
        (s.1,s.2 + y.2.val (A.owner l))
      let e := ((item5PinnedBranchEquiv A pivot owner 0).symm (child,y.2)).2.val
      ((∏ i, K i (child i)) * gaussianMomentCoefficient (jetKernelOneStepCovariance g.value place) σ) *
        ∏ l, Complex.exp (referenceLatticeFourierPairing (η l)
          ((finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord (e l).1)))) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
          let t := referenceWickAngularMomentum ∘ G.routeMomenta
            (fun v => ∑ l, if owner l = v then η l else 0) k
          (∏ e, criticalComplexShells D z true j (w e) (t e)) * ∏ v, F t v := by
  intro G labels Child K X g angle F hK hLine hNeutral hExact
  let Y := (i : Fin r) → X i
  let C := {x : Fin r → Pt // x (owner 0) = 0}
  let E : C ≃ {x : Fin r → (Fin 2 → ℤ) // x (owner 0) = 0} :=
    (Equiv.arrowCongr (Equiv.refl (Fin r)) (finTwoArrowEquiv ℤ).symm).subtypeEquiv
      (fun x => by
        have hz : (finTwoArrowEquiv ℤ).symm (0 : Pt) = 0 := by
          funext i
          fin_cases i <;> rfl
        change x (owner 0) = 0 ↔ (finTwoArrowEquiv ℤ).symm (x (owner 0)) = 0
        rw [← hz, Equiv.apply_eq_iff_eq])
  let I := Y × C
  let rel (y : I) :=
    let child i := (y.1 i).val
    let place (l : Fin (q+q+0)) :=
      let s := (child (A.owner l)).1.val (A.wordSlot l)
      (s.1,s.2 + y.2.val (A.owner l))
    (∏ i, K i (child i)) * gaussianMomentCoefficient (jetKernelOneStepCovariance g.value place) σ
  let e (y : I) := ((item5PinnedBranchEquiv A pivot owner 0).symm
    ((fun i => (y.1 i).val),y.2)).2.val
  let phase (y : I) := ∏ l, Complex.exp (referenceLatticeFourierPairing (η l)
    ((finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord (e y l).1)))
  have hRel : Summable (fun y : I => ‖rel y‖) := by
    have h := packet9RouteB_relativeMatching_summable_of_childMass g U A pivot owner σ hc hLine hK
    let emb (y : I) : ((i : Fin r) → Child i) × C := (fun i => (y.1 i).val, y.2)
    have hEmb : Function.Injective emb := by
      intro x y he
      have hF : (emb x).1 = (emb y).1 := congrArg Prod.fst he
      have hC : (emb x).2 = (emb y).2 := congrArg Prod.snd he
      exact Prod.ext (funext fun i => Subtype.ext (congrFun hF i)) hC
    have hMass := h.comp_injective hEmb
    exact hMass
  have hTest : Summable (fun y : I => rel y * phase y) := by
    apply Summable.of_norm
    simpa only [norm_mul, phase, norm_prod, referenceLatticeFourierPairing_exp_norm,
      Finset.prod_const_one, mul_one] using hRel
  have hIntegral := scalarMatching_centerIntegral_of_exactSupport D z j hz A
    (owner 0) σ w hc d hd X (fun i y => K i y.val)
    (fun i => (hK i).comp_injective Subtype.val_injective)
    (fun _ y l => (y.val.1.val l).2) (fun _ y l => (y.val.1.val l).1.2)
    owner η hη (fun l y => (finTwoArrowEquiv ℤ).symm (anchor (y.val.2 ⟨l,rfl⟩))) hNeutral hExact
  change (∑' y : I, rel y * phase y) = _
  refine hTest.tsum_prod.trans (Eq.trans ?_ hIntegral)
  apply tsum_congr
  intro y
  rw [← E.tsum_eq]
  apply tsum_congr
  intro x
  have hSlot (l : Fin (q+q+0)) :
      A.wordSlotsEquiv.symm l = ⟨A.owner l, A.wordSlot l⟩ := by
    apply A.wordSlotsEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact (A.get_wordSlot l).symm
  have hLabel (l : Fin (q+q+0)) : (((y (A.owner l)).val.1.val (A.wordSlot l)).1.1) = labels l := by
    rw [(y (A.owner l)).property.1, A.get_wordSlot]
  rw [show phase (y,x) = _ from packet9RouteB_relativeSourcePhase_eq_centerOffsets
    A pivot owner (fun i => (y i).val) x η hη]
  simp only [rel, item5BranchSourceOffsets]
  have hVec (l : Fin (m+1)) :
      (finTwoArrowEquiv ℤ).symm (x.val (owner l)) = (E x).val (owner l) := rfl
  simp_rw [hVec]
  conv_rhs => rw [mul_comm]
  congr 4
  funext l
  refine Fin.addCases ?_ (fun i => i.elim0) l
  intro k
  have hCoord (v : Fin r) : ((E x).val v 0, (E x).val v 1) = x.val v := rfl
  refine Fin.addCases ?_ ?_ k
  · intro i
    simp only [Fin.castAdd_zero, Fin.cast_eq_self, Fin.append_left, hCoord]
    rw [hSlot (Fin.castAdd q i)]
    apply Prod.ext
    · apply Prod.ext
      · refine (hLabel (Fin.castAdd q i)).trans ?_
        change routedSlotLabels σ w (Fin.elim0 : Fin 0 → Fin 4)
          (Fin.castAdd 0 (Fin.castAdd q i)) = _
        simp only [routedSlotLabels, Fin.append_left]
      · rfl
    · exact add_comm _ _
  · intro i
    simp only [Fin.castAdd_zero, Fin.cast_eq_self, Fin.append_right, hCoord]
    rw [hSlot (Fin.natAdd q i)]
    apply Prod.ext
    · apply Prod.ext
      · refine (hLabel (Fin.natAdd q i)).trans ?_
        change routedSlotLabels σ w (Fin.elim0 : Fin 0 → Fin 4)
          (Fin.castAdd 0 (Fin.natAdd q i)) = _
        simp only [routedSlotLabels, Fin.append_left, Fin.append_right]
      · rfl
    · exact add_comm _ _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
