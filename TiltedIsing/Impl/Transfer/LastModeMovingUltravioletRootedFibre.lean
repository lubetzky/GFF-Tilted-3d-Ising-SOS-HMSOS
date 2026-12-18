-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedLift
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarDensity
import all TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
import all TiltedIsing.Impl.RG.TorusFirstStepImagePatternFibre
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedLift

/-! # Parameterizing the regular planar vacuum fibre by its actual lifts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- Independent period lifts and independent thin/fat labels parameterize
the embedded planar fibre of a regular torus tuple. The same chosen
root input as in the contraction estimate can index this signed fibre
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_regularFibre_equiv
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ A.tori) {m : ℕ} (p : Fin (m + 1) → RGPlanarPattern)
    (hsmall : ∀ v, (rgPlanarPatternSize (p v) : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ))
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v) : Set HexVertex))
    (root : Fin (m + 1)) (x : HexCoord) :
    let Γ := rgPeriodLattice T.basis
    let q := QuotientAddGroup.mk' Γ
    let cells := (rgPlanarPatternSupportFinset (p root)).image Prod.fst
    q x ∈ cells.image q →
    let P v := torusFirstTrees_projectPlanarPattern T (p v) (hi v)
    let Shift := {Z : Fin (m + 1) → Γ // x ∈ cells.image (fun v => v + (Z root).val)}
    let lifted (Z : Fin (m + 1) → Γ) :=
      witnessFirstStepPlanarVacuumCells ⟨m, fun i => firstBulkInputTranslation (Z i).val (p i, false)⟩
    let EmbeddedShift := {Z : Shift // Set.InjOn q (lifted Z.val : Set HexCoord)}
    let Label := Fin (m + 1) → Bool
    let Fibre := (v : Fin (m + 1)) → {z : FirstTreeCanonicalInput //
      torusFirstStepCanonicalInputProjection T z = some (Sum.inl (P v))}
    let V (g : Fibre) := witnessFirstStepPlanarVacuumCells ⟨m, fun i => (g i).val⟩
    ∃ e : EmbeddedShift × Label ≃ {g : Fibre // x ∈ V g ∧ Set.InjOn q (V g : Set HexCoord)},
      ∀ u v, ((e u).val v).val = firstBulkInputTranslation (u.1.val.val v).val (p v, u.2 v) := by
  intro Γ q cells hx P Shift lifted EmbeddedShift Label Fibre V
  have hp (v) : torusFirstStepPlanarPatternProjection T (p v) = some (P v) :=
    (torusFirstStepPlanarPatternProjection_eq_some_iff T (p v) (P v)).mpr ⟨hi v, rfl⟩
  let ePattern v := torusFirstStep_planarPatternFibre_equiv A T hT (p v) (hsmall v) (P v) (hp v)
  let eInput (v : Fin (m + 1)) :=
    ((Equiv.neg Γ).trans (ePattern v)).prodCongr (Equiv.refl Bool) |>.trans
      (torusFirstStep_canonicalInputFibreEquiv T (P v)).symm
  let e : (Fin (m + 1) → Γ) × Label ≃ Fibre :=
    (Equiv.arrowProdEquivProdArrow _ (fun _ => Γ) (fun _ => Bool)).symm.trans
      (Equiv.piCongrRight eInput)
  have he (u : (Fin (m + 1) → Γ) × Label) (v : Fin (m + 1)) :
      (e u v).val = firstBulkInputTranslation (u.1 v).val (p v, u.2 v) := by
    change (eInput v (u.1 v, u.2 v)).val = _
    unfold eInput torusFirstStep_canonicalInputFibreEquiv ePattern
      torusFirstStep_planarPatternFibre_equiv torusFirstStep_planarPatternFibreEquiv
    change (firstBulkTranslatePattern (-(-(u.1 v)).val) (p v), u.2 v) = _
    simp only [AddSubgroup.coe_neg, neg_neg]
    rfl
  have hV (u : (Fin (m + 1) → Γ) × Label) : V (e u) = lifted u.1 := by
    unfold V lifted witnessFirstStepPlanarVacuumCells
    simp only [he]
    rfl
  let eRoot := lastMode_movingVacuumEmbeddedRootedLiftEquiv T (fun v => (p v, false)) root x hx
  let Pack := {Z : Fin (m + 1) → Γ // x ∈ lifted Z ∧ Set.InjOn q (lifted Z : Set HexCoord)}
  let ePack : Pack × Label ≃
      {u : (Fin (m + 1) → Γ) × Label // x ∈ lifted u.1 ∧ Set.InjOn q (lifted u.1 : Set HexCoord)} :=
    { toFun := fun u => ⟨(u.1.val, u.2), u.1.property⟩
      invFun := fun u => (⟨u.val.1, u.property⟩, u.val.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eRestrict :
      {u : (Fin (m + 1) → Γ) × Label // x ∈ lifted u.1 ∧ Set.InjOn q (lifted u.1 : Set HexCoord)} ≃
        {g : Fibre // x ∈ V g ∧ Set.InjOn q (V g : Set HexCoord)} :=
    Equiv.subtypeEquiv e (fun u => by rw [hV])
  let eTotal := (eRoot.symm.prodCongr (Equiv.refl Label)).trans (ePack.trans eRestrict)
  refine ⟨eTotal, fun u v => ?_⟩
  exact he (u.1.val.val, u.2) v

/-- The actual signed planar vacuum over one regular torus fibre is the
sum over thin/fat choices and the embedded part of the rooted lifts.
This is the fibre appearing in the regrouped bulk vacuum (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingPlanarVacuum_regularFibre_eq_sum_lifts_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (T : RGTorusShape) (hT : T ∈ A.tori) {m : ℕ} (p : Fin (m + 1) → RGPlanarPattern)
    (hsmall : ∀ v, (rgPlanarPatternSize (p v) : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ))
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v) : Set HexVertex))
    (root : Fin (m + 1)) (x : HexCoord)
    (hs : Summable (lastMode_movingPlanarVacuumRootTerm Q L M D member x)) :
    let Γ := rgPeriodLattice T.basis
    let q := QuotientAddGroup.mk' Γ
    let cells := (rgPlanarPatternSupportFinset (p root)).image Prod.fst
    q x ∈ cells.image q →
    let P v := torusFirstTrees_projectPlanarPattern T (p v) (hi v)
    let E := torusFirstStep_canonicalTupleFibreEquiv T m (fun v => .inl (P v))
    let Shift := {Z : Fin (m + 1) → Γ // x ∈ cells.image (fun v => v + (Z root).val)}
    let trans (Z : Fin (m + 1) → Γ) (b : Fin (m + 1) → Bool) :
        FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
      ⟨m, fun v => firstBulkInputTranslation (Z v).val (p v, b v)⟩
    let EmbeddedShift := {Z : Shift //
      Set.InjOn q (witnessFirstStepPlanarVacuumCells (trans Z.val (fun _ => false)) : Set HexCoord)}
    let Embedded (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      x ∈ witnessFirstStepPlanarVacuumCells i ∧
        Set.InjOn q (witnessFirstStepPlanarVacuumCells i : Set HexCoord)
    let term := lastMode_movingPlanarVacuumRootTerm Q L M D member x
    (∑' g : {g // Embedded (E g).val}, term (E g.val).val) =
      ∑ b : Fin (m + 1) → Bool, ∑' Z : EmbeddedShift, term (trans Z.val.val b) := by
  intro Γ q cells hx P E Shift trans EmbeddedShift Embedded term
  obtain ⟨e, he⟩ := lastMode_movingVacuum_regularFibre_equiv A T hT p hsmall hi root x hx
  let Fibre := (v : Fin (m + 1)) → {z : FirstTreeCanonicalInput //
    torusFirstStepCanonicalInputProjection T z = some (Sum.inl (P v))}
  have hE (g : Fibre) : (E g).val = ⟨m, fun v => (g v).val⟩ := by
    unfold E torusFirstStep_canonicalTupleFibreEquiv
    rfl
  let f (g : {g : Fibre // Embedded (E g).val}) := term (E g.val).val
  have hf : Summable f := hs.comp_injective
    (Subtype.val_injective.comp (E.injective.comp Subtype.val_injective))
  let e' : (Fin (m + 1) → Bool) × EmbeddedShift ≃ {g : Fibre // Embedded (E g).val} :=
    (Equiv.prodComm _ _).trans (e.trans (Equiv.subtypeEquivRight fun g => by rw [hE]))
  let total (u : (Fin (m + 1) → Bool) × EmbeddedShift) := f (e' u)
  have htotal (u : (Fin (m + 1) → Bool) × EmbeddedShift) : total u = term (trans u.2.val.val u.1) := by
    change term (E (e (u.2, u.1)).val).val = _
    rw [hE]
    exact congrArg term (congrArg (Sigma.mk m) (funext (he (u.2, u.1))))
  have hsTotal : Summable total := hf.comp_injective e'.injective
  calc
    (∑' g, f g) = ∑' u, total u := (e'.tsum_eq f).symm
    _ = ∑' b, ∑' Z, total (b, Z) :=
      hsTotal.tsum_prod' fun b => hsTotal.comp_injective (fun _ _ h => congrArg Prod.snd h)
    _ = _ := by rw [tsum_fintype]; simp only [htotal]

end TiltedIsing.Impl.Transfer
