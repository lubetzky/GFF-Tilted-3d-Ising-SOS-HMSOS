-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarPatchMarks
public import TiltedIsing.Impl.Lozenge.GeometryLatticePattern
import TiltedIsing.Impl.Lozenge.GeometryLatticeWitness
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarDiagonalShift

/-! # Reference-mark occurrences under a diagonal change of lift -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)

private def planarPlaquette_shift (v : Cube) : U.family.Plaquette none ≃ U.family.Plaquette none :=
  U.family.planarPlaquetteEquiv.trans
    (({ toFun := interfaceTranslateBond v
        invFun := interfaceTranslateBond (-v)
        left_inv := fun p => by simp [interfaceTranslateBond]
        right_inv := fun p => by simp [interfaceTranslateBond] } : Bond ≃ Bond).trans
      U.family.planarPlaquetteEquiv.symm)

private theorem planarPlaquette_shift_action (v : Cube) (p : U.family.Plaquette none) :
    planarPlaquette_shift U v p =
      interfacePlaquetteTranslate U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv none v p := rfl

private theorem planarPlaquette_shift_bond (v : Cube) (p : U.family.Plaquette none) :
    U.family.planarPlaquetteEquiv (planarPlaquette_shift U v p) =
      interfaceTranslateBond v (U.family.planarPlaquetteEquiv p) :=
  U.family.planarPlaquetteEquiv.apply_symm_apply _

private def planarLabel_shift (v : Cube) : U.family.Label none ≃ U.family.Label none where
  toFun := U.translation.shiftLabel none v
  invFun := U.translation.shiftLabel none (-v)
  left_inv x := by rw [← U.translation.shiftLabel_add, neg_add_cancel, U.translation.shiftLabel_zero]
  right_inv x := by rw [← U.translation.shiftLabel_add, add_neg_cancel, U.translation.shiftLabel_zero]

private theorem planarLabel_shift_carrier (v : Cube) (x : U.family.Label none) (p : U.family.Plaquette none) :
    planarPlaquette_shift U v p ∈ U.family.carrier none (planarLabel_shift U v x) ↔
      p ∈ U.family.carrier none x := by
  change _ ∈ U.family.carrier none (U.translation.shiftLabel none v x) ↔ _
  rw [U.translation.carrier_shift]
  constructor
  · rintro ⟨q, hq, he⟩
    rw [← planarPlaquette_shift_action] at he
    exact ((planarPlaquette_shift U v).injective he).symm ▸ hq
  · intro hp
    exact ⟨p, hp, planarPlaquette_shift_action U v p⟩

private theorem diagonalShift_label_projection (k : ℤ) (x : U.family.Label none) :
    U.projectedCarrier none (planarLabel_shift U (k, k, k) x) = U.projectedCarrier none x := by
  let E := planarPlaquette_shift U (k, k, k)
  have face (p : U.family.Plaquette none) :
      projectedPlaquetteTriangles (U.family.planarPlaquetteEquiv (E p)) =
        projectedPlaquetteTriangles (U.family.planarPlaquetteEquiv p) := by
    rw [planarPlaquette_shift_bond]
    unfold projectedPlaquetteTriangles interfaceTranslateBond
    rw [plaquetteEdge_translate]
    simp [diagProj, translateHex, ← Prod.zero_eq_mk]
  ext v
  constructor
  · rintro ⟨p, hp, hv⟩
    obtain ⟨q, rfl⟩ := E.surjective p
    exact ⟨q, (planarLabel_shift_carrier U _ x q).mp hp, face q ▸ hv⟩
  · rintro ⟨p, hp, hv⟩
    exact ⟨E p, (planarLabel_shift_carrier U _ x p).mpr hp, (face p).symm ▸ hv⟩

private def diagonalShiftWindowLabel (T : Finset (HexVertex × HexVertex)) (k : ℤ) :
    AuxiliaryLiftFirstPlanarWindowLabel U T ≃ AuxiliaryLiftFirstPlanarWindowLabel U T :=
  (planarLabel_shift U (k, k, k)).subtypeEquiv (fun x => by rw [diagonalShift_label_projection U k])

/-- Changing the physical lift translates every bond of an eligible planar
label, keeping its projected carrier, mass and activity. -/
theorem auxiliaryLiftFirst_planarWindowLabelEquiv_diagonalShift
    (T : Finset (HexVertex × HexVertex)) (k : ℤ) :
    ∃ e : AuxiliaryLiftFirstPlanarWindowLabel U T ≃ AuxiliaryLiftFirstPlanarWindowLabel U T,
      ∀ x, (e x).val = U.translation.shiftLabel none (k, k, k) x.val ∧
        U.liftedCarrier none (e x).val =
          interfaceTranslateBond (k, k, k) '' U.liftedCarrier none x.val ∧
        U.projectedCarrier none (e x).val = U.projectedCarrier none x.val ∧
        U.family.mass none (e x).val = U.family.mass none x.val ∧
        ∀ t, contactActivity U.family t none (e x).val = contactActivity U.family t none x.val := by
  let e := diagonalShiftWindowLabel U T k
  let f := planarPlaquette_shift U (k, k, k)
  refine ⟨e, fun x => ⟨rfl, ?_, diagonalShift_label_projection U k x.val,
    U.translation.mass_shift none _ x.val, ?_⟩⟩
  · ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨a, rfl⟩ := f.surjective p
      exact ⟨U.family.planarPlaquetteEquiv a,
        ⟨a, (planarLabel_shift_carrier U _ x.val a).mp hp, rfl⟩,
        (planarPlaquette_shift_bond U _ a).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨f a, (planarLabel_shift_carrier U _ x.val a).mpr ha,
        planarPlaquette_shift_bond U _ a⟩
  · intro t
    unfold contactActivity
    change U.family.coefficient none (U.translation.shiftLabel none (k,k,k) x.val) *
      Real.exp (-t * (U.family.mass none (U.translation.shiftLabel none (k,k,k) x.val) : ℝ)) = _
    rw [U.translation.coefficient_shift, U.translation.mass_shift]

-- Statement (Definition 3.27 [`def:interface-perturbation`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
-- The diagonal lift shift translates the actual planar labels and sites,
-- fixes the projected footprint, and preserves their normalized weights.
theorem auxiliaryLiftFirst_planarReferenceMarkEquiv_diagonalShift
    (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex)) (k : ℤ) :
    let ψ := latticeShiftReference (k, k, k) φ
    ∃ e : AuxiliaryLiftFirstPlanarWindowReferenceMark U φ T ≃
        AuxiliaryLiftFirstPlanarWindowReferenceMark U ψ T,
      ∀ m, (e m).1.val = U.translation.shiftLabel none (-k, -k, -k) m.1.val ∧
        auxiliaryLiftFirstPlanarMarkFootprint U ψ T (.inl (e m)) =
          auxiliaryLiftFirstPlanarMarkFootprint U φ T (.inl m) ∧
        ∀ t, (auxiliaryLiftFirstPlanarWindowGas U ψ T t).mw (.inl (e m)) PUnit.unit =
          (auxiliaryLiftFirstPlanarWindowGas U φ T t).mw (.inl m) PUnit.unit := by
  intro ψ
  let v : Cube := (-k, -k, -k)
  let P := planarPlaquette_shift U v
  let e := diagonalShiftWindowLabel U T (-k)
  have site (x : AuxiliaryLiftFirstPlanarWindowLabel U T) (p : U.family.Plaquette none) :
      p ∈ auxiliaryLiftFirstPlanarReferenceMarkSites U φ.spin x.val ↔
        P p ∈ auxiliaryLiftFirstPlanarReferenceMarkSites U ψ.spin (e x).val := by
    simp only [auxiliaryLiftFirstPlanarReferenceMarkSites, Finset.mem_filter]
    have hp := (planarLabel_shift_carrier U v x.val p).symm
    refine and_congr hp ?_
    rw [planarPlaquette_shift_bond]
    let b := U.family.planarPlaquetteEquiv p
    change (φ.spin b.1 ≠ φ.spin (b.1 + TiltedIsing.unitVec b.2)) ↔
      (φ.spin (b.1 + v + (k, k, k)) ≠ φ.spin (b.1 + v + TiltedIsing.unitVec b.2 + (k, k, k)))
    have hv : v + (k, k, k) = 0 := by simp [v, Prod.add_def]
    rw [add_assoc b.1 v, hv, add_zero, add_right_comm b.1 v, add_assoc _ v, hv, add_zero]
  let sites (x : AuxiliaryLiftFirstPlanarWindowLabel U T) :
      ↥(auxiliaryLiftFirstPlanarReferenceMarkSites U φ.spin x.val) ≃
        ↥(auxiliaryLiftFirstPlanarReferenceMarkSites U ψ.spin (e x).val) :=
    P.subtypeEquiv (site x)
  refine ⟨Equiv.sigmaCongr e sites, fun m => ⟨rfl, ?_, ?_⟩⟩
  · unfold auxiliaryLiftFirstPlanarMarkFootprint
    change T.filter (fun p => p.1 ∈ U.projectedCarrier none (planarLabel_shift U v m.1.val) ∨
      p.2 ∈ U.projectedCarrier none (planarLabel_shift U v m.1.val)) = _
    rw [diagonalShift_label_projection U (-k)]
    rfl
  · intro t
    have hc := Fintype.card_congr (sites m.1)
    simp only [Fintype.card_coe] at hc
    change contactActivity U.family t none (planarLabel_shift U v m.1.val) /
        ((auxiliaryLiftFirstPlanarReferenceMarkSites U ψ.spin (e m.1).val).card : ℝ) =
      contactActivity U.family t none m.1.val /
        ((auxiliaryLiftFirstPlanarReferenceMarkSites U φ.spin m.1.val).card : ℝ)
    rw [← hc]
    unfold contactActivity
    change U.family.coefficient none (U.translation.shiftLabel none v m.1.val) *
      Real.exp (-t * (U.family.mass none (U.translation.shiftLabel none v m.1.val) : ℝ)) / _ = _
    rw [U.translation.coefficient_shift, U.translation.mass_shift]

private theorem translated_label_projection (v : Cube) (x : U.family.Label none) :
    U.projectedCarrier none (planarLabel_shift U (-v) x) =
      translateHex (diagProj v) ⁻¹' U.projectedCarrier none x := by
  let E := planarPlaquette_shift U (-v)
  have hv : diagProj (-v) = -diagProj v := by
    rcases v with ⟨a, b, c⟩
    ext <;> simp [diagProj] <;> omega
  have face (p : U.family.Plaquette none) (y : HexVertex) :
      y ∈ projectedPlaquetteTriangles (U.family.planarPlaquetteEquiv (E p)) ↔
        translateHex (diagProj v) y ∈ projectedPlaquetteTriangles (U.family.planarPlaquetteEquiv p) := by
    dsimp only [E]
    rw [planarPlaquette_shift_bond]
    unfold projectedPlaquetteTriangles interfaceTranslateBond
    rw [plaquetteEdge_translate, hv]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    let e := plaquetteEdge (U.family.planarPlaquetteEquiv p).1 (U.family.planarPlaquetteEquiv p).2
    have he : translatedEdge (diagProj v) (translatedEdge (-diagProj v) e) = e := by
      simpa only [neg_neg] using translatedEdge_inverse (-diagProj v) e
    show (y = (translatedEdge (-diagProj v) e).1 ∨ y = (translatedEdge (-diagProj v) e).2) ↔
      (translateHex (diagProj v) y = e.1 ∨ translateHex (diagProj v) y = e.2)
    have first : y = (translatedEdge (-diagProj v) e).1 ↔
        translateHex (diagProj v) y = e.1 := by
      rw [← congrArg Prod.fst he]
      exact (translateHex_injective _).eq_iff.symm
    have second : y = (translatedEdge (-diagProj v) e).2 ↔
        translateHex (diagProj v) y = e.2 := by
      rw [← congrArg Prod.snd he]
      exact (translateHex_injective _).eq_iff.symm
    exact or_congr first second
  ext y
  constructor
  · rintro ⟨p, hp, hy⟩
    obtain ⟨q, rfl⟩ := E.surjective p
    exact ⟨q, (planarLabel_shift_carrier U _ x q).mp hp, (face q y).mp hy⟩
  · rintro ⟨p, hp, hy⟩
    exact ⟨E p, (planarLabel_shift_carrier U _ x p).mpr hp, (face p y).mpr hy⟩

private def translatedWindowLabel (T : Finset (HexVertex × HexVertex)) (v : Cube) :
    AuxiliaryLiftFirstPlanarWindowLabel U T ≃
      AuxiliaryLiftFirstPlanarWindowLabel U (translatedPattern (-diagProj v) T) :=
  (planarLabel_shift U (-v)).subtypeEquiv (fun x => by
    rw [translated_label_projection, auxiliaryLiftFirst_translatedPattern_support]
    have hf : Function.Surjective (translateHex (diagProj v)) := by
      intro y
      obtain ⟨q, hq⟩ := (edgeTranslationEquiv (diagProj v)).surjective (y, y)
      exact ⟨q.1, congrArg Prod.fst hq⟩
    exact hf.preimage_subset_preimage_iff.symm)

-- Statement (Definition 3.27 [`def:interface-perturbation`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- Arbitrary translations retain eligible labels, shift their exact
-- projected carriers, and preserve their mass and activity.
theorem auxiliaryLiftFirst_planarWindowLabelEquiv_translate
    (T : Finset (HexVertex × HexVertex)) (v : Cube) :
    ∃ e : AuxiliaryLiftFirstPlanarWindowLabel U T ≃
        AuxiliaryLiftFirstPlanarWindowLabel U (translatedPattern (-diagProj v) T),
      ∀ x, (e x).val = U.translation.shiftLabel none (-v) x.val ∧
        U.liftedCarrier none (e x).val = interfaceTranslateBond (-v) '' U.liftedCarrier none x.val ∧
        U.projectedCarrier none (e x).val = translateHex (diagProj v) ⁻¹' U.projectedCarrier none x.val ∧
        U.family.mass none (e x).val = U.family.mass none x.val ∧
        ∀ t, contactActivity U.family t none (e x).val = contactActivity U.family t none x.val := by
  let f := planarPlaquette_shift U (-v)
  refine ⟨translatedWindowLabel U T v, fun x => ⟨rfl, ?_, translated_label_projection U v x.val,
    U.translation.mass_shift none _ x.val, ?_⟩⟩
  · ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨a, rfl⟩ := f.surjective p
      exact ⟨U.family.planarPlaquetteEquiv a,
        ⟨a, (planarLabel_shift_carrier U _ x.val a).mp hp, rfl⟩,
        (planarPlaquette_shift_bond U _ a).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨f a, (planarLabel_shift_carrier U _ x.val a).mpr ha,
        planarPlaquette_shift_bond U _ a⟩
  · intro t
    unfold contactActivity
    change U.family.coefficient none (U.translation.shiftLabel none (-v) x.val) *
      Real.exp (-t * (U.family.mass none (U.translation.shiftLabel none (-v) x.val) : ℝ)) = _
    rw [U.translation.coefficient_shift, U.translation.mass_shift]

/-- Filtering the translated window by the translated label retains
exactly the translate of the original mark footprint. -/
theorem auxiliaryLiftFirst_planarMarkFootprint_translate
    (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex)) (v : Cube)
    (x : AuxiliaryLiftFirstPlanarMarkLabel U φ T)
    (y : AuxiliaryLiftFirstPlanarMarkLabel U (latticeShiftReference v φ) (translatedPattern (-diagProj v) T))
    (hx : y.elim (fun a => a.1.val) Subtype.val =
      U.translation.shiftLabel none (-v) (x.elim (fun a => a.1.val) Subtype.val)) :
    auxiliaryLiftFirstPlanarMarkFootprint U (latticeShiftReference v φ) (translatedPattern (-diagProj v) T) y =
      translatedPattern (-diagProj v) (auxiliaryLiftFirstPlanarMarkFootprint U φ T x) := by
  ext e
  obtain ⟨p, rfl⟩ := (edgeTranslationEquiv (-diagProj v)).surjective e
  change translatedEdge (-diagProj v) p ∈ _ ↔
    translatedEdge (-diagProj v) p ∈ translatedPattern (-diagProj v)
      (auxiliaryLiftFirstPlanarMarkFootprint U φ T x)
  rw [mem_translatedPattern]
  unfold auxiliaryLiftFirstPlanarMarkFootprint
  simp only [Finset.mem_filter, mem_translatedPattern, hx]
  change (_ ∧ (_ ∈ U.projectedCarrier none (planarLabel_shift U (-v) _) ∨
    _ ∈ U.projectedCarrier none (planarLabel_shift U (-v) _))) ↔ _
  rw [translated_label_projection]
  have he : translatedEdge (diagProj v) (translatedEdge (-diagProj v) p) = p := by
    simpa only [neg_neg] using translatedEdge_inverse (-diagProj v) p
  exact and_congr_right (fun _ =>
    or_congr ((congrArg Prod.fst he).symm ▸ Iff.rfl)
      ((congrArg Prod.snd he).symm ▸ Iff.rfl))

-- Statement (Definition 3.27 [`def:interface-perturbation`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
-- Reference marks retain their translated incident sites and exact
-- footprint, with the original normalized occurrence weights.
theorem auxiliaryLiftFirst_planarReferenceMarkEquiv_translate
    (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex)) (v : Cube) :
    let ψ := latticeShiftReference v φ
    let T' := translatedPattern (-diagProj v) T
    ∃ e : AuxiliaryLiftFirstPlanarWindowReferenceMark U φ T ≃
        AuxiliaryLiftFirstPlanarWindowReferenceMark U ψ T',
      ∀ m, (e m).1.val = U.translation.shiftLabel none (-v) m.1.val ∧
        auxiliaryLiftFirstPlanarMarkFootprint U ψ T' (.inl (e m)) =
          translatedPattern (-diagProj v) (auxiliaryLiftFirstPlanarMarkFootprint U φ T (.inl m)) ∧
        ∀ t, (auxiliaryLiftFirstPlanarWindowGas U ψ T' t).mw (.inl (e m)) PUnit.unit =
          (auxiliaryLiftFirstPlanarWindowGas U φ T t).mw (.inl m) PUnit.unit := by
  intro ψ T'
  let P := planarPlaquette_shift U (-v)
  let e := translatedWindowLabel U T v
  have site (x : AuxiliaryLiftFirstPlanarWindowLabel U T) (p : U.family.Plaquette none) :
      p ∈ auxiliaryLiftFirstPlanarReferenceMarkSites U φ.spin x.val ↔
        P p ∈ auxiliaryLiftFirstPlanarReferenceMarkSites U ψ.spin (e x).val := by
    simp only [auxiliaryLiftFirstPlanarReferenceMarkSites, Finset.mem_filter]
    refine and_congr (planarLabel_shift_carrier U (-v) x.val p).symm ?_
    rw [planarPlaquette_shift_bond]
    let b := U.family.planarPlaquetteEquiv p
    change (φ.spin b.1 ≠ φ.spin (b.1 + TiltedIsing.unitVec b.2)) ↔
      (φ.spin (b.1 + -v + v) ≠ φ.spin (b.1 + -v + TiltedIsing.unitVec b.2 + v))
    rw [add_assoc b.1 (-v), neg_add_cancel, add_zero, add_right_comm b.1 (-v),
      add_assoc _ (-v), neg_add_cancel, add_zero]
  let sites (x : AuxiliaryLiftFirstPlanarWindowLabel U T) :
      ↥(auxiliaryLiftFirstPlanarReferenceMarkSites U φ.spin x.val) ≃
        ↥(auxiliaryLiftFirstPlanarReferenceMarkSites U ψ.spin (e x).val) :=
    P.subtypeEquiv (site x)
  let f : AuxiliaryLiftFirstPlanarWindowReferenceMark U φ T ≃
      AuxiliaryLiftFirstPlanarWindowReferenceMark U ψ T' := Equiv.sigmaCongr e sites
  refine ⟨f, fun m => ⟨rfl, auxiliaryLiftFirst_planarMarkFootprint_translate U φ T v
    (.inl m) (.inl (f m)) rfl, ?_⟩⟩
  intro t
  have hc := Fintype.card_congr (sites m.1)
  simp only [Fintype.card_coe] at hc
  change contactActivity U.family t none (planarLabel_shift U (-v) m.1.val) /
      ((auxiliaryLiftFirstPlanarReferenceMarkSites U ψ.spin (e m.1).val).card : ℝ) =
    contactActivity U.family t none m.1.val /
      ((auxiliaryLiftFirstPlanarReferenceMarkSites U φ.spin m.1.val).card : ℝ)
  rw [← hc]
  unfold contactActivity
  change U.family.coefficient none (U.translation.shiftLabel none (-v) m.1.val) *
    Real.exp (-t * (U.family.mass none (U.translation.shiftLabel none (-v) m.1.val) : ℝ)) / _ = _
  rw [U.translation.coefficient_shift, U.translation.mass_shift]

end
end TiltedIsing.Impl.RG
