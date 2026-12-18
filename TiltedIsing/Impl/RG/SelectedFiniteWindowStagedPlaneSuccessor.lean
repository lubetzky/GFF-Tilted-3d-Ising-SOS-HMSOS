-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedSuccessorWinding
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedPlaneFibreMass
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedAtomicFibre
public import TiltedIsing.Impl.Reference.PositionShellCarrier
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Signed grouping of the staged plane successor -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The full plane weight of a restored atom at the common pin is its
engineering weight times the modulus of its signed amplitude. -/
theorem nativePositionContactAtoms_plane_mass_eq
    {C : Fin 2 → Type*} (labels : NativePositionWordLabels C)
    (a : ∀ m, C m → ℂ) (m : Fin 2) [Fintype (C m)] (κ ρ R : ℝ) :
    nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R (labels.directions m)
      (nativePositionContactAtoms labels a m) =
      ∑ p, ENNReal.ofReal (nativeJetContactWeight m.val ρ R (labels.directions m p)) * ‖a m p‖ₑ := by
  classical
  rw [nativeJetPlaneFamilyMass, tsum_fintype]
  apply Finset.sum_congr rfl
  intro p _
  let X := (Fin (labels.degree m p) ⊕ Fin m.val) → ℝ × ℝ
  let : Nonempty (Fin (labels.degree m p) ⊕ Fin m.val) := ⟨.inl ⟨0,labels.positive m p⟩⟩
  let W (x : X) := referencePlanar_steinerWeight κ (R • x)
  have hW : Measurable W :=
    (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul R)
  have hW₀ : W 0 = 1 := by
    change referencePlanar_steinerWeight κ (R • (0 : X)) = 1
    rw [smul_zero]
    change ENNReal.ofReal (referenceUV_steinerWeight κ (Finset.univ.image
      (fun _ : Fin (labels.degree m p) ⊕ Fin m.val => (0 : ℝ × ℝ)))) = 1
    simp [referenceUV_steinerWeight, referenceUV_steinerLength_singleton, Finset.image_const]
  change _ * (∫⁻ x, W x ∂(VectorMeasure.dirac 0 (a m p)).variation) = _
  rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac' _ hW, hW₀]
  simp only [smul_eq_mul, mul_one, nativeJetContactWeight, ENNReal.ofReal_max,
    ENNReal.ofReal_zero, zero_max, enorm_eq_nnnorm]

end TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The staged plane successor is the signed grouping of its actual Taylor
rows and restored contacts. Its relevant grouped words remain atoms. -/
theorem finiteWindowStagedPlaneSuccessor_of_rowMass
    (D : AdaptedInfraredCutoffData) (z z' : ℂ) (j : ℕ)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (U : SelectedPlaneWords) (A : ℝ≥0∞) (hA : A < ⊤) :
    let R := stagedScale j
    let ζ := 1 + z'
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let trim (p : I) := (K p).trim
      (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
    let Y (p : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.2
    let labels := nativePositionLocalWordLabels
    let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
    let f : S → ℕ := Sum.elim (fun p => (K p.1).degree) (labels.degree 0)
    let colors : ∀ p : S, Fin (f p) → Bool × Bool
      | .inl p => (K p.1).colors
      | .inr l => labels.colors 0 l
    let d : ∀ p : S, Fin (f p) → List (Fin 2)
      | .inl p => (trim p.1).directions p.2
      | .inr l => labels.directions 0 l
    let hd : ∀ (p : S) (l : Fin (f p)), (d p l).length ≤ 2 := fun p l => by
      rcases p with ⟨p,t⟩ | p
      · exact receiverCap (trim p) (fun k => selectedPlaneDirections_length_le_two
          ((p.2.1 ((K p).pick (.inr (.inr k))).1).2 ((K p).pick (.inr (.inr k))).2)) t l
      · exact nativePositionLocalWordLabels_directions_length_le_two 0 p l
    let p (a : S) : SectorWord 0 :=
      ⟨f a, (fun l => (colors a l, receiverJet (d a l) (hd a l))), Fin.elim0⟩
    let contact (l : NativePositionLocalLabel 0) (k : I) :=
      nativePositionContactAmplitude (trim k) nativePositionTrimGeometryP (K k).colors ζ (Y k) l
    let row : ∀ a : S, VM (f a) 0
      | .inl b => nativePositionTrimFamily trim nativePositionTrimGeometryP ζ Y b
      | .inr l => VectorMeasure.dirac 0 ((∑' k, contact l k) - finiteWindowKineticContacts z' 0 l)
    (∀ l, Summable (contact l)) →
    nativeJetPlaneFamilyMass f κ ρ (R/2) (R/2) d row ≤ A →
    (∀ l, HasSum (contact l) (∑' k, contact l k)) ∧
    ∃ v : ∀ q : SectorWord 0, VM q.1 0,
      (∀ q E, MeasurableSet E → HasSum (fun a : p ⁻¹' {q} =>
        (cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
          (show p a.val = q from a.property)) (row a.val)) E) (v q E)) ∧
      (∀ q, q.1 = 0 → v q = 0) ∧
      nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ (stagedScale (j+1)) (stagedScale (j+1))
        (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ A ∧
      ∀ q, ¬ 3 ≤ q.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1) →
        ∃ c, v q = VectorMeasure.dirac 0 c := by
  classical
  intro R ζ I K trim Y labels S f colors d hd p contact row hContact hMass
  have hp (a : S) : 0 < (p a).1 :=
    Sum.rec (fun b => (K b.1).degree_pos) (labels.positive 0) a
  have hOrder (a : S) : ordinaryJetOrder (selectedPlaneDirections ∘ (p a).2.1) =
      ordinaryJetOrder (d a) :=
    Finset.sum_congr rfl fun k _ =>
      (List.perm_iff_count.mpr (receiverJet_counts (colors a k) (d a k) (hd a k))).length_eq
  obtain ⟨v,hRead,hBound⟩ := finiteWindowPreparedPlaneFibreMass_of_gradedRows (m := 0)
    κ ρ (R/2) hκ hρ (half_pos (stagedScale_pos j)) p hp d row hOrder (hMass.trans_lt hA)
  refine ⟨fun l => (hContact l).hasSum,v,hRead,?_,?_,?_⟩
  · intro q hq
    ext E hE
    let : IsEmpty (p ⁻¹' {q}) := ⟨fun a => (hp a.val).ne'
      ((congrArg Sigma.fst (show p a.val = q from a.property)).trans hq)⟩
    simpa only [tsum_empty, zero_apply] using (hRead q E hE).tsum_eq.symm
  · simpa only [stagedScale_succ] using hBound.trans hMass
  · intro q hq
    refine ⟨v q univ, finiteWindowPreparedFibre_eq_atom_of_atomicRows _ (v q) ?_ (hRead q)⟩
    rintro ⟨a,ha⟩
    have htag : p a = q := ha
    subst q
    cases a with
    | inl b =>
      exfalso
      have hirr := (trim b.1).irrelevant b.2
      apply hq
      rw [hOrder]
      change 3 ≤ (K b.1).degree/2 + ordinaryJetOrder ((trim b.1).directions b.2)
      simpa only [Fin.val_zero, Nat.add_zero] using hirr
    | inr l => exact ⟨_, rfl⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
