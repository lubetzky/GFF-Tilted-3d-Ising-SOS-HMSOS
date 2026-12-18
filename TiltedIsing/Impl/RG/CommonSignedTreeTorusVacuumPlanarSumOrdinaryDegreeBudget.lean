-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterOrdinaryRaw
public import TiltedIsing.Impl.RG.CoefficientRgSourceFirstStepTie
import TiltedIsing.Impl.RG.MovingFirstIntegrationPhysical
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignTransport
import Mathlib.Tactic

/-! # Weighted degree mass of the original absolute ordinary expansion -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped ENNReal

variable [order : LinearOrder FieldOccurrence]
  {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
  {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
  {C : FirstStepFamilyConstants}
  (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
  (K : FirstStepFamilyData ι C) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
  (sites : ℕ ≃ HexCoord) (y : ι)

include order

private noncomputable def vacuumPlanarSupportCenter (S : Finset FieldOccurrence) : HexCoord :=
  ((∑ v ∈ S, v.2.1) / (S.card : ℤ), (∑ v ∈ S, v.2.2) / (S.card : ℤ))

omit order in
private theorem vacuumPlanarSupportCenter_translate (S : Finset FieldOccurrence) (z : HexCoord)
    (hS : S.Nonempty) :
    vacuumPlanarSupportCenter (S.image (firstBulkFieldTranslation z)) =
      vacuumPlanarSupportCenter S + firstBulkFourierShift z := by
  have hcard : (S.card : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hc := Finset.card_image_of_injective S (firstBulkFieldTranslation z).injective
  unfold vacuumPlanarSupportCenter
  rw [hc]
  apply Prod.ext
  · change (∑ v ∈ S.image (firstBulkFieldTranslation z), v.2.1) / (S.card : ℤ) =
        (∑ v ∈ S, v.2.1) / (S.card : ℤ) + (firstBulkFourierShift z).1
    rw [Finset.sum_image (fun a _ b _ h => (firstBulkFieldTranslation z).injective h)]
    change (∑ v ∈ S, (v.2.1 + (firstBulkFourierShift z).1)) / (S.card : ℤ) = _
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_comm (S.card : ℤ), Int.add_mul_ediv_right _ _ hcard]
  · change (∑ v ∈ S.image (firstBulkFieldTranslation z), v.2.2) / (S.card : ℤ) =
        (∑ v ∈ S, v.2.2) / (S.card : ℤ) + (firstBulkFourierShift z).2
    rw [Finset.sum_image (fun a _ b _ h => (firstBulkFieldTranslation z).injective h)]
    change (∑ v ∈ S, (v.2.2 + (firstBulkFourierShift z).2)) / (S.card : ℤ) = _
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_comm (S.card : ℤ), Int.add_mul_ediv_right _ _ hcard]

private noncomputable def vacuumPlanarCenterTranslation (S : Finset FieldOccurrence) : FieldOccurrence ≃ FieldOccurrence :=
  (Equiv.refl _).prodCongr (Equiv.addRight (-vacuumPlanarSupportCenter S))

/-- Orient the positive envelope using the exterior order of a
translation-normalized support. The orientation has unit norm. -/
noncomputable def vacuumPlanarOuterOrdinarySignedEnvelope (S : Finset FieldOccurrence) : ℂ :=
  initialEndpoint_transportSign (vacuumPlanarCenterTranslation S) S *
    vacuumPlanarOuterOrdinaryEnvelope Q K L M sites y S

theorem vacuumPlanarOuterOrdinarySignedEnvelope_norm (S : Finset FieldOccurrence) :
    ‖vacuumPlanarOuterOrdinarySignedEnvelope Q K L M sites y S‖ =
      ‖vacuumPlanarOuterOrdinaryEnvelope Q K L M sites y S‖ := by
  let f := vacuumPlanarCenterTranslation S
  have h := congrArg norm (initialEndpoint_transportSign_sq f S)
  simp only [norm_mul, norm_one] at h
  have h₁ : ‖initialEndpoint_transportSign f S‖ = 1 := by
    nlinarith [norm_nonneg (initialEndpoint_transportSign f S)]
  unfold vacuumPlanarOuterOrdinarySignedEnvelope
  rw [norm_mul, show ‖initialEndpoint_transportSign (vacuumPlanarCenterTranslation S) S‖ = 1 from h₁,
    one_mul]

private theorem vacuumPlanar_signedEnvelope_translate (z : HexCoord) (S : Finset FieldOccurrence) :
    vacuumPlanarOuterOrdinarySignedEnvelope Q K L M sites y (S.image (firstBulkFieldTranslation z)) =
      vacuumPlanarOuterOrdinarySignedEnvelope Q K L M sites y S *
        initialEndpoint_transportSign (firstBulkFieldTranslation z) S := by
  unfold vacuumPlanarOuterOrdinarySignedEnvelope
  rw [vacuumPlanarOuterOrdinaryEnvelope_translate Q K L M sites y]
  by_cases hS : S.Nonempty
  · let f := firstBulkFieldTranslation z
    let t := initialEndpoint_supportTuple S
    let g := vacuumPlanarCenterTranslation (S.image f)
    have hgt : g ∘ (f ∘ t) = vacuumPlanarCenterTranslation S ∘ t := by
      funext j
      change ((t j).1, (t j).2 + firstBulkFourierShift z + -vacuumPlanarSupportCenter (S.image f)) =
        ((t j).1, (t j).2 + -vacuumPlanarSupportCenter S)
      rw [show vacuumPlanarSupportCenter (S.image f) = _ from vacuumPlanarSupportCenter_translate S z hS]
      congr 1
      abel
    have he := initialEndpoint_orderingSign_transport g (f ∘ t)
      (f.injective.comp (S.orderEmbOfFin rfl).injective)
    rw [hgt, ← Finset.image_image, initialEndpoint_supportTuple_image] at he
    change initialEndpoint_transportSign (vacuumPlanarCenterTranslation S) S =
      initialEndpoint_transportSign f S * initialEndpoint_transportSign g (S.image f) at he
    rw [he]
    have hsign := initialEndpoint_transportSign_sq f S
    change _ = _ * _ * _
    calc
      _ = (initialEndpoint_transportSign f S * initialEndpoint_transportSign f S) *
          (initialEndpoint_transportSign g (S.image f) *
          vacuumPlanarOuterOrdinaryEnvelope Q K L M sites y S) := by rw [hsign, one_mul]
      _ = _ := by ring
  · simp [vacuumPlanarOuterOrdinaryEnvelope, hS]

private theorem vacuumPlanar_ordinaryEnvelope_signedNorm (a c : {x : ℝ // 0 < x}) :
    anchoredKernelNorm (vacuumPlanarOuterOrdinarySignedEnvelope Q K L M sites y) a c =
      anchoredKernelNorm (vacuumPlanarOuterOrdinaryEnvelope Q K L M sites y) a c := by
  unfold anchoredKernelNorm
  simp only [vacuumPlanarOuterOrdinarySignedEnvelope_norm]

private theorem vacuumPlanar_ordinaryEnvelope_ordered_translate {n : ℕ}
    (v : Fin n → FieldOccurrence) (z : HexCoord) :
    initialEndpoint_orderedSupport (vacuumPlanarOuterOrdinarySignedEnvelope Q K L M sites y)
      (firstBulkFieldTranslation z ∘ v) =
    initialEndpoint_orderedSupport (vacuumPlanarOuterOrdinarySignedEnvelope Q K L M sites y) v := by
  by_cases hinj : Function.Injective v
  · have hdec (w : Fin n → FieldOccurrence) : @Finset.image (Fin n) FieldOccurrence
        (fun a b => LinearOrder.toDecidableEq a b) w Finset.univ = Finset.univ.image w := by
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have him : Finset.univ.image (firstBulkFieldTranslation z ∘ v) =
        (Finset.univ.image v).image (firstBulkFieldTranslation z) := by rw [Finset.image_image]
    unfold initialEndpoint_orderedSupport
    rw [initialEndpoint_orderingSign_transport _ v hinj, hdec, hdec, him,
      vacuumPlanar_signedEnvelope_translate Q K L M sites y]
    have hs := initialEndpoint_transportSign_sq (firstBulkFieldTranslation z) (Finset.univ.image v)
    calc
      _ = (initialEndpoint_transportSign (firstBulkFieldTranslation z) (Finset.univ.image v) *
          initialEndpoint_transportSign (firstBulkFieldTranslation z) (Finset.univ.image v)) *
          (initialEndpoint_orderingSign v * vacuumPlanarOuterOrdinarySignedEnvelope Q K L M sites y
            (Finset.univ.image v)) := by ring
      _ = _ := by rw [hs, one_mul]
  · rw [initialEndpoint_orderedSupport_repeated _ v hinj,
      initialEndpoint_orderedSupport_repeated _ _ (fun h => hinj (Function.Injective.of_comp h))]

/-- The absolute original coefficients use the same reflected lift and
unit Fermi phase as the actual ordinary interaction. Its value is used
through its norm in the cutoff correction. -/
@[expose] noncomputable def vacuumPlanarOuterOrdinaryInteraction
    (a c r : {u : ℝ // 0 < u}) (p : Fin 2 → ℝ × ℝ)
    (hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (p ω) (p ω'))
    (hE : anchoredKernelNorm (vacuumPlanarOuterOrdinaryEnvelope Q K L M sites y) a c ≠ ⊤) :
    RenormalizedQuasiparticleInteraction where
  lattice :=
    { coefficient := fun _ α x => initialEndpoint_orderedSupport
        (vacuumPlanarOuterOrdinarySignedEnvelope Q K L M sites y)
        (initialEndpoint_originalTuple α (fun i => -x i))
      translation_invariant := by
        intro n α x z
        have he : initialEndpoint_originalTuple α (fun i => -(x i + z)) =
            firstBulkFieldTranslation (z.1, -z.2) ∘
              initialEndpoint_originalTuple α (fun i => -x i) := by
          funext i
          simp [initialEndpoint_originalTuple, firstBulkFieldTranslation,
            firstBulkFourierShift, selectedPatchFourierCoord]
          exact add_comm _ _
        rw [he]
        exact vacuumPlanar_ordinaryEnvelope_ordered_translate Q K L M sites y _ _
      alternating := by
        intro n i j hij α x
        exact initialEndpoint_orderedSupport_swap _
          (initialEndpoint_originalTuple α (fun i => -x i)) i j hij
      moment_summable := by
        intro k α j
        have hSigned : anchoredKernelNorm (vacuumPlanarOuterOrdinarySignedEnvelope Q K L M sites y)
            a c ≠ ⊤ := by rwa [vacuumPlanar_ordinaryEnvelope_signedNorm Q K L M sites y]
        have h := ((movingFirstStepReflectAnchored k).summable_iff).mpr
          (initialEndpoint_orderedMoment_summable _ a c hSigned k α j)
        change Summable (fun x : RGAnchoredPositionTuple k =>
          ‖initialEndpoint_orderedSupport _ (initialEndpoint_originalTuple α
            (movingFirstStepReflectAnchored k x).val)‖ * (1 + rgAnchoredTupleLength x) ^ j)
        simpa only [Function.comp_def, movingFirstStepReflectAnchored_length] using h }
  balanced := by
    intro n α hα x
    let v := initialEndpoint_originalTuple α (fun i => -x i)
    change initialEndpoint_orderedSupport _ v = 0
    by_cases hi : Function.Injective v
    · have hS : ¬ InitialEndpointBalancedSupport (Finset.univ.image v) := by
        intro hs
        apply hα
        unfold InitialEndpointBalancedSupport at hs
        rw [Finset.filter_image, Finset.filter_image,
          Finset.card_image_of_injective _ hi, Finset.card_image_of_injective _ hi] at hs
        simpa only [v, initialEndpoint_originalTuple, initialEndpoint_originalColor, Fin.ext_iff,
          Fin.val_zero, Fin.val_one, InfraredBalancedLabels] using hs
      have hdec : @Finset.image (Fin n) FieldOccurrence
          (fun a b => LinearOrder.toDecidableEq a b) v Finset.univ = Finset.univ.image v := by
        ext u
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
      unfold initialEndpoint_orderedSupport
      rw [hdec, vacuumPlanarOuterOrdinarySignedEnvelope,
        vacuumPlanarOuterOrdinaryEnvelope_unbalanced Q K L M sites y _ hS, mul_zero, mul_zero]
    · exact initialEndpoint_orderedSupport_repeated _ _ hi
  fermiPoint := p
  radius := r.val
  radius_pos := r.property
  separated := hp

/-- The lifted ordinary budget has exactly the absolute coefficient
of the original outer envelope in every jet sector. -/
theorem vacuumPlanarOuterOrdinaryInteraction_value_norm
    (a c r : {u : ℝ // 0 < u}) (p : Fin 2 → ℝ × ℝ)
    (hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (p ω) (p ω'))
    (hE : anchoredKernelNorm (vacuumPlanarOuterOrdinaryEnvelope Q K L M sites y) a c ≠ ⊤)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    ‖(vacuumPlanarOuterOrdinaryInteraction Q K L M sites y a c r p hp hE).toJetKernel.value n α x‖ =
      ‖coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
        (vacuumPlanarOuterOrdinaryEnvelope Q K L M sites y) p) n α x‖ := by
  let W := vacuumPlanarOuterOrdinaryInteraction Q K L M sites y a c r p hp hE
  let E := vacuumPlanarOuterOrdinaryEnvelope Q K L M sites y
  let E' := vacuumPlanarOuterOrdinarySignedEnvelope Q K L M sites y
  have h : W.kernel = coefficientRgTorusFirstStepOrderedBulkKernel E' p := by
    funext n a x
    rfl
  simp only [RenormalizedQuasiparticleInteraction.toJetKernel, coefficientRgZeroJetRaw, ← show
    W = vacuumPlanarOuterOrdinaryInteraction Q K L M sites y a c r p hp hE from rfl, h]
  split_ifs
  · simp only [coefficientRgTorusFirstStepOrderedBulkKernel,
      norm_mul, initialEndpoint_orderedSupport_norm]
    unfold E'
    simp only [vacuumPlanarOuterOrdinarySignedEnvelope_norm]
    split_ifs <;> rfl
  · rfl

/-- The ungrouped absolute ordinary envelope incurs the same
engineering bound as the signed endpoint on the selected chart.
The right side uses the original positive output budget. -/
theorem vacuumPlanarOuterOrdinaryInteraction_normAt_le_of_anchored
    (a c r : {u : ℝ // 0 < u}) (p : Fin 2 → ℝ × ℝ)
    (hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (p ω) (p ω'))
    (ε : ConditionalRGDegreeParameter) (s κ : {u : ℝ // 0 < u})
    (η ρ : ℝ) (hs : s.val ≤ 1) (hη : 0 < η)
    (hmargin : 2 * κ.val * Real.sqrt s.val + η ≤ a.val)
    (hc : 4 / ε.val ≤ c.val) (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε.val⁻¹)
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm (firstStepFamilyCanonicalSourceSeriesTerm Q L M K y
          (fun _ => 1) c.val (firstTreeWindowSite sites n) i)
          (firstTreeWindowOutput sites n) a.val root) ≤ B) :
    ∃ hE : anchoredKernelNorm (vacuumPlanarOuterOrdinaryEnvelope Q K L M sites y) a c ≠ ⊤,
      let W := vacuumPlanarOuterOrdinaryInteraction Q K L M sites y a c r p hp hE
      let cap := ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹) * B
      W.toJetKernel.normAt κ.val ρ s.val ≤ cap ∧ W.toJetKernel.FiniteAt κ.val ρ s.val := by
  let E := vacuumPlanarOuterOrdinarySignedEnvelope Q K L M sites y
  have hE : anchoredKernelNorm (vacuumPlanarOuterOrdinaryEnvelope Q K L M sites y) a c ≤ B :=
    (vacuumPlanarOuterOrdinaryWindow_bounds_of_outputBounds Q K L M sites y a c B hB hbound).1
  have hE' : anchoredKernelNorm E a c ≤ B :=
    (vacuumPlanar_ordinaryEnvelope_signedNorm Q K L M sites y a c).trans_le hE
  let W := vacuumPlanarOuterOrdinaryInteraction Q K L M sites y a c r p hp
    (ne_top_of_le_ne_top hB hE)
  refine ⟨ne_top_of_le_ne_top hB hE, ?_⟩
  have hEndpoint := initialEndpoint_norm_le E p ε s κ η a c hs hη hmargin hc
  have hEq := movingFirstStepPhysical_endpointNorm_eq_of_reflectedLattice W E (fun _ _ _ => rfl) ε s κ
  rw [show W.fermiPoint = p from rfl] at hEq
  rw [← hEq] at hEndpoint
  have h := (W.toJetKernel.normAt_le_initialMomentNorm κ.val ρ s.val s.property.le).trans
    ((W.initialMomentNorm_le_endpointNorm ε s κ ρ hρ hρε).trans hEndpoint)
  exact ⟨h.trans (mul_le_mul_right hE' _), h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (hE'.trans_lt hB.lt_top))⟩

end TiltedIsing.Impl.RG.Packet3

