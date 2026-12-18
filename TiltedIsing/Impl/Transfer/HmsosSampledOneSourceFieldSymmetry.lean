-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceDerivative
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceKernel
public import TiltedIsing.Impl.RG.CoefficientRgSourceFirstStepTie
import TiltedIsing.Impl.RG.MovingFirstIntegrationSignedKernel
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import TiltedIsing.Impl.RG.RenormalizedTreePhysicalLocalization
import Mathlib.Tactic

/-! # Charge and exterior sign of the physical source field -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped BigOperators

/-- Permutation sign and charge support of a raw field coefficient. -/
@[expose] def SourceRGRawExteriorField (U : SourceRGRawKernel) : Prop :=
  (∀ n α x (π : Equiv.Perm (Fin n)),
    U n (α ∘ π) (x ∘ π) = (π.sign : ℂ) * U n α x) ∧
  (∀ n α x, (∑ i, jetKernelOneStepColorCharge (α i)) ≠ 0 → U n α x = 0)

set_option backward.isDefEq.respectTransparency false in
/-- The actual signed color contraction preserves charge and has the
exterior sign even before its absolute estimates are imposed. -/
theorem sourceRGRawColorContraction_exteriorField_of_slots
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (U : Fin r → SourceRGRawKernel)
    (hU : ∀ l, SourceRGRawExteriorField (U l)) :
    SourceRGRawExteriorField (sourceRGRawColorContraction g r d U) := by
  classical
  let A : (i : Fin r) → (Fin (d.family.words i).length → JetLeg) →
      (Fin (d.family.words i).length → ℤ × ℤ) → ℂ := sourceRGRawMaskedInput d.family d.mask U
  let C : (Fin d.external → JetLeg) → (Fin d.external → ℤ × ℤ) → ℂ :=
    jetKernelOneStepAlternatingContraction d.family g.value A
  refine ⟨?_, ?_⟩
  · intro n α x π
    change sourceRGRawSector C n (α ∘ π) (x ∘ π) = (π.sign : ℂ) * sourceRGRawSector C n α x
    by_cases hn : n = d.external
    · subst n
      rw [sourceRGRawSector, dite_eq_left rfl, sourceRGRawSector, dite_eq_left rfl]
      exact jetKernelOneStepAlternating_comp _ α x π
    · simp only [sourceRGRawSector, dite_eq_right hn, mul_zero]
  · intro n α x hα
    change sourceRGRawSector C n α x = 0
    by_cases hn : n = d.external
    · subst n
      rw [sourceRGRawSector, dite_eq_left rfl]
      change jetKernelOneStepAlternating _ α x = 0
      apply jetKernelOneStepAlternating_charge_support _ jetKernelOneStepColorCharge _ _ _ hα
      intro b y hb
      letI : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
      have hA i a z (hz : A i a z ≠ 0) : ∑ l, jetKernelOneStepColorCharge (a l) = 0 := by
        by_contra hc
        exact hz (by simp [A, sourceRGRawMaskedInput, (hU i).2 _ a z hc])
      have hzero : jetKernelOneStepContraction d.family g.value A b y = 0 :=
        jetKernelOneStepContraction_charge_support d.family
          (fun i => (d.length i).symm ▸ d.even i) g.value jetKernelOneStepColorCharge g.color A hA b y hb
      change jetKernelOneStepDatumNormalization d.family *
        jetKernelOneStepContraction d.family g.value A b y = 0
      rw [hzero, mul_zero]
    · simp only [sourceRGRawSector, dite_eq_right hn]

private theorem sourceRawExterior_gaussianStep
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceRGRawKernel)
    (hU : SourceRGRawExteriorField U) : SourceRGRawExteriorField (sourceRGRawGaussianStep g U) := by
  have ha r (d : JetKernelOneStepColorDatum r) :=
    sourceRGRawColorContraction_exteriorField_of_slots g d (fun _ => U) (fun _ => hU)
  refine ⟨?_, ?_⟩
  · intro n α x π
    unfold sourceRGRawGaussianStep
    simp_rw [hU.1 n α x π, fun z : JetKernelOneStepCanonicalSelfIndex =>
      (ha 1 z.datum).1 n α x π, fun r d => (ha (r + 2) d).1 n α x π]
    simp only [mul_left_comm (_ : ℂ) (π.sign : ℂ), tsum_mul_left, mul_add]
  · intro n α x hα
    simp only [sourceRGRawGaussianStep, hU.2 n α x hα, fun z : JetKernelOneStepCanonicalSelfIndex =>
      (ha 1 z.datum).2 n α x hα, fun r d => (ha (r + 2) d).2 n α x hα,
      mul_zero, tsum_zero, add_zero]

private theorem sourceRawExterior_of_jetKernel {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) :
    SourceRGRawExteriorField K.value :=
  ⟨K.antisymmetric, fun n α x h => K.support n α
    (fun hn => h ((jetKernelOneStep_balanced_iff_charge α).mp hn.2.2)) x⟩

/-- Charge and exterior sign propagate on the literal source-field
recursion, before taking the directional derivative. -/
theorem sourceRGSourceFieldDifference_exteriorField_of_initial
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (h₀ : ∀ A, SourceRGRawExteriorField (δ₀ A)) (j : ℕ) (A : CoefficientRgFiniteSource F) :
    SourceRGRawExteriorField (sourceRGSourceFieldDifference D shells H V₀ δ₀ j A) := by
  induction j with
  | zero => exact h₀ A
  | succ j ih =>
    let V := sourceRGSourceFreeInput D shells H V₀ j
    let U := sourceRGSourceFieldDifference D shells H V₀ δ₀ j A
    let g := sourceRGPairing D shells j
    have hV := sourceRawExterior_of_jetKernel V
    have hU : SourceRGRawExteriorField U := ih
    have hW : SourceRGRawExteriorField (sourceRGRawAdd V.value U) := by
      refine ⟨fun n α x π => ?_, fun n α x h => ?_⟩
      · simp only [sourceRGRawAdd, hV.1 n α x π, hU.1 n α x π, mul_add]
      · simp only [sourceRGRawAdd, hV.2 n α x h, hU.2 n α x h, add_zero]
    have hv := sourceRawExterior_gaussianStep g V.value hV
    have hw := sourceRawExterior_gaussianStep g (sourceRGRawAdd V.value U) hW
    refine ⟨fun n α x π => ?_, fun n α x h => ?_⟩
    · change (H.normalization j)⁻¹ ^ (n / 2) *
          (sourceRGRawGaussianStep g (sourceRGRawAdd V.value U) n (α ∘ π) (x ∘ π) -
            sourceRGRawGaussianStep g V.value n (α ∘ π) (x ∘ π)) = _
      rw [hw.1, hv.1, ← mul_sub, mul_left_comm]
      rfl
    · change (H.normalization j)⁻¹ ^ (n / 2) *
          (sourceRGRawGaussianStep g (sourceRGRawAdd V.value U) n α x -
            sourceRGRawGaussianStep g V.value n α x) = 0
      rw [hw.2 n α x h, hv.2 n α x h, sub_self, mul_zero]

/-- Exact charge and exterior sign pass to the directional derivative
of the field along any source direction. -/
theorem sourceRGRawOneSource_exteriorField_of_values
    {F : Finset CoefficientRgEdge} (δ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (hδ : ∀ A, SourceRGRawExteriorField (δ A)) :
    SourceRGRawExteriorField (sourceRGRawOneSource δ a) := by
  refine ⟨fun n α x π => ?_, fun n α x h => ?_⟩
  · unfold sourceRGRawOneSource
    simp_rw [fun t : ℂ => (hδ (t • a)).1 n α x π]
    exact deriv_const_mul_field _
  · unfold sourceRGRawOneSource
    simp_rw [fun t : ℂ => (hδ (t • a)).2 n α x h]
    exact deriv_const _ _

private theorem sourceMovingFullVector_colourScale
    {ι V : Type*} [Fintype V] [LinearOrder V]
    {C : FirstStepFamilyConstants} {n q : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (q v)) (K : FirstStepFamilyData ι C)
    (y : ι) (site : Fin d → ℤ × ℤ) (t : ℂ) (x : FirstTreePatchLabel n) :
    initialEndpoint_totalColourMap (Fintype.card (Σ v, Fin (n v))) d t
      (firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S K y 1 site) x) =
      (if x.2 then t else t⁻¹) •
        firstTreePatchFullVector (firstStepFamilyPatchOriginalExternal S K y 1 site) x := by
  rcases x with ⟨⟨v,i⟩,b⟩
  cases b <;>
    simp only [initialEndpoint_totalColourMap, firstTreePatchFullVector,
      firstStepFamilyPatchOriginalExternal, Bool.false_eq_true, ite_false, ite_true,
      LinearMap.prodMap_apply, gaussianDiagonalScale_black, gaussianDiagonalScale_white,
      initialEndpoint_twoColour_scale, Prod.smul_mk]
  all_goals
    congr 1
    funext j
    simp only [firstTreeTwoColourVector, Pi.smul_apply, smul_eq_mul]
    generalize Fin.cast (two_mul d) j = z
    refine Fin.addCases (fun i => ?_) (fun i => ?_) z
    · simp only [Fin.append_left, mul_zero]
    · simp only [Fin.append_right, mul_zero]

private theorem sourceField_list_prod_scalars {A : Type*} {Y : Type*} [Ring Y] [Algebra ℂ Y]
    (l : List A) (s : A → ℂ) (v : A → Y) :
    (l.map (fun x => s x • v x)).prod = (l.map s).prod • (l.map v).prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

/-- At positive source degree, the actual combined cumulant still
contains equally many black and white generators at each bare
endpoint. Gauge invariance eliminates all unbalanced output words
(Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem movingFirstSourceUnitTerm_unbalanced
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (y : ι)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) (U : Finset (Fin (2 * d)))
    (hU : (U.filter (fun j => j.val < d)).card ≠ (U.filter (fun j => ¬ j.val < d)).card) :
    (monomialBasis d).coord U (movingFirstSourceUnitTerm L T K y site i) = 0 := by
  unfold movingFirstSourceUnitTerm
  rw [map_smul]
  suffices h : (monomialBasis d).coord U
      (movingFirstSourceCombinedCumulant L T K y 1 site i.2 1) = 0 by rw [h, smul_zero]
  apply initialEndpoint_coordinate_eq_zero_of_unbalanced _ _ U hU
  unfold movingFirstSourceCombinedCumulant
  dsimp only
  rw [← initialEndpoint_cumulant_colourMap _ 2 (by norm_num)]
  congr 1
  funext v
  rw [map_smul, map_list_prod, List.map_map]
  simp only [Function.comp_def, ExteriorAlgebra.map_apply_ι, sourceMovingFullVector_colourScale, map_smul]
  rw [sourceField_list_prod_scalars]
  have hp := ((firstSourceCombinedWord_perm L T (i.2 v)).map
    (fun x => if x.2 then (2 : ℂ) else (2 : ℂ)⁻¹)).prod_eq
  simp only [List.map_append, List.map_ofFn, List.prod_append, List.prod_ofFn, Function.comp_def,
    ite_true, Bool.false_eq_true, ite_false, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_pow] at hp
  rw [hp, one_smul]

/-- The moving first-step Taylor coefficients vanish on unbalanced
physical supports, uniformly over all allowed source multi-indices. -/
theorem movingFirstStepBulkKernel_unbalanced
    [LinearOrder FieldOccurrence] {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ))
    (y : ι) (S : Finset FieldOccurrence) (hS : ¬ InitialEndpointBalancedSupport S)
    (m : CoefficientRgFirstStepPlanarMultiIndex) :
    movingFirstStepBulkKernel Q K L T sites y S m = 0 := by
  classical
  unfold movingFirstStepBulkKernel
  split_ifs with hm hphysical
  · exact movingFirstStepSignedKernel_unbalanced Q K L T 1 sites y S hS
  · let d := firstTreeSupportWindowSize sites S
    let U := firstTreeWindowLabels sites d S
    have him : U.image (firstTreeWindowOutput sites d) = S :=
      firstTreeWindowLabels_image sites d S (firstTreePhysicalSupport_subset_window sites S hphysical)
    have hc₀ := initialEndpoint_window_colourCount sites d U 0
    have hc₁ := initialEndpoint_window_colourCount sites d U 1
    rw [him] at hc₀ hc₁
    have hfilter (b : Fin 4) (v : FieldOccurrence) : v.1 = b ↔ v.1.val = b.val := Fin.ext_iff
    have hu : (U.filter (fun j => j.val < d)).card ≠
        (U.filter (fun j => ¬ j.val < d)).card := by
      intro he
      apply hS
      unfold InitialEndpointBalancedSupport
      simpa only [Fin.isValue, Fin.val_zero, Fin.val_one, ite_true, ite_false,
        Nat.one_ne_zero, hfilter] using hc₀.trans (he.trans hc₁.symm)
    change initialEndpoint_supportSign sites S * (∑' i : FirstTreeInputTupleIndex FirstSourceCombinedInput,
      movingSourceTupleTaylor Q K.weights m i * (monomialBasis d).coord U
        (movingFirstSourceUnitTerm L T K y (firstTreeWindowSite sites d) i)) = 0
    simp only [movingFirstSourceUnitTerm_unbalanced K y L T _ _ U hu, mul_zero, tsum_zero]
  · rfl

set_option backward.isDefEq.respectTransparency false in
/-- Charge and exterior sign of the initial physical field follow from
its moving Taylor coefficients and the exact signed ordered lift. -/
theorem coefficientRgFirstStepSourceField_exteriorField_of_balancedSupports
    [LinearOrder FieldOccurrence] (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (p : Fin 2 → ℝ × ℝ) {F : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource F)
    (hw : ∀ S, ¬ InitialEndpointBalancedSupport S → ∀ m, w S m = 0) :
    SourceRGRawExteriorField (coefficientRgFirstStepSourceField w p A) := by
  classical
  refine ⟨?_, ?_⟩
  · intro n α x π
    let P := coefficientRgFirstStepSourcePart w A
    have he : (2 ≤ n ∧ ∀ i, ((α ∘ π) i).2 = JetMultiIndex.zero) ↔
        (2 ≤ n ∧ ∀ i, (α i).2 = JetMultiIndex.zero) := by
      refine and_congr_right fun _ => ⟨fun h i => ?_, fun h i => h (π i)⟩
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (π.symm i)
    simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, he]
    split_ifs
    · let a := fun i => (α i).1
      let v := initialEndpoint_originalTuple a (fun i => -x i)
      change initialEndpoint_orderedSupport P (v ∘ π) *
          infraredFermiPhase p (fun i => a (π i)) (fun i => x (π i)) =
        (π.sign : ℂ) * (initialEndpoint_orderedSupport P v * infraredFermiPhase p a x)
      rw [initialEndpoint_orderedSupport_reindex, infraredFermiPhase_reindex, mul_assoc]
    · simp
  · intro n α x hα
    unfold coefficientRgFirstStepSourceField coefficientRgZeroJetRaw
    split_ifs
    · let a := fun i => (α i).1
      let v := initialEndpoint_originalTuple a (fun i => -x i)
      let P := coefficientRgFirstStepSourcePart w A
      change initialEndpoint_orderedSupport P v * infraredFermiPhase p a x = 0
      suffices hz : initialEndpoint_orderedSupport P v = 0 by rw [hz, zero_mul]
      by_cases hi : Function.Injective v
      · have hS : ¬ InitialEndpointBalancedSupport (Finset.univ.image v) := by
          intro hs
          apply hα
          apply (jetKernelOneStep_balanced_iff_charge α).mp
          unfold InitialEndpointBalancedSupport at hs
          rw [Finset.filter_image, Finset.filter_image,
            Finset.card_image_of_injective _ hi, Finset.card_image_of_injective _ hi] at hs
          simpa only [v, a, initialEndpoint_originalTuple, initialEndpoint_originalColor, Fin.ext_iff,
            Fin.val_zero, Fin.val_one, InfraredBalancedLabels] using hs
        have hdec : @Finset.image (Fin n) FieldOccurrence
            (fun a b => LinearOrder.toDecidableEq a b) v Finset.univ = Finset.univ.image v := by
          ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
        unfold initialEndpoint_orderedSupport
        rw [hdec]
        have hP : P (Finset.univ.image v) = 0 := by
          unfold P coefficientRgFirstStepSourcePart
          simp only [hw _ hS, zero_mul, ite_self, tsum_zero]
        rw [hP, mul_zero]
      · exact initialEndpoint_orderedSupport_repeated _ _ hi
    · rfl

end TiltedIsing.Impl.RG
