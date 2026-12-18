-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneWindowReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterMarkedOrder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterOrder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterMarkedOrder
import Mathlib.Tactic

/-! # Exact finite-window outer orders of the arbitrary labelled word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Weak51
open scoped FirstSourceGaussianBanach

/-- The signed coefficient of a split original endpoint in a window.
The free edge has one copy. Each label has its own slot even when
several marks designate the same physical edge. -/
@[expose] noncomputable def allWordSplitSourceAmplitude
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (w : LiquidHoneycombWeights) {q : ℕ} (e : Fin q → CoefficientRgEdge) (A : Fin q → ℂ)
    (P : TorusFirstTreesPlanarInput) (fat : Bool) : ℂ :=
  let x := ∑ i, if torusFirstStepSourceEdge (e i) ∈ P.edges then A i else 0
  match P with
  | .inl p => firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (p,fat) * Complex.exp x
  | .inr a => if fat then 0 else rgPlanarBerezinEdgeCoefficient w (fun _ => 1) a.val *
      (Complex.exp x - 1)

/-- The thin and fat amplitudes recombine to the literal original
window amplitude, with its exchange sign. The identity is at every
source value, so it also covers the contact Taylor coefficient. -/
theorem allWord_sum_splitSourceAmplitude
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (w : LiquidHoneycombWeights) {q : ℕ} (e : Fin q → CoefficientRgEdge) (A : Fin q → ℂ)
    (P : TorusFirstTreesPlanarInput) :
    ∑ fat : Bool, (-1 : ℂ)^P.edges.card * allWordSplitSourceAmplitude Q w e A P fat =
      physicalT3PlanarLabelledWindowAmplitude D β ξ w e A P := by
  classical
  let x := ∑ i, if torusFirstStepSourceEdge (e i) ∈ P.edges then A i else 0
  rw [← Finset.mul_sum, Fintype.sum_bool]
  cases P with
  | inl p =>
    change (-1 : ℂ)^_ * (_ * Complex.exp x + _ * Complex.exp x) =
      (-1 : ℂ)^_ * _ * Complex.exp x
    rw [← add_mul]
    have h := firstTreeCanonicalInputCoefficient_add Q w (fun _ => 1) p
    rw [add_comm] at h
    rw [h]
    exact (mul_assoc _ _ _).symm
  | inr a =>
    simp only [allWordSplitSourceAmplitude, physicalT3PlanarLabelledWindowAmplitude,
      TorusFirstTreesPlanarInput.edges, Sum.isRight_inr, TorusFirstTreesPlanarInput.bareCoefficient,
      Sum.elim_inr, Finset.prod_singleton, Finset.card_singleton, Bool.false_eq_true,
      ite_false, ite_true, zero_add, one_mul, pow_one, mul_assoc]

/-- Every signed outer logarithmic order of the original site polynomial
is an exact finite sum of the moving cumulants on its reflected
window. The two colors of the reciprocal exterior weights and the
connected factorial are retained in this equality. -/
theorem allWord_outerOrder_eq_movingTuples
    {I : Type*} {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (heven : ∀ q, K.externalKernel z (-q) = K.externalKernel z q)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {q : ℕ} (e : Fin q → CoefficientRgEdge) (t : Fin q → ℂ)
    (W : Finset HexVertex) {n d m : ℕ} (loc : HexVertex → Fin n) (s : Fin n → Pt)
    (hsite : ∀ x ∈ W, s (loc x) = torusFirstStepModeCoordinates x.1)
    (site : Fin d → Pt) (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m) (r : ℕ) :
    let S := ↥(vacuumPlanarWindowInputs W) × Bool
    let q : S → FirstSourceCombinedInput := fun a => a.1.val.combined a.2
    let coef : S → ℂ := fun a => allWordSplitSourceAmplitude Q K.weights e t a.1.val a.2
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => K.covariance.kernel z (s u - s v)
    let B (u : Fin n) (j : Fin d) :=
      (Real.sqrt C.scale : ℂ) * K.externalKernel z (s u - site j)
    let A (u : Fin n) (j : Fin d) :=
      (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (site j - s u)
    let F := firstStepGaussianLinearGeneratorMap B A
    let E := (externalCovarianceFunctional fast).comp
      (ExteriorAlgebra.map (LinearMap.id.prod (P.comp F))).toLinearMap
    let X := ∑ a ∈ vacuumPlanarWindowInputs W,
      vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ K.weights e t) a
    firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) (r+1) =
      ∑ a : Fin (r+1) → S, (((r+1).factorial : ℂ)⁻¹) •
        ExteriorAlgebra.map P
          (movingFirstSourceCombinedCumulant L M K z 1 (fun j => -site j) (q ∘ a) (coef ∘ a)) := by
  classical
  intro S q coef fast B A F E X
  let split (a : S) := vacuumPlanarWindowInput loc
    (fun Q => (-1 : ℂ)^Q.edges.card * coef a) a.1.val
  let map := ExteriorAlgebra.map (LinearMap.id.prod (P.comp F))
  have hsplit : ∑ a, split a = X := by
    rw [Fintype.sum_prod_type]
    unfold X
    rw [← Finset.sum_coe_sort (vacuumPlanarWindowInputs W)
      (vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ K.weights e t))]
    apply Finset.sum_congr rfl
    intro a _
    unfold split vacuumPlanarWindowInput
    dsimp only [Prod.fst, Prod.snd, coef]
    rw [← Finset.sum_smul, allWord_sum_splitSourceAmplitude Q K.weights e t a.val]
  have hmap : ∑ a, map (split a) = map X := by rw [← map_sum, hsplit]
  have heq (a : Fin (r+1) → S) :
      ExteriorAlgebra.map P
          (movingFirstSourceCombinedCumulant L M K z 1 (fun j => -site j) (q ∘ a) (coef ∘ a)) =
        gaussianCovarianceJointCumulant fast (fun i => map (split (a i))) := by
    have hW (i : Fin (r+1)) : (vacuumPlanarOriginalOuterInput ((q ∘ a) i)).support ⊆ W := by
      rw [show (q ∘ a) i = ((a i).1.val).combined (a i).2 from rfl, vacuumPlanar_original_combined]
      exact (mem_vacuumPlanarWindowInputs W _).mp (a i).1.property
    rw [vacuumPlanarSpatial_outerCumulant_eq_site K z heven L M (q ∘ a) (coef ∘ a)
      W loc s hsite hW site P]
    congr 1
    funext i
    change map (vacuumPlanarWindowInput loc (fun Q => (-1 : ℂ)^Q.edges.card * coef (a i))
      (vacuumPlanarOriginalOuterInput ((a i).1.val.combined (a i).2))) = _
    rw [vacuumPlanar_original_combined]
  simp_rw [heq]
  have ht := firstSourceGaussianTupleCumulant_log_coefficient (m := r+1) fast
    (fun a : S => map (split a))
  rw [hmap] at ht
  refine Eq.trans ?_ ht.symm
  congr 1
  apply PowerSeries.ext
  intro k
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, E, map, map_pow]

private theorem allWord_scatterSource
    {q : ℕ} (e : Fin q → CoefficientRgEdge) (t : Fin q → ℂ) (edge : HexVertex × HexVertex) :
    let E := Finset.univ.image e
    let A (j : E) := ∑ i, if e i = j.val then t i else 0
    (∑ j : E, if torusFirstStepSourceEdge j.val = edge then A j else 0) =
      ∑ i, if torusFirstStepSourceEdge (e i) = edge then t i else 0 := by
  classical
  intro E A
  calc
    _ = ∑ j : E, ∑ i, if torusFirstStepSourceEdge j.val = edge then
          (if e i = j.val then t i else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : torusFirstStepSourceEdge j.val = edge <;> simp [A,h]
    _ = ∑ i, ∑ j : E, if torusFirstStepSourceEdge j.val = edge then
          (if e i = j.val then t i else 0) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      let j : E := ⟨e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      rw [Finset.sum_eq_single j]
      · simp [j]
      · intro k _ hk
        have hne : e i ≠ k.val := fun h => hk (Subtype.ext h.symm)
        simp [hne]
      · simp

/-- On the same original endpoint, the split coefficient in the
window polynomial is the vertex coefficient after adding
the labelled amplitudes on coincident edges. The zero copy of
a free endpoint is discarded before the tuple sum. -/
theorem allWord_splitSourceAmplitude_eq_moving
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (w : LiquidHoneycombWeights) {q : ℕ} (e : Fin q → CoefficientRgEdge) (t : Fin q → ℂ)
    (P : TorusFirstTreesPlanarInput) (fat : Bool) :
    let E := Finset.univ.image e
    let A (j : E) := ∑ i, if e i = j.val then t i else 0
    allWordSplitSourceAmplitude Q w e t P fat =
      if P.isRight && fat then 0 else movingFirstSourceCoefficient Q w E A (P.combined fat) := by
  classical
  intro E A
  let B (edge : HexVertex × HexVertex) :=
    ∑ j : E, if torusFirstStepSourceEdge j.val = edge then A j else 0
  have hB (edge : HexVertex × HexVertex) :
      B edge = ∑ i, if torusFirstStepSourceEdge (e i) = edge then t i else 0 :=
    allWord_scatterSource e t edge
  cases P with
  | inl p =>
    let x := ∑ i, if torusFirstStepSourceEdge (e i) ∈ rgPlanarPatternEdges p then t i else 0
    change firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (p,fat) * Complex.exp x =
      rgPlanarPatternSourceMultiplier p B * firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (p,fat)
    rw [mul_comm, rgPlanarPatternSourceMultiplier, ← Complex.exp_sum]
    have hs : (∑ edge ∈ rgPlanarPatternEdges p, B edge) = x := by
      simp_rw [hB]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : torusFirstStepSourceEdge (e i) ∈ rgPlanarPatternEdges p
      · rw [ite_eq_left hi, Finset.sum_eq_single (torusFirstStepSourceEdge (e i))]
        · simp
        · intro b _ hb
          exact ite_eq_right hb.symm
        · exact fun h => (h hi).elim
      · rw [ite_eq_right hi]
        apply Finset.sum_eq_zero
        intro b hb
        apply ite_eq_right
        intro he
        exact hi (he.symm ▸ hb)
    rw [hs]
  | inr p =>
    cases fat
    · let j := TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge p
      have hj : torusFirstStepSourceEdge j = p.val := by
        have hb : blackVertex p.val.1.1 = p.val.1 := Prod.ext rfl p.property.2.symm
        have hw := lozengeNeighbor_edgeOrientation p.property.1
        rw [← hb] at hw
        exact Prod.ext hb (by
          simpa [j, TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge, torusFirstStepSourceEdge,
            lozengeNeighbor, hb, p.property.2] using hw)
      have hx : (∑ i, if torusFirstStepSourceEdge (e i) ∈
          TorusFirstTreesPlanarInput.edges (Sum.inr p) then t i else 0) = movingSourceExtend E A j := by
        rw [← movingSource_edgeSource_apply E A j]
        change _ = B (torusFirstStepSourceEdge j)
        rw [hj,hB]
        simp only [TorusFirstTreesPlanarInput.edges, Finset.mem_singleton]
      simp only [allWordSplitSourceAmplitude, Bool.false_eq_true, ite_false,
        Sum.isRight_inr, Bool.true_and, hx]
      change _ = if j ∈ E then firstSourceFreeCoefficient w (fun _ => 1)
          (movingSourceExtend E A) j else 0
      rw [firstSourceFreeCoefficient]
      rw [show (blackVertex j.1, whiteVertex (honeycombNeighborCoord j.1 j.2)) = p.val from hj]
      by_cases hm : j ∈ E
      · rw [ite_eq_left hm]
      · simp [movingSourceExtend, hm]
    · rfl

/-- The finite outer order at arbitrary labelled source length is an exact
sum of the moving source polynomials on the original supported tuples.
A free vertex has one label and the extra Boolean copy has coefficient zero. -/
theorem allWord_outerOrder_eq_markedWindow
    {I : Type*} {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (heven : ∀ q, K.externalKernel z (-q) = K.externalKernel z q)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {q : ℕ} (e : Fin q → CoefficientRgEdge) (t : Fin q → ℂ)
    (W : Finset HexVertex) {n d m : ℕ} (loc : HexVertex → Fin n) (s : Fin n → Pt)
    (hsite : ∀ x ∈ W, s (loc x) = torusFirstStepModeCoordinates x.1)
    (site : Fin d → Pt) (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m) (r : ℕ) :
    let J := Finset.univ.image e
    let A (j : J) := ∑ i, if e i = j.val then t i else 0
    let fits (q : FirstSourceCombinedInput) :=
      firstTreePatchSupport (firstSourceCombinedData L M q).2.2 ⊆ W.image firstTreePatchVertexEquiv
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => K.covariance.kernel z (s u - s v)
    let B (u : Fin n) (j : Fin d) :=
      (Real.sqrt C.scale : ℂ) * K.externalKernel z (s u - site j)
    let W' (u : Fin n) (j : Fin d) :=
      (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (site j - s u)
    let F := firstStepGaussianLinearGeneratorMap B W'
    let E := (externalCovarianceFunctional fast).comp
      (ExteriorAlgebra.map (LinearMap.id.prod (P.comp F))).toLinearMap
    let X := ∑ q ∈ vacuumPlanarWindowInputs W,
      vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ K.weights e t) q
    firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) (r+1) =
      ∑' a : Fin (r+1) → FirstSourceCombinedInput,
        if ∀ v, fits (a v) then ExteriorAlgebra.map P
          (movingFirstSourceSeriesTerm Q L M K z J A (fun j => -site j) ⟨r,a⟩) else 0 := by
  classical
  intro J A fits fast B W' F E X
  let S := ↥(vacuumPlanarWindowInputs W) × Bool
  let q (a : S) := a.1.val.combined a.2
  let c (a : S) := allWordSplitSourceAmplitude Q K.weights e t a.1.val a.2
  let row (a : Fin (r+1) → S) :=
    (((r+1).factorial : ℂ)⁻¹) • ExteriorAlgebra.map P
      (movingFirstSourceCombinedCumulant L M K z 1 (fun j => -site j) (q ∘ a) (c ∘ a))
  let supported := {a : FirstSourceCombinedInput // fits a}
  let ins (a : supported) : S :=
    (⟨vacuumPlanarOriginalOuterInput a.val, (mem_vacuumPlanarWindowInputs W _).mpr
      ((vacuumPlanarOuterPatch_fits_iff L M a.val W).mp a.property)⟩, vacuumPlanarSpatial_outerTag a.val)
  have hq (a : supported) : q (ins a) = a.val := vacuumPlanarSpatial_outerTag_inverse a.val
  have hi : Function.Injective ins := fun a b h => Subtype.ext
    ((hq a).symm.trans ((congrArg q h).trans (hq b)))
  letI supportedFinite : Finite supported := Finite.of_injective ins hi
  letI supportedFintype : Fintype supported := Fintype.ofFinite supported
  let insTuple (a : Fin (r+1) → supported) : Fin (r+1) → S := ins ∘ a
  have hiTuple : Function.Injective insTuple := fun a b h =>
    funext fun v => hi (congrFun h v)
  have hbad (a : S) (ha : a ∉ Set.range ins) : c a = 0 := by
    have hf : fits (q a) := (vacuumPlanarOuterPatch_fits_iff L M (q a) W).mpr (by
      change (vacuumPlanarOriginalOuterInput (a.1.val.combined a.2)).support ⊆ W
      rw [vacuumPlanar_original_combined]
      exact (mem_vacuumPlanarWindowInputs W _).mp a.1.property)
    have hs : (ins ⟨q a,hf⟩).1 = a.1 := Subtype.ext
      (vacuumPlanar_original_combined a.1.val a.2)
    have ht : (ins ⟨q a,hf⟩).2 ≠ a.2 := fun h => ha ⟨⟨q a,hf⟩, Prod.ext hs h⟩
    rcases a with ⟨⟨p,hp⟩,b⟩
    cases p with
    | inl p => exact (ht rfl).elim
    | inr p =>
      cases b
      · exact (ht rfl).elim
      · rfl
  have hzero (a : Fin (r+1) → S)
      (ha : a ∉ Finset.univ.image insTuple) : row a = 0 := by
    have hmiss : ∃ v, a v ∉ Set.range ins := by
      by_contra! h
      choose b hb using h
      exact ha (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, funext hb⟩)
    obtain ⟨v,hv⟩ := hmiss
    have hprod : ∏ i, (c ∘ a) i = 0 := Finset.prod_eq_zero (Finset.mem_univ v) (hbad _ hv)
    unfold row
    rw [movingFirstSourceCombinedCumulant_coefficient, hprod, zero_smul, map_zero, smul_zero]
  have hterm (a : Fin (r+1) → supported) :
      row (insTuple a) = ExteriorAlgebra.map P
        (movingFirstSourceSeriesTerm Q L M K z J A (fun j => -site j) ⟨r,fun v => (a v).val⟩) := by
    have hc (u : supported) : c (ins u) = movingFirstSourceCoefficient Q K.weights J A u.val := by
      have heq := allWord_splitSourceAmplitude_eq_moving Q K.weights e t
        (vacuumPlanarOriginalOuterInput u.val) (vacuumPlanarSpatial_outerTag u.val)
      change allWordSplitSourceAmplitude Q K.weights e t
        (vacuumPlanarOriginalOuterInput u.val) (vacuumPlanarSpatial_outerTag u.val) = _
      rw [heq, vacuumPlanarSpatial_outerTag_inverse]
      cases u.val <;> rfl
    have hq' : q ∘ insTuple a = fun v => (a v).val := funext fun v => hq (a v)
    have hc' : c ∘ insTuple a = fun v => movingFirstSourceCoefficient Q K.weights J A (a v).val :=
      funext fun v => hc (a v)
    unfold row movingFirstSourceSeriesTerm
    rw [hq', hc', map_smul]
    rfl
  have ho := allWord_outerOrder_eq_movingTuples Q K z heven L M e t
    W loc s hsite site P r
  change firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) (r+1) = ∑ a, row a at ho
  rw [ho, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image insTuple))
    (fun a _ ha => hzero a ha), Finset.sum_image hiTuple.injOn]
  simp only [hterm]
  let allowed := {a : Fin (r+1) → FirstSourceCombinedInput // ∀ v, fits (a v)}
  let reindex : (Fin (r+1) → supported) ≃ allowed :=
    ⟨fun a => ⟨fun v => (a v).val,fun v => (a v).property⟩,
      fun a v => ⟨a.val v,a.property v⟩, fun _ => rfl, fun _ => rfl⟩
  let f (a : Fin (r+1) → FirstSourceCombinedInput) :=
    ExteriorAlgebra.map P (movingFirstSourceSeriesTerm Q L M K z J A (fun j => -site j) ⟨r,a⟩)
  calc
    _ = ∑' a : allowed, f a.val := by rw [← reindex.tsum_eq, tsum_fintype]; rfl
    _ = _ := by
      let allowedSet : Set (Fin (r+1) → FirstSourceCombinedInput) := {a | ∀ v, fits (a v)}
      have ha : (∑' a : allowed, f a.val) = ∑' a, allowedSet.indicator f a :=
        tsum_subtype allowedSet f
      rw [ha]
      apply tsum_congr
      intro a
      by_cases h : ∀ v, fits (a v)
      · rw [Set.indicator_of_mem (show a ∈ allowedSet from h), ite_eq_left h]
      · rw [Set.indicator_of_notMem (show a ∉ allowedSet from h), ite_eq_right h]

end TiltedIsing.Impl.RG.Packet3

