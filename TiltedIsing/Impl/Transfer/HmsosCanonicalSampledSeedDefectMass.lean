-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRegularSummation
public import TiltedIsing.Impl.RG.TorusFirstStepImageLegBudgets
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRootComparison
import TiltedIsing.Impl.RG.TorusFirstStepImageTorusMass
import TiltedIsing.Impl.RG.FirstTreesPatternRooting
import Mathlib.Tactic

/-! # Absolute mass of the signed regular ultraviolet defect -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG
open scoped Classical ENNReal

/-- Sum a positive-degree regular ultraviolet comparison over retained
coordinates, histories and labelled inputs. The local bound is for the
joint sum of the absolute signed differences at each input tuple.
The rooted source leg and the size reserve pay the incidence factor once
per tuple, including tuples with free-source inputs. No sum over torus
translations of the root enters the constant (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSeedDefectMass_le_of_rootedRows
    {T : RGTorusShape} (E : Finset CoefficientRgEdge) (a : ℝ)
    (outputs : Finset (Finset (Fin (2 * torusFirstStepSiteCount T))))
    (H : ↥(hmsosSampledUVRegularTorusSet T E a) → Type*) [∀ i, Fintype (H i)]
    (torus plane : ∀ i, H i → Finset (Fin (2 * torusFirstStepSiteCount T)) → ℂ)
    (cost : Finset (Fin (2 * torusFirstStepSiteCount T)) → ℝ≥0∞)
    (activity : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) →
      ℝ≥0∞)
    (edge : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hsymm : ∀ x z, edge x z = edge z x)
    {η δ rate : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ) (hrate : 0 ≤ rate) :
    let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let support := torusFirstTreesInputSupport (T := T) (F := S)
    let marks := E.image (fun e => quotientHex (rgPeriodLattice T.basis)
      (torusFirstStepSourceEdge e).1)
    let leg x : ℝ≥0∞ := if x ∈ marks then 1 else 0
    let mass (i : HmsosSampledUVTorusTuple T E) :=
      (ENNReal.ofReal (((i.1 + 1 : ℕ) : ℝ) * E.card + 2) *
        firstTreePatternTupleWeight support activity edge i.2 *
        ∑ v, ∑ x ∈ support (i.2 v), leg x) / ((i.1 + 1).factorial : ℝ≥0∞)
    (∀ x, firstTreePatternSeries support
      (fun p => ENNReal.ofReal (Real.exp (η * (support p).card)) * activity p)
      edge x ≤ ENNReal.ofReal δ) →
    (∀ i, (∑ U ∈ outputs, cost U * ∑ h, ENNReal.ofReal ‖torus i h U - plane i h U‖) ≤
      ENNReal.ofReal rate * mass i.val) →
    (∑ U ∈ outputs, cost U * ∑' i, ∑ h, ENNReal.ofReal ‖torus i h U - plane i h U‖) ≤
      ENNReal.ofReal (rate * (((E.card : ℝ) / η + 2) * (δ * E.card))) := by
  intro S support marks leg mass hroot hlocal
  have hleg : (∑' x, leg x) ≤ (E.card : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := marks)]
    · simpa [leg] using (show (marks.card : ℝ≥0∞) ≤ (E.card : ℝ≥0∞) by
        exact_mod_cast (Finset.card_image_le : marks.card ≤ E.card))
    · intro x hx
      simp [leg, hx]
  have hnonempty (p : TorusFirstTreesInput T S) : (support p).Nonempty := by
    cases p with
    | inl P =>
      obtain ⟨e, he⟩ := P.property.1
      exact ⟨_, Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_insert_self _ _⟩⟩
    | inr e => exact ⟨_, Finset.mem_insert_self _ _⟩
  have hrooted :=
    hmsosSampledUVSourceIncidence_rootedSeries_le support hnonempty activity edge hsymm leg
      E hη (ENNReal.ofReal δ) hroot
  have hmass : (∑' i : ↥(hmsosSampledUVRegularTorusSet T E a), mass i.val) ≤
      ENNReal.ofReal ((E.card : ℝ) / η + 2) * (ENNReal.ofReal δ * (E.card : ℝ≥0∞)) := by
    refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective mass).trans ?_
    change (∑' i : HmsosSampledUVTorusTuple T E, mass i) ≤ _
    rw [ENNReal.tsum_sigma']
    simpa only [mass, div_eq_mul_inv, ENNReal.tsum_mul_right] using
      hrooted.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hleg bot_le) bot_le)
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine (ENNReal.tsum_le_tsum hlocal).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hmass bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_natCast E.card, ← ENNReal.ofReal_mul hδ,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hrate]

/-- Read the signed coefficient defect after summing the labels and the
connected input tuples. Absolute mass of the finer comparison gives absolute
convergence of the difference, and the finite exterior-coordinate sum keeps
the same bound (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSeedDegreeMass_le_of_signedRows
    {I O : Type*} (outputs : Finset O) (H : I → Type*) [∀ i, Fintype (H i)]
    (torus plane : ∀ i, H i → O → ℂ) (weight : O → ℝ)
    (hweight : ∀ U ∈ outputs, 0 < weight U)
    {B : ℝ} (hB : 0 ≤ B)
    (hmass : (∑ U ∈ outputs, ENNReal.ofReal (weight U) *
      ∑' i, ∑ h, ENNReal.ofReal ‖torus i h U - plane i h U‖) ≤ ENNReal.ofReal B) :
    (∀ U ∈ outputs, Summable (fun i => ‖∑ h, (torus i h U - plane i h U)‖)) ∧
    (∑ U ∈ outputs, weight U * ‖∑' i, ∑ h, (torus i h U - plane i h U)‖) ≤ B := by
  classical
  let D (U : O) (i : I) := ∑ h, (torus i h U - plane i h U)
  let M (U : O) := ENNReal.ofReal (weight U) * ∑' i, ∑ h,
    ENNReal.ofReal ‖torus i h U - plane i h U‖
  have hM (U : O) (hU : U ∈ outputs) : M U ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (f := M) (fun _ _ => bot_le) hU).trans hmass)
  have hsum (U : O) (hU : U ∈ outputs) : Summable (fun i => weight U * ‖D U i‖) ∧
      ENNReal.ofReal (∑' i, weight U * ‖D U i‖) ≤ M U := by
    have hb : (∑' i, ENNReal.ofReal (weight U * ‖D U i‖)) ≤ M U := by
      unfold M
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro i
      rw [ENNReal.ofReal_mul (hweight U hU).le]
      apply mul_le_mul_of_nonneg_left _ bot_le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    obtain ⟨h, ht⟩ := torusFirstStep_summable_of_ofReal_le
      (fun i => mul_nonneg (hweight U hU).le (norm_nonneg _)) (hM U hU) hb
    refine ⟨h, ?_⟩
    calc
      _ ≤ ENNReal.ofReal (M U).toReal := ENNReal.ofReal_le_ofReal ht
      _ = M U := ENNReal.ofReal_toReal (hM U hU)
  have hs (U : O) (hU : U ∈ outputs) : Summable (fun i => ‖D U i‖) := by
    have h := ((hsum U hU).1).mul_left (weight U)⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ (hweight U hU).ne', one_mul] using h
  refine ⟨hs, ?_⟩
  have hnonneg (U : O) (hU : U ∈ outputs) : 0 ≤ weight U * ‖∑' i, D U i‖ :=
    mul_nonneg (hweight U hU).le (norm_nonneg _)
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [ENNReal.ofReal_sum_of_nonneg hnonneg]
  refine (Finset.sum_le_sum fun U hU => ?_).trans hmass
  apply le_trans _ (hsum U hU).2
  rw [tsum_mul_left]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hs U hU)) (hweight U hU).le)

/-- At one labelled selected history, sum the physical outgoing
image masses before summing the histories. Each output assignment has
just one exterior support, so no volume or permutation factor enters.
The estimate uses the same projected external columns as the signed
history comparison (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRetainedImageBudget_le
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {r n : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (sites : ℕ ≃ HexCoord) (a : ℝ) (ha : 0 ≤ a)
    (hs : Summable fun z => firstIntegrationSpatialWeight a z *
      ‖firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) 0 z‖)
    (slot : Fin n → FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (outputs : Finset (Finset (Fin (2 * torusFirstStepSiteCount T)))) :
    let O := Fin (2 * torusFirstStepSiteCount T)
    let mass (j : Fin n) (u : O) :=
      torusFirstStepExternalImageMassAt T L M D y (1 / Real.sqrt D.cutoff.d.val)
        (1 * Real.sqrt D.cutoff.d.val) p hi (slot j) (torusFirstStepImageSiteEquiv T u)
    let cost j := ENNReal.ofReal (firstTreePatchExternalBudget
      (fun v => (firstTreeCanonicalInputData L M (p v)).2.2)
      D.cutoff D.profile.toFun D.cutoff.d.val a 2 (slot j))
    (∑ U ∈ outputs, ∑ l : Fin n → O,
      if U = Finset.univ.image l then ∏ j, mass j (l j) else 0) ≤ ∏ j, cost j := by
  intro O mass cost
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ l : Fin n → O, ∏ j, mass j (l j) := by
      apply Finset.sum_le_sum
      intro l _
      rw [Finset.sum_ite_eq']
      split <;> simp
    _ = ∏ j, ∑ u, mass j u := (Fintype.prod_sum mass).symm
    _ ≤ ∏ j, cost j := by
      apply Finset.prod_le_prod
      intro j _
      rw [← (torusFirstStepImageSiteEquiv T).symm.sum_comp (mass j)]
      let f (z : QuotientHexVertex (rgPeriodLattice T.basis)) :=
        mass j ((torusFirstStepImageSiteEquiv T).symm z)
      change (∑ z, f z) ≤ cost j
      have hsum : (∑' z, f z) = ∑ z, f z := tsum_fintype f
      rw [← hsum]
      have hslot := (torusFirstStep_externalImage_legBudgets F T hT L M D hprofile y hy₀ hy₁ hy₂
        p hi hsmall sites a ha hs (slot j)).1
      simpa only [f, mass, Equiv.apply_symm_apply] using hslot

/-- Sum the history budget over the original input labels and spanning
trees. The label carrier can vary with the input: there are two labels
for an interaction and one for a free edge. A factor common to the
tuple, such as the source-incidence factor divided by the connected
factorial, is charged outside the two finite sums
(Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVLabelledHistoryMass_le_of_treeBudget
    {P X O : Type*} {r : ℕ}
    (p : Fin (r + 1) → P) (support : P → Finset X)
    (edge : X → X → ℝ≥0∞) (hsymm : ∀ x z, edge x z = edge z x)
    (Label : P → Type*) [∀ v, Fintype (Label v)]
    (H : (∀ v, Label (p v)) → {S // S ∈ wickSpanningTrees (V := Fin (r + 1))} → Type*)
    [∀ ℓ S, Fintype (H ℓ S)]
    (outputs : Finset O) (err : ∀ ℓ S, H ℓ S → O → ℝ≥0∞)
    (cost : ∀ v, Label (p v) → ℝ≥0∞) (activity : P → ℝ≥0∞) (B : ℝ≥0∞)
    (hcost : ∀ v, (∑ ℓ, cost v ℓ) ≤ activity (p v)) :
    let treeMass (S : {S // S ∈ wickSpanningTrees (V := Fin (r + 1))}) :=
      ∏ e ∈ S.val, firstTreeSupportEdge edge (support (p e.1.1)) (support (p e.1.2))
    (∀ ℓ S, (∑ U ∈ outputs, ∑ h, err ℓ S h U) ≤
      B * ((∏ v, cost v (ℓ v)) * treeMass S)) →
    (∑ ℓ, ∑ S, ∑ U ∈ outputs, ∑ h, err ℓ S h U) ≤
      B * firstTreePatternTupleWeight support activity edge p := by
  intro treeMass hlocal
  let product (ℓ : ∀ v, Label (p v)) := ∏ v, cost v (ℓ v)
  have htree : firstTreePatternTupleWeight support activity edge p =
      (∏ v, activity (p v)) * ∑ S, treeMass S := by
    unfold firstTreePatternTupleWeight
    simp_rw [← firstTreePatternWickWeight_eq_parent support activity edge hsymm]
    rw [Finset.mul_sum]
    rfl
  calc
    _ ≤ ∑ ℓ, ∑ S, B * (product ℓ * treeMass S) :=
      Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun S _ => hlocal ℓ S
    _ = ∑ ℓ, B * (product ℓ * ∑ S, treeMass S) := by
      apply Finset.sum_congr rfl
      intro ℓ _
      rw [Finset.mul_sum, Finset.mul_sum]
    _ = B * ((∏ v, ∑ ℓ, cost v ℓ) * ∑ S, treeMass S) := by
      rw [Fintype.prod_sum cost, Finset.sum_mul, Finset.mul_sum]
    _ ≤ _ := by
      rw [htree]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun v _ => hcost v)) bot_le) bot_le

end TiltedIsing.Impl.Transfer

end
