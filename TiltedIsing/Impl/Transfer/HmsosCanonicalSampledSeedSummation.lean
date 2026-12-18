-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedDefectMass
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedTailProjection
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletDisc
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRegularSummation
import Mathlib.Tactic

/-! # Signed recombination of the positive-degree ultraviolet rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical ENNReal

/-- Sum the signed positive-degree ultraviolet defect after grouping the
embedded small planar inputs by their quotient tuple. All three tails are
charged in the same exterior norm as the regular fibres. The planar rows
can already be periodized in their exterior coordinates. No cardinality
of the set of retained outputs enters the bound (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSeedSummedDefect_le_of_fibres_and_tails
    {I J O : Type} (outputs : Finset O)
    (torus : I → O → ℂ) (plane : J → O → ℂ)
    (regular : Set I) (embedded small : Set J)
    (project : {j : embedded // j.val ∈ small} → regular)
    (weight : O → ℝ) (hw : ∀ U ∈ outputs, 0 ≤ weight U)
    (ht : ∀ U ∈ outputs, Summable (fun i => ‖torus i U‖))
    (hp : ∀ U ∈ outputs, Summable (fun j => ‖plane j U‖))
    {Br Bt Bp Bc : ℝ≥0∞} :
    let fibre (U : O) (i : regular) := ∑' j : project ⁻¹' {i}, plane j.val.val.val U
    (∑ U ∈ outputs, ENNReal.ofReal (weight U) *
      ∑' i : regular, ENNReal.ofReal ‖torus i.val U - fibre U i‖) ≤ Br →
    (∑ U ∈ outputs, ENNReal.ofReal (weight U) *
      ∑' i : ↥(regularᶜ), ENNReal.ofReal ‖torus i.val U‖) ≤ Bt →
    (∑ U ∈ outputs, ENNReal.ofReal (weight U) *
      ∑' j : {j : embedded // j.val ∉ small}, ENNReal.ofReal ‖plane j.val.val U‖) ≤ Bp →
    (∑ U ∈ outputs, ENNReal.ofReal (weight U) *
      ∑' j : ↥(embeddedᶜ), ENNReal.ofReal ‖plane j.val U‖) ≤ Bc →
    ENNReal.ofReal
      (∑ U ∈ outputs, weight U * ‖(∑' i, torus i U) - ∑' j, plane j U‖) ≤
        Br + Bt + Bp + Bc := by
  intro fibre hr he hs hc
  let mr U := ENNReal.ofReal (weight U) *
    ∑' i : regular, ENNReal.ofReal ‖torus i.val U - fibre U i‖
  let mt U := ENNReal.ofReal (weight U) *
    ∑' i : ↥(regularᶜ), ENNReal.ofReal ‖torus i.val U‖
  let mp U := ENNReal.ofReal (weight U) *
    ∑' j : {j : embedded // j.val ∉ small}, ENNReal.ofReal ‖plane j.val.val U‖
  let mc U := ENNReal.ofReal (weight U) *
    ∑' j : ↥(embeddedᶜ), ENNReal.ofReal ‖plane j.val U‖
  rw [ENNReal.ofReal_sum_of_nonneg (fun U hU => mul_nonneg (hw U hU) (norm_nonneg _))]
  refine le_trans (b := ∑ U ∈ outputs, (mr U + mt U + mp U + mc U)) (Finset.sum_le_sum ?_) ?_
  · intro U hU
    let t := fun i => torus i U
    let p := fun j => plane j U
    let tr := fun i : regular => t i.val
    let te := fun i : ↥(regularᶜ) => t i.val
    let pr := fun j : {j : embedded // j.val ∈ small} => p j.val.val
    let ps := fun j : {j : embedded // j.val ∉ small} => p j.val.val
    let pc := fun j : ↥(embeddedᶜ) => p j.val
    let err := fun i : regular => tr i - fibre U i
    have hte : Summable (fun i => ‖te i‖) := (ht U hU).comp_injective Subtype.val_injective
    have hps : Summable (fun j => ‖ps j‖) :=
      (hp U hU).comp_injective (Subtype.val_injective.comp Subtype.val_injective)
    have hpc : Summable (fun j => ‖pc j‖) := (hp U hU).comp_injective Subtype.val_injective
    have hpr : Summable (fun j => ‖pr j‖) :=
      (hp U hU).comp_injective (Subtype.val_injective.comp Subtype.val_injective)
    have hsum := (summable_sigma_of_nonneg
      (f := fun x : Σ i : regular, project ⁻¹' {i} => ‖pr x.2.val‖)
      (fun _ => norm_nonneg _)).mp ((Equiv.sigmaFiberEquiv project).summable_iff.mpr hpr)
    have hfibreNorm : Summable (fun i => ‖fibre U i‖) :=
      hsum.2.of_nonneg_of_le
        (fun _ => norm_nonneg _)
        (fun i => norm_tsum_le_tsum_norm (hpr.comp_injective Subtype.val_injective))
    have htr : Summable (fun i => ‖tr i‖) := (ht U hU).comp_injective Subtype.val_injective
    have herr : Summable (fun i => ‖err i‖) :=
      (htr.add hfibreNorm).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
    have hreg : (∑' i, tr i) - ∑' j, pr j = ∑' i, err i := by
      rw [← sampledUV_tsum_fibres project pr hpr.of_norm]
      exact (htr.of_norm.tsum_sub hfibreNorm.of_norm).symm
    have hn {L : Type} (f : L → ℂ) : 0 ≤ ∑' i, ‖f i‖ := tsum_nonneg fun _ =>
      norm_nonneg _
    have hreal {L : Type} (f : L → ℂ) (hf : Summable (fun i => ‖f i‖)) :
        (∑' i, ENNReal.ofReal ‖f i‖) = ENNReal.ofReal (∑' i, ‖f i‖) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg (f i)) hf).symm
    have hregBound : ‖(∑' i, tr i) - ∑' j, pr j‖ ≤ ∑' i, ‖err i‖ := by
      rw [hreg]
      exact norm_tsum_le_tsum_norm herr
    have hsplit := sampledUV_sum_four_parts t p regular embedded small htr (hp U hU)
      (hn te) (hn ps) (hn pc) hregBound
      (hreal te hte).le (hreal ps hps).le (hreal pc hpc).le
    change ENNReal.ofReal (weight U * ‖(∑' i, t i) - ∑' j, p j‖) ≤
      ENNReal.ofReal (weight U) * (∑' i, ENNReal.ofReal ‖err i‖) +
        ENNReal.ofReal (weight U) * (∑' i, ENNReal.ofReal ‖te i‖) +
        ENNReal.ofReal (weight U) * (∑' j, ENNReal.ofReal ‖ps j‖) +
        ENNReal.ofReal (weight U) * (∑' j, ENNReal.ofReal ‖pc j‖)
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsplit (hw U hU))).trans_eq ?_
    rw [hreal err herr, hreal te hte, hreal ps hps, hreal pc hpc,
      ENNReal.ofReal_mul (hw U hU),
      ENNReal.ofReal_add (add_nonneg (add_nonneg (hn err) (hn te)) (hn ps)) (hn pc),
      ENNReal.ofReal_add (add_nonneg (hn err) (hn te)) (hn ps),
      ENNReal.ofReal_add (hn err) (hn te), mul_add, mul_add, mul_add]
  · simp only [Finset.sum_add_distrib]
    exact add_le_add (add_le_add (add_le_add hr he) hs) hc

private theorem seedOfReal_norm_sum_le {L : Type*} [Fintype L] (f : L → ℂ) :
    ENNReal.ofReal ‖∑ i, f i‖ ≤ ∑ i, ENNReal.ofReal ‖f i‖ := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg (f i))]
  exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)

/-- Read the signed coefficient at each exterior support after summing
the compatible histories and input labels. The bound on each labelled
tree is taken in the all-output norm before doing either finite sum.
The common factor can contain the source incidence and the one connected
factorial (Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVLabelledDefect_le_of_treeBudget
    {P X O : Type*} {r : ℕ}
    (p : Fin (r + 1) → P) (support : P → Finset X)
    (edge : X → X → ℝ≥0∞) (hsymm : ∀ x z, edge x z = edge z x)
    (Label : P → Type*) [∀ v, Fintype (Label v)]
    (H : (∀ v, Label (p v)) → {S // S ∈ wickSpanningTrees (V := Fin (r + 1))} → Type*)
    [∀ ℓ S, Fintype (H ℓ S)]
    (outputs : Finset O) (weight : O → ℝ≥0∞)
    (torus plane : ∀ ℓ S, H ℓ S → O → ℂ)
    (cost : ∀ v, Label (p v) → ℝ≥0∞) (activity : P → ℝ≥0∞) (B : ℝ≥0∞)
    (hcost : ∀ v, (∑ ℓ, cost v ℓ) ≤ activity (p v)) :
    let treeMass (S : {S // S ∈ wickSpanningTrees (V := Fin (r + 1))}) :=
      ∏ e ∈ S.val, firstTreeSupportEdge edge (support (p e.1.1)) (support (p e.1.2))
    let err ℓ S h U := weight U * ENNReal.ofReal ‖torus ℓ S h U - plane ℓ S h U‖
    (∀ ℓ S, (∑ U ∈ outputs, ∑ h, err ℓ S h U) ≤
      B * ((∏ v, cost v (ℓ v)) * treeMass S)) →
    (∑ U ∈ outputs, weight U * ENNReal.ofReal
      ‖(∑ ℓ, ∑ S, ∑ h, torus ℓ S h U) - ∑ ℓ, ∑ S, ∑ h, plane ℓ S h U‖) ≤
      B * firstTreePatternTupleWeight support activity edge p := by
  intro treeMass err hlocal
  calc
    _ ≤ ∑ U ∈ outputs, ∑ ℓ, ∑ S, ∑ h, err ℓ S h U := by
      apply Finset.sum_le_sum
      intro U _
      simp only [← Finset.sum_sub_distrib, err, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ bot_le
      refine (seedOfReal_norm_sum_le _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
      exact (seedOfReal_norm_sum_le _).trans
        (Finset.sum_le_sum fun S _ => seedOfReal_norm_sum_le _)
    _ = ∑ ℓ, ∑ S, ∑ U ∈ outputs, ∑ h, err ℓ S h U := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ℓ _ => Finset.sum_comm
    _ ≤ _ :=
      hmsosSampledUVLabelledHistoryMass_le_of_treeBudget p support edge hsymm
        Label H outputs err cost activity B hcost hlocal

/-- Sum the fibre estimates on the actual regular projection of the
sampled ultraviolet tuple series. The rooted series charges one physical
source occurrence per contributing tuple, and the reserved size sum
pays the source-incidence count. This is the regular contribution in
the full signed recombination (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSeedRegularMass_le_of_rootedFibres
    {T : RGTorusShape} (E : Finset CoefficientRgEdge) (a : ℝ)
    (outputs : Finset (Finset (Fin (2 * torusFirstStepSiteCount T))))
    (torus : HmsosSampledUVTorusTuple T E → Finset (Fin (2 * torusFirstStepSiteCount T)) → ℂ)
    (plane : FirstTreeInputTupleIndex (FirstSourceFiniteInput E) →
      Finset (Fin (2 * torusFirstStepSiteCount T)) → ℂ)
    (weight : Finset (Fin (2 * torusFirstStepSiteCount T)) → ℝ≥0∞)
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
    let regular := hmsosSampledUVRegularTorusSet T E a
    let project := hmsosSampledUVRegularProjection T E a
    let lift (i : regular) U := ∑' j : project ⁻¹' {i}, plane j.val.val.val U
    (∀ x, firstTreePatternSeries support
      (fun p => ENNReal.ofReal (Real.exp (η * (support p).card)) * activity p)
      edge x ≤ ENNReal.ofReal δ) →
    (∀ i : regular, (∑ U ∈ outputs, weight U * ENNReal.ofReal ‖torus i.val U - lift i U‖) ≤
      ENNReal.ofReal rate * mass i.val) →
    (∑ U ∈ outputs, weight U * ∑' i : regular, ENNReal.ofReal ‖torus i.val U - lift i U‖) ≤
      ENNReal.ofReal (rate * (((E.card : ℝ) / η + 2) * (δ * E.card))) := by
  intro S support marks leg mass regular project lift hroot hlocal
  have h := hmsosSampledUVSeedDefectMass_le_of_rootedRows E a outputs (fun _ => (PUnit : Type))
    (fun i _ U => torus i.val U) (fun i _ U => lift i U) weight activity edge hsymm
    hη hδ hrate hroot (fun i => by simpa only [Fintype.sum_unique] using hlocal i)
  simpa only [Fintype.sum_unique] using h

set_option backward.isDefEq.respectTransparency false in
/-- The projected planar row remains absolutely summable in its labelled
inputs after the exterior fibres are summed with their signed phases.
Its mass on any chosen output set is bounded by the original absolute
mass with the same degree weight. This applies to the embedded,
omitted or colliding input subseries (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSeedPlanarRows_le_of_absoluteMass
    {I O : Type*} (project : Finset FieldOccurrence → O) (degree : O → ℕ)
    (row phase : I → Finset FieldOccurrence → ℂ) (hphase : ∀ i S, ‖phase i S‖ ≤ 1)
    (outputs : Finset O) {q : ℝ} (hq : 0 < q) {B : ℝ≥0∞} (hB : B ≠ ⊤) :
    let entry (i : I) (S : Finset FieldOccurrence) :=
      if S.card = degree (project S) then phase i S * row i S else 0
    let projected (i : I) (U : O) := ∑' S : project ⁻¹' {U}, entry i S.val
    (∑' i, ∑' S, ENNReal.ofReal (q ^ S.card * ‖row i S‖)) ≤ B →
    (∀ i U, Summable (fun S : project ⁻¹' {U} => ‖entry i S.val‖)) ∧
    (∀ U ∈ outputs, Summable (fun i => ‖projected i U‖)) ∧
    (∑ U ∈ outputs, ENNReal.ofReal (q ^ degree U) *
      ∑' i, ENNReal.ofReal ‖projected i U‖) ≤ B := by
  intro entry projected hsum
  let mass (i : I) := ∑' S, ENNReal.ofReal (q ^ S.card * ‖row i S‖)
  have hfinite (i : I) : mass i ≠ ⊤ :=
    ne_top_of_le_ne_top hB ((ENNReal.le_tsum i).trans hsum)
  let key (p : Unit × Finset FieldOccurrence) := project p.2
  let e (U : O) : ↥(project ⁻¹' {U}) ≃ ↥(key ⁻¹' {U}) :=
    { toFun := fun S => ⟨((), S.val), S.property⟩
      invFun := fun p => ⟨p.val.2, p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun p => by
        apply Subtype.ext
        exact Prod.ext (Subsingleton.elim _ _) rfl }
  have hfibre (i : I) :
      (∀ U, Summable (fun S : project ⁻¹' {U} => ‖entry i S.val‖)) ∧
        (∑' U, ENNReal.ofReal (q ^ degree U * ‖projected i U‖)) ≤ mass i := by
    obtain ⟨hs, hb⟩ := hmsosSampledUVPlanarTail_projectedMass_le project degree
      (fun _ : Unit => row i) (fun _ => phase i) (fun _ => hphase i) hq (hfinite i)
      (by simpa only [tsum_fintype, Fintype.sum_unique, mass] using (le_refl (mass i)))
    let f (U : O) (p : key ⁻¹' {U}) := entry i p.val.2
    change (∀ U, Summable (fun p : key ⁻¹' {U} => ‖f U p‖)) at hs
    change (∑' U, ENNReal.ofReal (q ^ degree U * ‖∑' p, f U p‖)) ≤ mass i at hb
    refine ⟨?_, ?_⟩
    · intro U
      change Summable ((fun p => ‖f U p‖) ∘ e U)
      exact (e U).summable_iff.mpr (hs U)
    · have heq (U : O) : projected i U = ∑' p, f U p := (e U).tsum_eq (f U)
      simp only [heq]
      exact hb
  have hmass (i : I) :
      (∑ U ∈ outputs, ENNReal.ofReal (q ^ degree U * ‖projected i U‖)) ≤ mass i :=
    (ENNReal.sum_le_tsum outputs).trans (hfibre i).2
  have hweighted :
      (∑ U ∈ outputs, ∑' i, ENNReal.ofReal (q ^ degree U * ‖projected i U‖)) ≤ B := by
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    exact (ENNReal.tsum_le_tsum hmass).trans hsum
  refine ⟨fun i U => (hfibre i).1 U, ?_, ?_⟩
  · intro U hU
    have hle := (Finset.single_le_sum (f := fun U =>
      ∑' i, ENNReal.ofReal (q ^ degree U * ‖projected i U‖)) (fun _ _ => bot_le) hU).trans hweighted
    obtain ⟨ht, _⟩ := torusFirstStep_summable_of_ofReal_le
      (fun i => mul_nonneg (pow_nonneg hq.le _) (norm_nonneg (projected i U))) hB hle
    simpa only [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq.ne'), one_mul] using
      ht.mul_left (q ^ degree U)⁻¹
  · simpa only [ENNReal.ofReal_mul (pow_nonneg hq.le _), ENNReal.tsum_mul_left] using hweighted

end TiltedIsing.Impl.Transfer

end
