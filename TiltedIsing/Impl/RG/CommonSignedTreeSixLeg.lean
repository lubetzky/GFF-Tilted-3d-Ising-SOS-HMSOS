-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialChildTaylor
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksCofactors
import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost
import Mathlib.Tactic

/-! # One six-leg child with a signed Gram mark

The test uses the actual degree-six initial Taylor coefficient and its
marked-support weight. The two retained occurrences precede the alternating
black and white occurrences in the child word. Only entry `(0,1)` is varied.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge
open scoped BigOperators ENNReal InnerProductSpace NNReal

/-- Child slots in black, white, then retained occurrence numbering. -/
@[expose] def word6 : GaussianOccurrenceFamily (Fin 1) (2 + 2 + 2) where
  words _ := [4, 5, 0, 2, 1, 3]
  owner _ := 0
  support i _ _ := Subsingleton.elim _ i
  partition := by
    have h : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; simp [Subsingleton.elim i 0]
    rw [h, Finset.sort_singleton]
    decide

private theorem word6_even (i : Fin 1) : Even (word6.words i).length := by
  change Even 6
  decide

/-- The occurrence permutation has odd parity and the two-pair Wick
normalization supplies a second minus sign. -/
theorem sixLegWickSign : word6.wickSign = 1 := by
  let π : Equiv.Perm (Fin 6) :=
    Equiv.swap 0 4 * Equiv.swap 4 1 * Equiv.swap 1 5 * Equiv.swap 5 3 * Equiv.swap 3 2
  have hπ : gaussianOccurrencePermutation _ word6.partition = π := by
    have hw := gaussianOccurrencePermutation_ofFn _ word6.partition
    apply Equiv.ext
    intro i
    have hs : (Finset.univ : Finset (Fin 1)) = {0} := by ext j; simp [Subsingleton.elim j 0]
    have hlist : List.ofFn (fun j => π j) = [4, 5, 0, 2, 1, 3] := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
        List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      rfl
    have hw' : List.ofFn (fun j => gaussianOccurrencePermutation _ word6.partition j) =
        List.ofFn (fun j => π j) := by
      rw [hlist, hw, hs, Finset.sort_singleton]
      rfl
    exact congrFun (List.ofFn_injective hw') i
  rw [GaussianOccurrenceFamily.wickSign, hπ]
  simp only [π, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 6) ≠ 4),
    Equiv.Perm.sign_swap (by decide : (4 : Fin 6) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 6) ≠ 5),
    Equiv.Perm.sign_swap (by decide : (5 : Fin 6) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (3 : Fin 6) ≠ 2)]
  norm_num [pairNormalization, Units.val_mul]

/-- The physical Berezin cumulant of the single child, before extraction
of the retained coefficient. The two-pair covariance may be singular. -/
theorem sixLegCumulant {d : ℕ} (ext : Fin 2 → GeneratorSpace d)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    gaussianCovarianceJointCumulant M
      (word6.insertion (gaussianPhysicalSourceVectors id id ext)) =
      (word6.wickSign * M.det) • ExteriorAlgebra.ιMulti ℂ 2 ext := by
  rw [word6.physical_cumulant id id ext M word6_even, Matrix.submatrix_id_id]
  have hP (P : Setoid (Fin 1)) : P = ⊤ := by
    apply Setoid.ext
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp
  have hM (P : Setoid (Fin 1)) :
      gaussianReplicaMatrix P (fun _ => 0) (fun _ => 0) M = M := by
    ext i j
    simp [gaussianReplicaMatrix]
  have hconn :
      gaussianReplicaConnectedMoment (fun _ => (0 : Fin 1)) (fun _ => 0) M = M.det := by
    classical
    rw [gaussianReplicaConnectedMoment, Finset.sum_eq_single (⊤ : Setoid (Fin 1))]
    · rw [wickPartitionCoefficient, IncidenceAlgebra.mu_self, hM]
      norm_num
    · intro P _ hne
      exact (hne (hP P)).elim
    · simp
  change (word6.wickSign *
    gaussianReplicaConnectedMoment (fun _ => (0 : Fin 1)) (fun _ => 0) M) • _ = _
  rw [hconn]

/-- Field factorial conversion for the fixed selection. The sibling
factor `1/1!` is one. -/
theorem norm6 :
    jetKernelOneStepDatumNormalization word6 = ((2 : ℕ).factorial : ℂ) / (6 : ℕ).factorial ∧
    jetKernelOneStepDatumNormalization word6 = 1 / 360 := by
  have h : jetKernelOneStepDatumNormalization word6 =
      ((2 : ℕ).factorial : ℂ) / (6 : ℕ).factorial := by
    simp only [jetKernelOneStepDatumNormalization, Fin.prod_univ_one]
    rfl
  exact ⟨h, h.trans (by norm_num [Nat.factorial])⟩

/-- Vary only the entry associated with black slot 2 and white slot 5. -/
@[expose] def sixLegPerturb (M dM : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  M.updateCol 1 (fun i => if i = 0 then M i 1 + t * dM i 1 else M i 1)

/-- The selected variation differentiates one entry and keeps its
signed (1 	imes 1) minor. -/
theorem sixLegSignedVariation (M dM : Matrix (Fin 2) (Fin 2) ℂ) :
    HasDerivAt (fun t => (sixLegPerturb M dM t).det) (jetGramEntryMark M dM 0 1) 0 ∧
    jetGramEntryMark M dM 0 1 = -dM 0 1 * M 1 0 := by
  have hmark : jetGramEntryMark M dM 0 1 = -dM 0 1 * M 1 0 := by
    rw [jetGramEntryMark, Matrix.det_fin_one, Matrix.submatrix_apply]
    have hr : (0 : Fin 2).succAbove (0 : Fin 1) = 1 := by decide
    have hc : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := by decide
    rw [hr, hc]
    norm_num
  refine ⟨?_, hmark⟩
  rw [hmark]
  have hfun : (fun t => (sixLegPerturb M dM t).det) =
      fun t => M.det + t * (-dM 0 1 * M 1 0) := by
    funext t
    rw [Matrix.det_fin_two, Matrix.det_fin_two M]
    norm_num [sixLegPerturb, Matrix.updateCol_apply]
    ring
  rw [hfun]
  simpa using (((hasDerivAt_id (0 : ℂ)).mul_const (-dM 0 1 * M 1 0)).const_add M.det)

/-- Internal coordinates at the reflected sites, ordered as black slots
`[2,4]` followed by white slots `[3,5]`. -/
@[expose] def sixLegInternal (α : Fin 6 → Fin 4) (x : Fin 6 → ℤ × ℤ) :
    Fin 4 → JetLeg × (ℤ × ℤ) :=
  ![((α 2, JetMultiIndex.zero), -x 2), ((α 4, JetMultiIndex.zero), -x 4),
    ((α 3, JetMultiIndex.zero), -x 3), ((α 5, JetMultiIndex.zero), -x 5)]

/-- The shell matrix on the actual zero-jet reflected slots. This is used
for both the ordinary pairing and the primitive marked pairing. -/
@[expose] noncomputable def sixLegMatrix
    (g : JetMultiIndex → JetMultiIndex → Fin 2 → (ℤ × ℤ) → ℂ)
    (α : Fin 6 → Fin 4) (x : Fin 6 → ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  jetKernelOneStepCovariance (jetKernelOneStepShellPairing g) (sixLegInternal α x)

/-- A zero-jet shell entry costs the squared Gram constant times the
shell scale. Applied to the relative shell, this gives the factor
`(aₖ * cΓ) * s` for the selected mark. -/
theorem sixLegMatrix_entry_le_of_gram {p : Fin 2 → ℝ × ℝ}
    (g : JetMultiIndex → JetMultiIndex → Fin 2 → (ℤ × ℤ) → ℂ)
    {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (jetKernelOneStepShellPairingData p g) κ s c₁ cΓ)
    (α : Fin 6 → Fin 4) (x : Fin 6 → ℤ × ℤ) (i j : Fin 2) :
    ‖sixLegMatrix g α x i j‖ ≤ cΓ * s := by
  let gramNormedGroup := S.normedGroup
  let gramInnerSpace := S.innerSpace
  let l := sixLegInternal α x (Fin.castAdd 2 i)
  let r := sixLegInternal α x (Fin.natAdd 2 j)
  have hzero (k : Fin 4) : (sixLegInternal α x k).1.2.order = 0 := by
    fin_cases k <;> simp [sixLegInternal, JetMultiIndex.order, JetMultiIndex.zero]
  have hl : ‖S.left l‖ ≤ Real.sqrt (cΓ * s) := by
    simpa only [l, hzero, pow_zero, mul_one] using S.left_bound l
  have hr : ‖S.right r‖ ≤ Real.sqrt (cΓ * s) := by
    simpa only [r, hzero, pow_zero, mul_one] using S.right_bound r
  change ‖(jetKernelOneStepShellPairingData p g).value l r‖ ≤ _
  rw [S.gram, ← Real.mul_self_sqrt (mul_nonneg S.gram_pos.le S.scale_pos.le)]
  exact (norm_inner_le_norm (S.left l) (S.right r)).trans
    (mul_le_mul hl hr (norm_nonneg _) (Real.sqrt_nonneg _))

/-- Initial input readout on the reflected zero-jet configuration. -/
@[expose] noncomputable def sixLegTaylor [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (p : Fin 2 → ℝ × ℝ) {F : Finset CoefficientRgEdge}
    {m : ℕ} (e : Fin m → F) (α : Fin 6 → Fin 4) (x : Fin 6 → ℤ × ℤ) : ℂ :=
  coefficientRgSourceTaylorReadout
    (fun A : CoefficientRgFiniteSource F => coefficientRgFirstStepSourceField w p A 6
      (fun i => (α i, JetMultiIndex.zero)) (-x)) e

/-- The child weight uses the original physical support and the source
multiplicity of the fixed ordered tuple. -/
@[expose] noncomputable def sixLegWeight
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) {F : Finset CoefficientRgEdge}
    {m : ℕ} (e : Fin m → F) (α : Fin 6 → Fin 4) (x : Fin 6 → ℤ × ℤ) : ℝ :=
  let S := Finset.univ.image (initialEndpoint_originalTuple α x)
  let μ := coefficientRgSourceTupleMultiIndex e
  c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree μ *
    Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ))

/-- The external exchange preserves the joint field and source weight. -/
theorem sixLegWeight_swap (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0)
    {F : Finset CoefficientRgEdge} {m : ℕ} (e : Fin m → F)
    (α : Fin 6 → Fin 4) (x : Fin 6 → ℤ × ℤ) :
    sixLegWeight a c ρ e (α ∘ Equiv.swap 0 1) (x ∘ Equiv.swap 0 1) =
      sixLegWeight a c ρ e α x := by
  classical
  let τ := Equiv.swap (0 : Fin 6) 1
  have h : initialEndpoint_originalTuple (α ∘ τ) (x ∘ τ) =
      initialEndpoint_originalTuple α x ∘ τ := rfl
  simp only [sixLegWeight, ← show τ = Equiv.swap 0 1 from rfl, h,
    ← Finset.image_image, Finset.image_univ_of_surjective τ.surjective]

/-- Pinned mass of one selected normalized signed Gram row. The only
estimates used are the marked initial child norm and primitive entry
bounds on the ordinary and marked zero-jet pairings. -/
theorem sixLegMarkedRow [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) {F : Finset CoefficientRgEdge}
    {m : ℕ} (e : Fin m → F) (root : ℤ × ℤ)
    (g dg : JetMultiIndex → JetMultiIndex → Fin 2 → (ℤ × ℤ) → ℂ)
    (B D : ℝ)
    (hB : ∀ α x i j, ‖sixLegMatrix g α x i j‖ ≤ B)
    (hD : ∀ α x i j, ‖sixLegMatrix dg α x i j‖ ≤ D) :
    let Nw := firstBulkSourceMarkedNorm w a c ρ
    (∑' α : Fin 6 → Fin 4, ∑' x : Fin 6 → ℤ × ℤ,
      if x 0 = root then ENNReal.ofReal
        (‖(1 / 360 : ℂ) * word6.wickSign *
          jetGramEntryMark (sixLegMatrix g α x) (sixLegMatrix dg α x) 0 1 *
          sixLegTaylor w p e α x‖ * sixLegWeight a c ρ e α x) else 0) ≤
      ENNReal.ofReal (D * B / 360) * ((2 : ℝ≥0∞)^6 * (6 : ℕ).factorial * (4 * Nw)) ∧
    ENNReal.ofReal (D * B / 360) * ((2 : ℝ≥0∞)^6 * (6 : ℕ).factorial * (4 * Nw)) =
      ENNReal.ofReal (512 * D * B) * Nw := by
  classical
  intro Nw
  have hB₀ := (norm_nonneg _).trans (hB (fun _ => 0) (fun _ => 0) 0 0)
  have hD₀ := (norm_nonneg _).trans (hD (fun _ => 0) (fun _ => 0) 0 0)
  have hC : 0 ≤ D * B / 360 := by positivity
  have hchild :
      (∑' α : Fin 6 → Fin 4, ∑' x : Fin 6 → ℤ × ℤ,
        if x 0 = root then ENNReal.ofReal
          (‖sixLegTaylor w p e α x‖ * sixLegWeight a c ρ e α x) else 0) ≤
        (2 : ℝ≥0∞)^6 * (6 : ℕ).factorial * (4 * Nw) :=
    coefficientRgFirstStepSourceField_rootedTaylorMass_le_of_markedNorm w a c ρ hρ h p 5 root e
  constructor
  · refine le_trans ?_ (mul_le_mul' le_rfl hchild)
    simp only [ENNReal.tsum_mul_left.symm]
    apply ENNReal.tsum_le_tsum
    intro α
    apply ENNReal.tsum_le_tsum
    intro x
    by_cases hx : x 0 = root
    · rw [ite_eq_left hx, ite_eq_left hx, ← ENNReal.ofReal_mul hC]
      apply ENNReal.ofReal_le_ofReal
      have hw : 0 ≤ sixLegWeight a c ρ e α x := by
        unfold sixLegWeight
        positivity [c.property]
      have hM := mul_le_mul (hD α x 0 1) (hB α x 1 0) (norm_nonneg _) hD₀
      rw [(sixLegSignedVariation (sixLegMatrix g α x) (sixLegMatrix dg α x)).2,
        sixLegWickSign, mul_one]
      simp only [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
      calc
        _ = (‖sixLegMatrix dg α x 0 1‖ * ‖sixLegMatrix g α x 1 0‖ / 360) *
            (‖sixLegTaylor w p e α x‖ * sixLegWeight a c ρ e α x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hM (by norm_num))
          (mul_nonneg (norm_nonneg _) hw)
    · simp [hx]
  · have hc : (2 : ℝ≥0∞)^6 * (6 : ℕ).factorial * 4 = ENNReal.ofReal 184320 := by
      norm_num [Nat.factorial, ENNReal.ofReal_ofNat]
    rw [← mul_assoc _ (4 : ℝ≥0∞) Nw, hc, ← mul_assoc, ← ENNReal.ofReal_mul hC]
    congr 2
    ring

private theorem sixLegExtractedCumulant (M : Matrix (Fin 2) (Fin 2) ℂ) :
    renormalizedVertexCumulant word6 M = word6.wickSign * M.det := by
  rw [renormalizedVertexCumulant, sixLegCumulant, renormalizedExternalVectors_monomial, map_smul]
  simp [Module.Basis.coord_apply]

private theorem alternating_two {L X : Type*} (K : (Fin 2 → L) → (Fin 2 → X) → ℂ)
    (b : Fin 2 → L) (y : Fin 2 → X) :
    jetKernelOneStepAlternating K b y =
      (1 / 2 : ℂ) * (K b y - K (b ∘ Equiv.swap 0 1) (y ∘ Equiv.swap 0 1)) := by
  classical
  let τ := Equiv.swap (0 : Fin 2) 1
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ τ := by
    intro he
    have h := congrArg (fun π : Equiv.Perm (Fin 2) => π 0) he
    change (0 : Fin 2) = τ 0 at h
    simp [τ] at h
  have hπ : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [Finset.card_insert_of_notMem, hne, Fintype.card_perm]
  unfold jetKernelOneStepAlternating
  rw [hπ, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  simp only [τ, Equiv.Perm.sign_one, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
    Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, Function.comp_id,
    Units.val_neg, Int.cast_neg, neg_one_mul, sub_eq_add_neg]
  norm_num [Nat.factorial]

private theorem sixLegInputProduct [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (p : Fin 2 → ℝ × ℝ) {F : Finset CoefficientRgEdge}
    {m : ℕ} (e : Fin m → F) (α : Fin 6 → Fin 4) (x : Fin 6 → ℤ × ℤ)
    (π : Equiv.Perm (Fin 2)) :
    let b := fun i : Fin 2 => (α (i.castLE (by decide)), JetMultiIndex.zero)
    let y := fun i : Fin 2 => -x (i.castLE (by decide))
    let lift := fun i : Fin 6 => if hi : i.val < 2 then (π ⟨i.val, hi⟩).castLE (by decide) else i
    jetKernelOneStepInputProduct word6
      (fun i β z => coefficientRgSourceTaylorReadout
        (fun A : CoefficientRgFiniteSource F =>
          coefficientRgFirstStepSourceField w p A (word6.words i).length β z) e)
      (jetKernelOneStepOccurrences (q := 2) (sixLegInternal α x) (b ∘ π) (y ∘ π)) =
      sixLegTaylor w p e (α ∘ lift) (x ∘ lift) := by
  intro b y lift
  let z := jetKernelOneStepOccurrences (q := 2) (sixLegInternal α x) (b ∘ π) (y ∘ π)
  have hz : (fun j : Fin 6 => z ((word6.words 0).get j)) =
      fun j => (((α ∘ lift) j, JetMultiIndex.zero), -(x ∘ lift) j) := by
    funext j
    fin_cases j <;> rfl
  simp only [jetKernelOneStepInputProduct, Fin.prod_univ_one, sixLegTaylor]
  change coefficientRgSourceTaylorReadout
      (fun A : CoefficientRgFiniteSource F =>
        coefficientRgFirstStepSourceField w p A 6
          (fun j : Fin 6 => (z ((word6.words 0).get j)).1)
          (fun j : Fin 6 => (z ((word6.words 0).get j)).2)) e = _
  simp only [congrFun hz]
  rfl

/-- At fixed internal labels and positions, identify both permutations
of the marked term in the quadratic retained-output sum. A fixed child
row with its first slot pinned appears in output slot 0 for the identity
and slot 1 for the exchange. The mark is on the same pair of internal
occurrences in both.
The formula differentiates a single summand before any spatial summation. -/
theorem sixLegRetainedTerm [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (p : Fin 2 → ℝ × ℝ) {F : Finset CoefficientRgEdge}
    {m : ℕ} (e : Fin m → F) (α : Fin 6 → Fin 4) (x : Fin 6 → ℤ × ℤ)
    (g dg : JetMultiIndex → JetMultiIndex → Fin 2 → (ℤ × ℤ) → ℂ) :
    let z := sixLegInternal α x
    let M := sixLegMatrix g α x
    let dM := sixLegMatrix dg α x
    let b := fun i : Fin 2 => (α (i.castLE (by decide)), JetMultiIndex.zero)
    let y := fun i : Fin 2 => -x (i.castLE (by decide))
    let W := sixLegTaylor w p e
    HasDerivAt (fun t => jetKernelOneStepAlternating
      (fun β u => jetKernelOneStepDatumNormalization word6 *
        (jetKernelOneStepInputProduct word6
          (fun i γ v => coefficientRgSourceTaylorReadout
            (fun A : CoefficientRgFiniteSource F =>
              coefficientRgFirstStepSourceField w p A (word6.words i).length γ v) e)
          (jetKernelOneStepOccurrences (q := 2) z β u) *
        renormalizedVertexCumulant word6 (sixLegPerturb M dM t))) b y)
      ((1 / 2 : ℂ) * ((1 / 360 : ℂ) * word6.wickSign * jetGramEntryMark M dM 0 1 *
        W α x - (1 / 360 : ℂ) * word6.wickSign * jetGramEntryMark M dM 0 1 *
        W (α ∘ Equiv.swap 0 1) (x ∘ Equiv.swap 0 1))) 0 := by
  intro z M dM b y W
  let input := fun (β : Fin 2 → JetLeg) (u : Fin 2 → ℤ × ℤ) =>
    jetKernelOneStepInputProduct word6
      (fun i γ v => coefficientRgSourceTaylorReadout
        (fun A : CoefficientRgFiniteSource F =>
          coefficientRgFirstStepSourceField w p A (word6.words i).length γ v) e)
      (jetKernelOneStepOccurrences (q := 2) z β u)
  have hId : input b y = W α x := by
    have h := sixLegInputProduct w p e α x (Equiv.refl _)
    dsimp only at h
    have hid : (fun i : Fin 6 => if hi : i.val < 2 then
        ((Equiv.refl (Fin 2)) ⟨i.val, hi⟩).castLE (by decide) else i) = id := by
      funext i
      fin_cases i <;> rfl
    rw [hid, Function.comp_id, Function.comp_id] at h
    exact h
  have hSwap : input (b ∘ Equiv.swap 0 1) (y ∘ Equiv.swap 0 1) =
      W (α ∘ Equiv.swap 0 1) (x ∘ Equiv.swap 0 1) := by
    have h := sixLegInputProduct w p e α x (Equiv.swap 0 1)
    dsimp only at h
    have he : (fun i : Fin 6 => if hi : i.val < 2 then
        ((Equiv.swap (0 : Fin 2) 1) ⟨i.val, hi⟩).castLE (by decide) else i) =
        Equiv.swap 0 1 := by
      funext i
      fin_cases i <;> rfl
    rw [he] at h
    exact h
  have hfun : (fun t => jetKernelOneStepAlternating
      (fun β u => jetKernelOneStepDatumNormalization word6 * (input β u *
        renormalizedVertexCumulant word6 (sixLegPerturb M dM t))) b y) =
      fun t => ((1 / 2 : ℂ) * ((1 / 360 : ℂ) * word6.wickSign *
        (W α x - W (α ∘ Equiv.swap 0 1) (x ∘ Equiv.swap 0 1)))) *
        (sixLegPerturb M dM t).det := by
    funext t
    rw [alternating_two, hId, hSwap, sixLegExtractedCumulant, norm6.2]
    ring
  change HasDerivAt (fun t => jetKernelOneStepAlternating
    (fun β u => jetKernelOneStepDatumNormalization word6 * (input β u *
      renormalizedVertexCumulant word6 (sixLegPerturb M dM t))) b y) _ _
  rw [hfun]
  convert (sixLegSignedVariation M dM).1.const_mul _ using 1
  ring

end TiltedIsing.Impl.RG.Packet3

end
