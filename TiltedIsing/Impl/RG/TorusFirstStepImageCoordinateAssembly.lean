-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageJointTreeSum
public import TiltedIsing.Impl.RG.TorusFirstStepImageTorusBBF
public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedPatch
public import TiltedIsing.Impl.RG.TorusFirstStepFiniteConclusion
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalLocalCumulant
import Mathlib.Tactic
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates

/-! # Signed image summation over the balanced BBF choices -/

public section

open scoped BigOperators Classical ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge

/-- The existing balanced choices in the signed BBF coordinate expansion. -/
abbrev TorusFirstStepBBFChoice {N : ℕ} (colour : Fin N → Bool) :=
  {P : Finset (Fin N) //
    firstTreeRoleCount (firstTreeChoiceRole colour P) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole colour P) .fastBlack}

/-- One index of the signed BBF coordinate sum, including the exterior
label assignment. The contraction history belongs to the selected tree
and to the balanced choice, so neither can be changed by reindexing the
line images. -/
abbrev TorusFirstStepBBFCoordinateIndex
    {V : Type*} [Fintype V] [LinearOrder V] {N d : ℕ}
    (a : GaussianOccurrenceFamily V N) (colour : Fin N → Bool) :=
  Σ P : TorusFirstStepBBFChoice colour,
    Σ S : {S // S ∈ wickSpanningTrees (V := V)},
      let role := firstTreeChoiceRole colour P.val
      let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role P.property)
      {k // k ∈ compatibleContractionHistories S.val.toList f.blackVertex f.whiteVertex} ×
        (Fin (firstTreeRoleCount role .external) → Fin (2 * d))

/-- The expanded coordinate summand on the dependent index of choices,
trees, histories and label assignments. -/
@[expose] noncomputable def torusFirstStepBBFCoordinateEntry
    {V : Type*} [Fintype V] [LinearOrder V] {N m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (U : Finset (Fin (2 * d)))
    (i : TorusFirstStepBBFCoordinateIndex (d := d) a colour) : ℂ :=
  let role := firstTreeChoiceRole colour i.1.val
  let h := i.1.property
  let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role h)
  let C' := C.submatrix (b ∘ firstTreeRoleBlackSlot role h) (w ∘ firstTreeRoleWhiteSlot role h)
  let external := e ∘ firstTreeRoleExternalSlot role h
  torusFirstStepBBFCoordinateSummand f C' external U i.2.1.val i.2.2.1.val i.2.2.2

/-- Reindex the finite convolution coordinate sum on its dependent
choice, tree, contraction-history and exterior-label carrier. -/
theorem torusFirstStep_bbfCoordinateSum_eq_tsum
    {V : Type*} [Fintype V] [LinearOrder V] {N m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (U : Finset (Fin (2 * d))) :
    torusFirstStepBBFCoordinateSum C a colour b w e U =
      ∑' i, torusFirstStepBBFCoordinateEntry C a colour b w e U i := by
  classical
  unfold torusFirstStepBBFCoordinateSum
  rw [tsum_fintype, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro P _
  rw [Fintype.sum_sigma]
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro S _
  dsimp only
  rw [Fintype.sum_prod_type, ← Finset.sum_attach] <;> rfl

/-- Sum the signed per-tree image identities over the actual balanced
choice and history carrier. The input determinant and logarithmic
factors multiply the mass once, before the row is added to the tuple
series. The same identity can be applied with either closing predicate. -/
theorem torusFirstStep_bbfCoordinateSum_hasSum_of_treeImages
    {V : Type*} [Fintype V] [LinearOrder V] {N m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (U : Finset (Fin (2 * d)))
    {I : TorusFirstStepBBFCoordinateIndex (d := d) a colour → Type*}
    (value : (Σ i, I i) → ℂ) (closed : (Σ i, I i) → Prop)
    (prefactor : ℂ) (weight : (Σ i, I i) → ℝ)
    (bound : TorusFirstStepBBFCoordinateIndex (d := d) a colour → ℝ)
    (hweight : ∀ j, 1 ≤ weight j)
    (htree : ∀ i, HasSum (fun j => if closed ⟨i, j⟩ then value ⟨i, j⟩ else 0)
      (torusFirstStepBBFCoordinateEntry C a colour b w e U i))
    (hmass : ∀ i, Summable (fun j => weight ⟨i, j⟩ * ‖value ⟨i, j⟩‖) ∧
      (∑' j, weight ⟨i, j⟩ * ‖value ⟨i, j⟩‖) ≤ bound i) :
    let mass (j : Σ i, I i) := weight j * ‖prefactor * value j‖
    HasSum (fun j => if closed j then prefactor * value j else 0)
      (prefactor * torusFirstStepBBFCoordinateSum C a colour b w e U) ∧
    Summable mass ∧ (∑' j, mass j) ≤ ‖prefactor‖ * ∑' i, bound i := by
  classical
  intro mass
  have h := torusFirstStep_imageSigma_budget (fun j => weight j * ‖value j‖) bound
    (fun j => mul_nonneg (zero_le_one.trans (hweight j)) (norm_nonneg _))
    Summable.of_finite hmass
  have habs : Summable (fun j => ‖if closed j then value j else 0‖) :=
    h.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by
      split_ifs
      · exact le_mul_of_one_le_left (norm_nonneg _) (hweight j)
      · simpa only [norm_zero] using mul_nonneg (zero_le_one.trans (hweight j)) (norm_nonneg (value j))
  have hrow := torusFirstStep_imageSigma_tsum (fun j => if closed j then value j else 0)
    (torusFirstStepBBFCoordinateEntry C a colour b w e U) habs htree
  rw [← torusFirstStep_bbfCoordinateSum_eq_tsum] at hrow
  have hclosed := (hrow ▸ habs.of_norm.hasSum).mul_left prefactor
  have hmul : mass = fun j => ‖prefactor‖ * (weight j * ‖value j‖) := by
    funext j
    simp only [mass, norm_mul, mul_left_comm]
  rw [hmul, tsum_mul_left]
  refine ⟨?_, h.1.mul_left _, mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)⟩
  simpa only [mul_ite, mul_zero] using hclosed

/-- Expand the two scalar parts independently at each original input.
Repeated patterns can make distinct choices while the connected
cumulant retains its original input order. -/
theorem torusFirstStep_cumulantCoordinate_eq_sum_scalarSplit
    {V : Type*} [Fintype V] [LinearOrder V] {m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (X : V → GaussianExternalAlgebra m d)
    (f g : V → ℂ) (U : Finset (Fin (2*d))) :
    (monomialBasis d).coord U (gaussianCovarianceJointCumulant C (fun j => (f j + g j) • X j)) =
      ∑ S : Finset V, (monomialBasis d).coord U
        (gaussianCovarianceJointCumulant C (fun j => (S.piecewise f g j) • X j)) := by
  classical
  simp only [firstTreeCovarianceCumulant_smul_inputs, map_smul, smul_eq_mul]
  rw [← Finset.sum_mul, Fintype.prod_add]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.prod_piecewise, Finset.univ_inter, Finset.compl_eq_univ_sdiff]

/-- The original torus tuple splits into signed thin and fat BBF terms.
The chart and determinant are chosen for each input after that input's
scalar part is selected. This is the tuple identity before dividing by
the logarithmic factorial and applying the row sign (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_physicalSiteTuple_eq_sum_bbfSplit
    {T : RGTorusShape} {r d : ℕ} (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (c : ℝ) (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P : Fin (r+1) → RGTorusPattern T) (coef : Bool → Fin (r+1) → ℂ)
    (ch : (b : Bool) → ∀ v, TorusFirstTreesInputChart (P v))
    (hdet : ∀ b v, coef b v ≠ 0 → ((ch b v).patchMatrix D.cutoff.weights y).det ≠ 0)
    (U : Finset (Fin (2*d))) :
    let rB := c / √D.cutoff.d.1
    let rW := c * √D.cutoff.d.1
    let G := torusFirstTreesPhysicalSiteCovariance T D.cutoff y
    let b (E : Finset (Fin (r+1))) v := decide (v ∈ E)
    let chart E v := ch (b E v) v
    let scalar E v := coef (b E v) v
    let n E v := (chart E v).n
    let S E v := torusEntropyPatches_quotientPatchSupport T (chart E v).a (chart E v).b (P v)
      (chart E v).selected (chart E v).black_range (chart E v).white_range
    let K E v := (chart E v).patchMatrix D.cutoff.weights y
    let e E := torusFirstTreesPhysicalExternalVector (S E) D y rB rW out
    let V E := torusFirstTreesTransformExternal (K E) (e E)
    let C E := torusFirstTreesSelectedCovariance (K E) (torusFirstTreesPhysicalPatchCovariance (S E) D.cutoff y)
    let words E := firstTreePatchWord (n E)
    let label E := firstTreeInputSlotLabel (words E)
    let idx E := firstTreePatchSlotIndex (n E)
    ∃ phase : Finset (Fin (r+1)) → Fin (r+1) → ℂ, (∀ E v, ‖phase E v‖ = 1) ∧
      (monomialBasis d).coord U (gaussianCovarianceJointCumulant G
        (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef true v + coef false v))) =
      ∑ E : Finset (Fin (r+1)),
        (∏ v, phase E v * (scalar E v / (K E v).det)) *
          torusFirstStepBBFCoordinateSum (C E) (firstTreeInputWordFamily (words E))
            (fun j => (label E j).2) (idx E) (idx E) (V E ∘ label E) U := by
  classical
  intro rB rW G b chart scalar n S K e V C words label idx
  let X v := torusFirstTreesPhysicalSiteInput D y rB rW out (P v) 1
  have hX (v : Fin (r+1)) (z : ℂ) :
      torusFirstTreesPhysicalSiteInput D y rB rW out (P v) z = z • X v := by
    simp only [X, torusFirstTreesPhysicalSiteInput, one_smul]
  have hphase (E : Finset (Fin (r+1))) :=
    torusFirstStep_physicalSiteCumulant_eq_phase_smul D y rB rW out P (chart E) (scalar E)
  choose phase hp he using hphase
  refine ⟨phase, hp, ?_⟩
  simp_rw [hX]
  rw [torusFirstStep_cumulantCoordinate_eq_sum_scalarSplit]
  apply Finset.sum_congr rfl
  intro E _
  have hs (v : Fin (r+1)) : E.piecewise (coef true) (coef false) v = scalar E v := by
    by_cases h : v ∈ E <;> simp [Finset.piecewise, scalar, b, h]
  simp_rw [hs, ← hX]
  rw [he E, map_smul, smul_eq_mul]
  change (∏ v, phase E v) * (monomialBasis d).coord U (gaussianCovarianceJointCumulant
    (torusFirstTreesPhysicalPatchCovariance (S E) D.cutoff y)
    (fun v => scalar E v • firstTreePatchFullInput (e E) v)) = _
  rw [torusFirstTrees_connectedCumulant_selectedColumns (K E) _ (scalar E) (e E)
    (fun v => hdet (b E v) v)]
  change (∏ v, phase E v) * (monomialBasis d).coord U (gaussianCovarianceJointCumulant (C E)
    (fun v => (scalar E v / (K E v).det) • firstTreePatchFullInput (V E) v)) = _
  rw [← firstTreePatchFullInput_insertion (V E),
    torusFirstStep_cumulantCoordinate_eq_bbfSum _ _ _ _ _ _ _ _
      (firstTreeInputWordFamily_even _ (firstTreePatchWord_even (n E)))]
  simp only [Finset.prod_mul_distrib, mul_assoc]
  rfl

/-- The torus coefficient for a projected planar tuple has the full signed
BBF expression with the planar patch slot labels. The Fourier positions,
selected determinants, and external columns are those on the torus. -/
theorem torusFirstStep_projectedCanonicalPatch_coordinate_eq_bbfSum
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    {r d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (r + 1) → FirstTreeCanonicalInput) (coef : Fin (r + 1) → ℂ)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (U : Finset (Fin (2*d))) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let P v := torusFirstTrees_projectPlanarPattern T (p v).1 (hi v)
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let C := torusFirstTreesSelectedCovariance K (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
    let e := torusFirstTreesTransformExternal K (torusFirstTreesPhysicalExternalVector ST D y rB rW out)
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex n
    (∀ v, coef v ≠ 0 → (K v).det ≠ 0) →
    ∃ phase : Fin (r + 1) → ℂ, (∀ v, ‖phase v‖ = 1) ∧
      (monomialBasis d).coord U (gaussianCovarianceJointCumulant
        (torusFirstTreesPhysicalSiteCovariance T D.cutoff y)
        (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v))) =
      (∏ v, phase v * (coef v / (K v).det)) *
        torusFirstStepBBFCoordinateSum C (firstTreeInputWordFamily words)
          (fun j => (label j).2) idx idx (e ∘ label) U := by
  intro n P ST K C e words label idx hdet
  obtain ⟨phase, hphase, h⟩ :=
    torusFirstStep_projectedCanonicalPatch_cumulant_eq_of_det T L M D y rB rW out p coef hi hdet
  refine ⟨phase, hphase, ?_⟩
  change gaussianCovarianceJointCumulant (torusFirstTreesPhysicalSiteCovariance T D.cutoff y)
    (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v)) =
      (∏ v, phase v) • gaussianCovarianceJointCumulant C
        (fun v => (coef v / (K v).det) • firstTreePatchFullInput e v) at h
  rw [h, map_smul, smul_eq_mul, ← firstTreePatchFullInput_insertion e,
    torusFirstStep_cumulantCoordinate_eq_bbfSum _ _ _ _ _ _ _ _
      (firstTreeInputWordFamily_even _ (firstTreePatchWord_even n))]
  simp only [Finset.prod_mul_distrib, mul_assoc]
  rfl

/-- The ordered-partition logarithm on the retained modes and the
ordinary logarithm of the normalized moment series use the same
coefficients, with one factorial for each original order (Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem torusFirstStep_slowLog_eq_ordinary {d : ℕ}
    (moment : ℕ → Algebra d) (h₀ : moment 0 = 1) (n : ℕ) :
    diracLogMomentCoefficient moment n = firstSourceOrdinaryLogCoefficient
      (PowerSeries.mk fun m => ((m.factorial : ℂ)⁻¹) • moment m) n := by
  classical
  let f : PowerSeries (Algebra d) := PowerSeries.mk fun m => ((m.factorial : ℂ)⁻¹) • moment m
  let g (S : Finset (Fin n)) := moment S.card
  have hf : PowerSeries.coeff 0 f = 1 := by simp [f, h₀]
  have hg (S : Finset (Fin n)) :
      (S.card.factorial : ℂ) • PowerSeries.coeff S.card f = g S := by
    simp [f, g, smul_smul, Nat.factorial_ne_zero]
  have h := firstSourceExponentialPolarization_log_coefficient (V := Fin n) f hf
  simp only [hg, Fintype.card_fin] at h
  rw [firstSourceExternalLogMomentPolynomial_coefficient g (by simp [g, h₀]),
    Fintype.card_fin] at h
  have hh := congrArg ((n.factorial : ℂ)⁻¹ • ·) h
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [smul_smul, firstSourceLabelFibers, g] at hh
  rw [inv_mul_cancel₀ hn, one_smul] at hh
  change diracLogMomentCoefficient moment n = firstSourceOrdinaryLogCoefficient f n
  rw [← hh, diracLogMomentCoefficient]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  apply Finset.sum_congr (by ext a; simp)
  intro a _
  by_cases ha : Function.Surjective a
  · simp only [if_pos ha]
    all_goals
      apply congrArg List.prod
      apply congrArg List.ofFn
      funext j
      apply congrArg moment
      apply congrArg Finset.card
      ext i
      simp
  · simp only [if_neg ha]

/-- The site-row twist gauge is the inverse of the output gauge in the
physical-site cumulant. The fixed planar colour sign is carried by the
external columns separately. -/
theorem torusFirstStep_imageRowGauge_eq_inv_physical
    (y : Fin 3 → ℂ) (v : HexVertex) :
    torusFirstStepLocalGauge y v = (torusFirstTreesLocalOutputGauge y v)⁻¹ := by
  rcases v with ⟨x, b⟩
  cases b <;> simp [torusFirstStepLocalGauge, torusFirstTreesLocalOutputGauge, mul_inv_rev]

/-- A diagonal change of the external field convention contributes one
factor for each occupied generator of the ordered row. It leaves the
exterior ordering sign and the twist gauge factors in place. -/
theorem torusFirstStep_imageTorusRow_diagonal
    (T : RGTorusShape) (y : Fin 3 → ℂ) (terms : ℕ → Algebra (torusFirstStepSiteCount T))
    (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (scale : Fin (2 * torusFirstStepSiteCount T) → ℂ) :
    let x := Fin.cons (α := fun _ => HexCoord ⧸ rgPeriodLattice T.basis) 0 q.2
    let v := fun i => torusFirstStepImageSiteIndex T (x i) (q.1 i)
    torusFirstStepImageTorusRow T y (fun r => ExteriorAlgebra.map (gaussianDiagonalScale scale) (terms r)) n q =
      (∏ j ∈ Finset.univ.image v, scale j) * torusFirstStepImageTorusRow T y terms n q := by
  classical
  dsimp only [torusFirstStepImageTorusRow]
  simp_rw [initialEndpoint_diagonal_coordinate]
  rw [tsum_mul_left]
  ring

/-- On a collision-free row the fixed change of black-field sign is
the product over its ordered black legs. -/
theorem torusFirstStep_imageTorusRow_blackSign
    (T : RGTorusShape) (y : Fin 3 → ℂ) (terms : ℕ → Algebra (torusFirstStepSiteCount T))
    (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (hinj : Function.Injective (fun i => torusFirstStepImageSiteIndex T
      ((Fin.cons (α := fun _ => HexCoord ⧸ rgPeriodLattice T.basis) 0 q.2) i) (q.1 i))) :
    let scale (j : Fin (2 * torusFirstStepSiteCount T)) : ℂ :=
      if j.val < torusFirstStepSiteCount T then -1 else 1
    torusFirstStepImageTorusRow T y (fun r => ExteriorAlgebra.map (gaussianDiagonalScale scale) (terms r)) n q =
      (∏ i, if q.1 i then (-1 : ℂ) else 1) * torusFirstStepImageTorusRow T y terms n q := by
  classical
  intro scale
  rw [torusFirstStep_imageTorusRow_diagonal T y terms n q scale]
  congr 1
  rw [Finset.prod_image hinj.injOn]
  apply Finset.prod_congr rfl
  intro i _
  cases q.1 i <;> simp [scale, torusFirstStepImageSiteIndex]

/-- Sum the marked residual rows and columns against the size reserve.
The weighted line bound supplies the two omitted slot costs, including
when either cost vanishes (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstStep_markedResidual_sum_le_with_reserve {q : ℕ}
    (R S : Fin q → ℝ) (hR : ∀ i, 0 ≤ R i) (hS : ∀ j, 0 ≤ S j)
    (row : Fin q → Fin q → ℝ) (L η size : ℝ) (hL : 0 ≤ L) (hη : 0 < η)
    (hsize : (q : ℝ) ≤ size) (hrow : ∀ i j, row i j ≤ L * R i * S j) :
    (∑ i, ∑ j, ((∏ k ∈ Finset.univ.erase i, R k) *
      (∏ k ∈ Finset.univ.erase j, S k)) * row i j) ≤
      (2 * L / η^2) * Real.exp (η * size) * ((∏ i, R i) * ∏ j, S j) := by
  classical
  let prod := (∏ i, R i) * ∏ j, S j
  have hprod : 0 ≤ prod := mul_nonneg (Finset.prod_nonneg fun i _ => hR i)
    (Finset.prod_nonneg fun j _ => hS j)
  have hsize₀ : 0 ≤ size := (Nat.cast_nonneg q).trans hsize
  have hq : (q : ℝ)^2 ≤ (2 / η^2) * Real.exp (η * size) := by
    have h := Real.pow_div_factorial_le_exp (η * size) (mul_nonneg hη.le hsize₀) 2
    norm_num at h
    have hl := (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) q) hsize 2)
    have hh := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h
    have hbound : (q : ℝ)^2 * η^2 ≤ 2 * Real.exp (η * size) := by
      rw [mul_pow] at hh
      nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg η)]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (sq_pos_of_pos hη)).2 hbound
  calc
    _ ≤ ∑ _i : Fin q, ∑ _j : Fin q, L * prod := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      apply (mul_le_mul_of_nonneg_left (hrow i j) (mul_nonneg
        (Finset.prod_nonneg fun k _ => hR k) (Finset.prod_nonneg fun k _ => hS k))).trans_eq
      have hRi := Finset.mul_prod_erase Finset.univ R (Finset.mem_univ i)
      have hSj := Finset.mul_prod_erase Finset.univ S (Finset.mem_univ j)
      rw [show prod = (R i * ∏ k ∈ Finset.univ.erase i, R k) *
        (S j * ∏ k ∈ Finset.univ.erase j, S k) from congrArg₂ (· * ·) hRi.symm hSj.symm]
      ring
    _ = (q : ℝ)^2 * (L * prod) := by simp [Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hq (mul_nonneg hL hprod)).trans_eq ?_
      ring

/-- Apply the signed patch expansion to the actual source-free torus
row. Absolute summability on the original tuple carrier is supplied by
the finite first-step bound (Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_imageTorusRow_eq_bbfSum_of_finiteConclusion
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {T : RGTorusShape} (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ)
    (hξ : ξ ∈ F.parameterRange) (hT : T ∈ F.tori)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (chart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hdet : ∀ P, ((chart P).patchMatrix D.cutoff.weights y).det ≠ 0)
    (hy : y 0 = 1) (a ρ : ℝ) (hρ : 0 ≤ ρ) (M δ : ℝ≥0∞)
    (hfinite : TorusFirstStepFiniteConclusion F β hβ ξ hξ hT D y hy 1 a ρ M δ
      (F := ∅) (torusFirstStepImageSiteEquiv T)) :
    let E : Finset (RGTorusEdgeOrbit T) := ∅
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T E)
    let out := torusFirstStepImageSiteEquiv T
    let base (p : TorusFirstTreesInput T E) :=
      torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
        torusFirstTreesInputBaseScalar F β ξ hT D.cutoff.weights y p
    let X (p : TorusFirstTreesInput T E) := torusFirstTreesPhysicalSiteInput D y
      (1 / Real.sqrt D.cutoff.d.1) (1 * Real.sqrt D.cutoff.d.1)
      out (torusFirstTreesInputPattern p) (base p * torusFirstTreesInputSourceFactor 0 p)
    let C := torusFirstTreesPhysicalSiteCovariance T D.cutoff y
    let f := firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ p, X p)
    let terms := firstSourceOrdinaryLogCoefficient f
    let x := Fin.cons (α := fun _ => HexCoord ⧸ rgPeriodLattice T.basis) 0 q.2
    let v := fun i => torusFirstStepImageSiteIndex T (x i) (q.1 i)
    let U := Finset.univ.image v
    let B := monomialBasis (torusFirstStepSiteCount T)
    let sign := B.coord U (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => Pi.single (v i) 1))
    let gauge := ∏ i, torusFirstStepLocalGauge y
      (infraredTorusImageEquiv (rgPeriodLattice T.basis) (x i, 0), q.1 i)
    ∃ phase : (p : I) → Fin (p.1 + 1) → ℂ, (∀ p j, ‖phase p j‖ = 1) ∧
      HasSum (fun p : I => gauge * sign *
        (torusFirstStepTorusPatchBBFSum D y 1 out p.2 base 0 U
          (fun j => chart (torusFirstTreesInputPattern (p.2 j))) (phase p) /
            ((p.1 + 1).factorial : ℂ))) (torusFirstStepImageTorusRow T y terms n q) := by
  intro E I out base X C f terms x v U B sign gauge
  have hseries := hfinite.2.2.2.2 (fun _ => 0) (fun _ _ => rfl)
    (fun _ => by simpa only [norm_zero] using hρ)
  have hs := (hseries.2.2.2.2 U).1
  exact torusFirstStep_imageTorusRow_eq_bbfSum_of_patchDet β ξ hT D y n q chart hdet hs

end TiltedIsing.Impl.RG
