-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorCanonicalResponse
public import TiltedIsing.Impl.RG.TorusFirstStepFixedRootOutput
public import TiltedIsing.Impl.Transfer.HmsosCanonicalPressure
public import TiltedIsing.Impl.RG.OverlappingWitnessBerezinMatching
import all TiltedIsing.Impl.RG.OverlappingWitnessBerezinInsertion
import all TiltedIsing.Impl.RG.CoefficientRgStatementsChildren
import all TiltedIsing.Impl.RG.CoefficientRgStatementsTorusHeight
import all TiltedIsing.Impl.Sector.FreeCentralSectorSignedGrid
import TiltedIsing.Impl.RG.OverlappingWitnessBerezinInsertionNode
import TiltedIsing.Impl.Sector.FreeCentralSectorFourTerms
import TiltedIsing.Impl.Sector.FreeCentralSectorMatchingSigns
import Mathlib.Tactic

/-! # Finite-source canonical algebra at every boundary twist -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Grassmann Classical
open scoped ENNReal

noncomputable section

private theorem patternFamily_completion_empty_iff {T : RGTorusShape}
    (C : Finset (RGTorusPattern T)) (M : RGTorusPerfectEdgeMatching T) :
    IsRGBerezinInsertionCompletion ∅ C M ↔ IsAllowedRGFamily M.1 C := by
  let row (e : RGTorusEdgeOrbit T) := (rgBerezinOrbitPair e).1
  let ps := (Finset.univ : Finset (RGTorusPattern T)).toList.filter (fun P => P ∈ C)
  let es := ps.flatMap fun P => P.1.toList
  have hps (P : RGTorusPattern T) : P ∈ ps ↔ P ∈ C := by simp [ps]
  have hes (e : RGTorusEdgeOrbit T) : e ∈ es ↔ ∃ P ∈ C, e ∈ P.1 := by
    simp [es, List.mem_flatMap, hps]
  have hblack (e : RGTorusEdgeOrbit T) : e.1.1 ∈ rgTorusEdgeOrbitSupport e := by
    simp [rgTorusEdgeOrbitSupport]
  have hrow ⦃e f : RGTorusEdgeOrbit T⦄ (he : e ∈ M.1) (hf : f ∈ M.1)
      (h : row e = row f) : e = f := by
    have hcoord : e.1.1.1 = f.1.1.1 := by
      simpa [row, rgBerezinOrbitPair, rgBerezinBlackEndpoint] using
        congrArg (rgBerezinCoordinateIndex T) h
    have hend : e.1.1 = f.1.1 := Prod.ext hcoord (e.1.2.trans f.1.2.symm)
    by_contra hne
    exact (Finset.disjoint_left.mp (M.2.1 e he f hf hne)) (hblack e)
      (hend ▸ hblack f)
  have htest : IsRGBerezinInsertionCompletion ∅ C M ↔
      (es.map row).Nodup ∧ ∀ e ∈ es, e ∈ M.1 := by
    simp [IsRGBerezinInsertionCompletion, es, ps, row, rgInsertedPatternFamilyEdgeList,
      List.map_map, Function.comp_def]
  rw [htest]
  constructor
  · rintro ⟨hn, hsub⟩
    have hn' := List.nodup_flatMap.mp (List.Nodup.of_map row hn)
    intro P hP
    refine ⟨fun e he => hsub e ((hes e).2 ⟨P, hP, he⟩), ?_⟩
    intro Q hQ hne
    apply Finset.disjoint_left.mpr
    intro v hvP hvQ
    obtain ⟨e, he, hev⟩ := Finset.mem_biUnion.mp hvP
    obtain ⟨f, hf, hfv⟩ := Finset.mem_biUnion.mp hvQ
    by_cases hef : e = f
    · subst f
      have hd := List.Pairwise.forall hn'.2 ((hps P).2 hP) ((hps Q).2 hQ) hne
      exact (List.disjoint_left.mp hd) (Finset.mem_toList.mpr he) (Finset.mem_toList.mpr hf)
    · exact (Finset.disjoint_left.mp (M.2.1 e (hsub e ((hes e).2 ⟨P,hP,he⟩))
        f (hsub f ((hes f).2 ⟨Q,hQ,hf⟩)) hef)) hev hfv
  · intro h
    have hsub (e : RGTorusEdgeOrbit T) (he : e ∈ es) : e ∈ M.1 := by
      obtain ⟨P, hP, heP⟩ := (hes e).1 he
      exact (h P hP).1 heP
    refine ⟨List.Nodup.map_on (fun e he f hf hef => hrow (hsub e he) (hsub f hf) hef) ?_, hsub⟩
    apply List.nodup_flatMap.mpr
    refine ⟨fun P _ => Finset.nodup_toList P.1, ?_⟩
    have hnd : ps.Nodup := (Finset.nodup_toList _).filter _
    refine hnd.imp_of_mem ?_
    intro P Q hP hQ hne
    apply List.disjoint_left.mpr
    intro e he hf
    exact (Finset.disjoint_left.mp ((h P ((hps P).1 hP)).2 Q ((hps Q).1 hQ) hne))
      (Finset.mem_biUnion.mpr ⟨e, Finset.mem_toList.mp he, hblack e⟩)
      (Finset.mem_biUnion.mpr ⟨e, Finset.mem_toList.mp hf, hblack e⟩)

private theorem rgBerezinFreeSource_eq_weightedForm {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ) :
    rgBerezinFreeSource T w y A =
      bilinearForm _ (rgBerezinWeightedKernel
        (fun e => rgBerezinEdgeCoefficient T w y e * Complex.exp (A e))) := by
  unfold rgBerezinFreeSource rgBerezinEdges
  rw [← (rgBerezinEdgeCoordinates (T := T)).symm.sum_comp,
    Fintype.sum_prod_type]
  unfold bilinearForm
  apply Finset.sum_congr rfl
  intro b _
  simp only [rgBerezinWeightedKernel, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change _ • pair (rgBerezinOrbitPair (rgBerezinEdgeAt (T := T) b r)).1 _ =
    _ • pair b _
  rw [rgBerezinEdgeAt_black]
  rfl

private theorem rgInsertedPatternFamilyTerm_eq_sourcePairs
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ) (C : Finset (RGTorusPattern T)) :
    let a e := rgBerezinEdgeCoefficient T w y e * Complex.exp (A e)
    let l := rgInsertedPatternFamilyEdgeList C
    rgInsertedPatternFamilyTerm F β ξ hT w y A C =
      (rgInsertedPatternFamilyActivity F β ξ hT C * (l.map a).prod) •
        ((l.map rgBerezinOrbitPair).map fun p => pair p.1 p.2).prod := by
  intro a l
  let ps := (Finset.univ : Finset (RGTorusPattern T)).toList.filter (fun P => P ∈ C)
  let c (P : RGTorusPattern T) : ℂ := F.torusCoefficient β ξ T hT P
  have hActivity : (ps.map c).prod = rgInsertedPatternFamilyActivity F β ξ hT C := by
    have hset : ps.toFinset = C := by ext P; simp [ps]
    unfold rgInsertedPatternFamilyActivity
    rw [← List.prod_toFinset _ ((Finset.nodup_toList _).filter _), hset]
  have hfactor (ls : List (RGTorusPattern T)) :
      (ls.map (rgInsertedPatternTerm F β ξ hT w y A)).prod =
        ((ls.map c).prod * ((ls.flatMap fun P => P.1.toList).map a).prod) •
          (((ls.flatMap fun P => P.1.toList).map rgBerezinOrbitPair).map
            fun p => pair p.1 p.2).prod := by
    induction ls with
    | nil => simp
    | cons P ls ih =>
      simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append,
        List.prod_append]
      rw [ih, rgInsertedPatternTerm, rgBerezinEdgeTermList_factor, smul_smul, smul_mul_assoc,
        mul_smul_comm, smul_smul]
      simp only [a, c, List.map_map, Function.comp_def, rgBerezinOrbitPair]
      congr 1
      ring
  change (ps.map (rgInsertedPatternTerm F β ξ hT w y A)).prod = _
  rw [hfactor, hActivity]
  rfl

/-- The finite-source identity in the proof of Theorem 5.39 [`thm:canonical-local-limit`] on the labelled RG torus.
The source factor is evaluated on the matching's occupied edge orbits.
The expansion is polynomial in the edge weights and applies at singular twists. -/
theorem hmsosCanonicalBerezin_eq_sourceMatchingSum {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ)
    (hξ : ξ ∈ F.parameterRange) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : y 0 = 1)
    (A : RGTorusEdgeOrbit T → ℂ) :
    rgBerezin F β hβ ξ hξ T hT w y hy A =
      ∑ M : RGTorusPerfectEdgeMatching T,
        (rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M) *
          ((rgTorusPatternCompletion (F.torusCoefficient β ξ T hT) M.1 : ℂ) *
            Complex.exp (∑ e ∈ M.1, A e)) := by
  let a (e : RGTorusEdgeOrbit T) := rgBerezinEdgeCoefficient T w y e * Complex.exp (A e)
  let K := rgBerezinWeightedKernel a
  let U := rgBerezinPatternPotential F β ξ T hT w y A
  have hU : IsNilpotent U := by
    have h := rgBerezinPatternPotential_even_scalar F β ξ hT w y A
    exact grassmannEven_zeroScalar_isNilpotent _ h.1 h.2
  have hsplit : IsNilpotent.exp (bilinearForm _ K + U) =
      IsNilpotent.exp U * bilinearExp _ K := by
    rw [IsNilpotent.exp_add_of_commute (bilinearForm_commute K U)
      ⟨_, bilinearForm_pow_eq_zero K⟩ hU, ← bipartiteBilinearExp_eq_nilpotent_exp]
    exact (bilinearExp_commute K (IsNilpotent.exp U)).eq
  change berezin _ (IsNilpotent.exp (rgBerezinFreeSource T w y A + U)) = _
  rw [rgBerezinFreeSource_eq_weightedForm, show rgBerezinWeightedKernel a = K from rfl, hsplit]
  have hexpand := rgBerezin_fixedInsertion_patternFamily_expansion F β ξ hT w y A K 1
  simp only [one_mul] at hexpand
  rw [hexpand]
  calc
    _ = ∑ C : Finset (RGTorusPattern T), ∑ M : RGTorusPerfectEdgeMatching T,
        if IsAllowedRGFamily M.1 C then
          (rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M) *
            (rgInsertedPatternFamilyActivity F β ξ hT C * Complex.exp (∑ e ∈ M.1, A e))
        else 0 := by
      apply Finset.sum_congr rfl
      intro C _
      rw [rgInsertedPatternFamilyTerm_eq_sourcePairs, rgBerezin_forcedEdgeList_integral]
      apply Finset.sum_congr rfl
      intro M _
      have hequiv := patternFamily_completion_empty_iff C M
      simp only [IsRGBerezinInsertionCompletion, Finset.toList_empty, List.nil_append] at hequiv
      by_cases hallowed : IsAllowedRGFamily M.1 C
      · rw [ite_eq_left (hequiv.mpr hallowed), ite_eq_left hallowed]
        have ha : (∏ e ∈ M.1, a e) =
            rgBerezinMatchingEdgeWeight w y M * Complex.exp (∑ e ∈ M.1, A e) := by
          simp only [a, Finset.prod_mul_distrib, Complex.exp_sum, rgBerezinMatchingEdgeWeight]
        rw [ha]
        unfold rgBerezinMatchingSign
        ring
      · rw [ite_eq_right (fun h => hallowed (hequiv.mp h)), ite_eq_right hallowed]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro M _
      unfold rgTorusPatternCompletion
      rw [Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro C _
      split_ifs
      · rw [rgInsertedPatternFamilyActivity, Complex.ofReal_prod]
      · simp

private theorem sourceOrbit_mem_iff_orientation {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) (e : CoefficientRgEdge) :
    rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e) ∈ M.1 ↔
      rgTorusPerfectMatchingOrientationAt M
        (quotientHex (rgPeriodLattice T.basis) (blackVertex e.1)) = e.2 := by
  let v := quotientHex (rgPeriodLattice T.basis) (blackVertex e.1)
  let f := rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e)
  let m := rgTorusPerfectMatchingIncidentEdge M v
  have hv : v.2 = true := rfl
  have hm := rgTorusPerfectMatchingIncidentEdge_mem M v
  have hmv : m.1.1 = v := rgTorusPerfectMatchingIncidentEdge_blackEndpoint M v hv
  have hfv : f.1.1 = v := rfl
  have hdir : f.2 = e.2 := edgeOrientation_blackNeighbor _ _
  change f ∈ M.1 ↔ m.2 = e.2
  constructor
  · intro hf
    have hvf : v ∈ rgTorusEdgeOrbitSupport f := by simp [rgTorusEdgeOrbitSupport, hfv]
    by_cases h : m = f
    · exact (congrArg Prod.snd h).trans hdir
    · exact False.elim ((Finset.disjoint_left.mp (M.2.1 m hm.1 f hf h)) hm.2 hvf)
  · intro h
    have hmf : m = f := Prod.ext (Subtype.ext (hmv.trans hfv.symm)) (h.trans hdir.symm)
    exact hmf ▸ hm.1

private theorem sum_projectedSources_eq {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :
    (∑ e ∈ M.1, torusFirstStepProjectSources T E A e) =
      ∑ e : E, A e * (if rgTorusPerfectMatchingOrientationAt M
        (quotientHex (rgPeriodLattice T.basis) (blackVertex e.1.1)) = e.1.2
        then 1 else 0) := by
  unfold torusFirstStepProjectSources
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_ite_eq]
  simp only [sourceOrbit_mem_iff_orientation, mul_ite, mul_one, mul_zero]

private def liquidEdgeWeightProduct {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (M : RGTorusPerfectEdgeMatching T) : ℝ :=
  ∏ e ∈ M.1, coefficientRgLiquidEdgeWeight w e.2

private theorem interactingWitnessCanonicalWeight_eq {T : RGTorusShape}
    (coeff : RGTorusPattern T → ℝ) (w : LiquidHoneycombWeights)
    (M : RGTorusPerfectEdgeMatching T) :
    interactingWitnessCanonicalWeight coeff w M =
      rgTorusPatternCompletion coeff M.1 * liquidEdgeWeightProduct w M := by
  simp only [interactingWitnessCanonicalWeight, liquidEdgeWeightProduct, coefficientRgLiquidEdgeWeight]

/-- The `ENNReal` canonical weight of `coefficientRgCanonicalLaw` is the real canonical weight of
the ratio form `interactingWitnessCanonicalWeight`. -/
private theorem canonicalWeight_eq_ofReal
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (M : RGTorusPerfectEdgeMatching T) :
    coefficientRgCanonicalWeight F hβ hξ T hT w M =
      ENNReal.ofReal (interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w M) := by
  have hpos : ∀ e : RGTorusEdgeOrbit T, 0 ≤ coefficientRgLiquidEdgeWeight w e.2 := by
    intro e
    unfold coefficientRgLiquidEdgeWeight
    split_ifs
    · exact w.c_pos.le
    · exact w.b_pos.le
    · exact w.a_pos.le
  unfold coefficientRgCanonicalWeight
  rw [interactingWitnessCanonicalWeight_eq, ENNReal.ofReal_mul
    (F.torusWeight_positive β hβ ξ hξ T hT M).le]
  congr 1
  unfold liquidEdgeWeightProduct
  exact (ENNReal.ofReal_prod_of_nonneg (fun e _ => hpos e)).symm

/-- The probability of a finite matching is its real canonical mass divided
by the positive canonical partition sum (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem hmsosCanonicalLaw_toReal_eq_weight
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T)) (M : RGTorusPerfectEdgeMatching T) :
    let weight := interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w
    let Z : ℝ := ∑' N, weight N
    (coefficientRgCanonicalLaw F hβ hξ T hT w hne M).toReal = weight M * Z⁻¹ := by
  intro weight Z
  have hUniv : @Finset.univ (RGTorusPerfectEdgeMatching T) (Fintype.ofFinite _) =
      Finset.univ :=
    congrArg (@Finset.univ (RGTorusPerfectEdgeMatching T)) (Subsingleton.elim _ _)
  have hweight (M : RGTorusPerfectEdgeMatching T) : 0 < weight M := by
    rw [show weight M = _ from interactingWitnessCanonicalWeight_eq _ _ _]
    refine mul_pos (F.torusWeight_positive β hβ ξ hξ T hT M) ?_
    unfold liquidEdgeWeightProduct
    exact Finset.prod_pos fun e _ => by
      unfold coefficientRgLiquidEdgeWeight
      split_ifs <;> first | exact w.c_pos | exact w.b_pos | exact w.a_pos
  have hZsum : Z = ∑ M, weight M := tsum_fintype _
  have hZ : 0 < Z := by
    obtain ⟨M⟩ := hne
    rw [hZsum]
    exact (hweight M).trans_le (Finset.single_le_sum (fun M _ => (hweight M).le) (Finset.mem_univ M))
  rw [coefficientRgCanonicalLaw_apply, hUniv]
  simp_rw [canonicalWeight_eq_ofReal F hβ hξ T hT w]
  have hsum :
      (∑ M, ENNReal.ofReal (weight M)) = ENNReal.ofReal Z := by
    rw [hZsum, ENNReal.ofReal_sum_of_nonneg (fun M _ => (hweight M).le)]
  rw [show (∑ M, ENNReal.ofReal (interactingWitnessCanonicalWeight
      (F.torusCoefficient β ξ T hT) w M)) = ENNReal.ofReal Z from hsum,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (hweight M).le,
    ENNReal.toReal_ofReal hZ.le]

private theorem canonicalSourceMgf_mul_partition
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :
    let weight := interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w
    let Z : ℝ := ∑' M, weight M
    (Z : ℂ) * coefficientRgCanonicalSourceMgf F hβ hξ T hT w hne E A =
      ∑ M, (weight M : ℂ) * Complex.exp (∑ e ∈ M.1, torusFirstStepProjectSources T E A e) := by
  intro weight Z
  have hUniv : @Finset.univ (RGTorusPerfectEdgeMatching T) (Fintype.ofFinite _) =
      Finset.univ :=
    congrArg (@Finset.univ (RGTorusPerfectEdgeMatching T)) (Subsingleton.elim _ _)
  have hweight (M : RGTorusPerfectEdgeMatching T) : 0 < weight M := by
    rw [show weight M = _ from interactingWitnessCanonicalWeight_eq _ _ _]
    refine mul_pos (F.torusWeight_positive β hβ ξ hξ T hT M) ?_
    unfold liquidEdgeWeightProduct
    exact Finset.prod_pos fun e _ => by
      unfold coefficientRgLiquidEdgeWeight
      split_ifs <;> first | exact w.c_pos | exact w.b_pos | exact w.a_pos
  have hZsum : Z = ∑ M, weight M := tsum_fintype _
  have hZ : 0 < Z := by
    obtain ⟨M⟩ := hne
    rw [hZsum]
    exact (hweight M).trans_le (Finset.single_le_sum (fun M _ => (hweight M).le) (Finset.mem_univ M))
  unfold coefficientRgCanonicalSourceMgf
  rw [hUniv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M _
  rw [hmsosCanonicalLaw_toReal_eq_weight F hβ hξ T hT w hne, Complex.ofReal_mul, Complex.ofReal_inv, sum_projectedSources_eq]
  have hcancel : (Z : ℂ) * ((weight M : ℂ) * (Z : ℂ)⁻¹) = (weight M : ℂ) := by
    rw [mul_left_comm, mul_inv_cancel₀ (by exact_mod_cast hZ.ne'), mul_one]
  rw [← mul_assoc (Z : ℂ), hcancel]

private def hmsosWindingParity (p : HexCoord) : TorusParityClass :=
  (torusIntegerParity p.1, torusIntegerParity p.2)

private theorem hmsosParityTwist_eval (τ : TorusParityClass) (p : HexCoord) :
    (freeSectorWindingCharacter (freeSectorParityTwist τ) p : ℂ) =
      (torusParityCharacter τ (hmsosWindingParity p) : ℂ) := by
  rcases τ with ⟨x, y⟩
  rcases p with ⟨u, v⟩
  fin_cases x <;> fin_cases y <;>
    by_cases hu : Even u <;> by_cases hv : Even v <;>
    norm_num [freeSectorParityTwist, freeSectorWindingCharacter, hmsosWindingParity,
      torusIntegerParity, torusParityCharacter, neg_one_zpow_eq_ite, hu, hv]

private theorem hmsosSum_parityCharacter (h g : TorusParityClass) :
    ∑ τ : TorusParityClass, torusParityCharacter τ h * torusParityCharacter τ g =
      if h = g then 4 else 0 := by
  decide +revert

private theorem hmsosNorm_parityCharacter (τ h : TorusParityClass) :
    ‖(torusParityCharacter τ h : ℂ)‖ = 1 := by
  have h : torusParityCharacter τ h = 1 ∨ torusParityCharacter τ h = -1 := by
    decide +revert
  rcases h with h | h <;> simp [h]

private theorem hmsosMatchingSign_cases {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T) :
    rgBerezinMatchingSign M = 1 ∨ rgBerezinMatchingSign M = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign (rgBerezinMatchingPermutation M)) with h | h
  · left; norm_num [rgBerezinMatchingSign, h]
  · right; norm_num [rgBerezinMatchingSign, h]

/-- The unnormalized positive canonical source sum, reconstructed by four
unit characters (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). The same coefficients apply at zero
source and at every amplitude, including singular characters. -/
theorem hmsosCanonicalSourceMgf_mul_partition_eq_fourCharacters
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (hinj : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v)) :
    ∃ (y : TorusParityClass → Fin 3 → ℂ) (a : TorusParityClass → ℂ)
        (hy : ∀ τ, y τ 0 = 1),
        (∀ τ d, ‖y τ d‖ = 1) ∧ (∀ τ, ‖a τ‖ ≤ 1) ∧
      let Z := ∑' M : RGTorusPerfectEdgeMatching T,
        interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w M
      ∀ (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E),
        (Z : ℂ) * coefficientRgCanonicalSourceMgf F hβ hξ T hT w hne E A =
          ∑ τ, a τ * rgBerezin F β hβ ξ hξ T hT w (y τ) (hy τ)
            (torusFirstStepProjectSources T E A) := by
  let parity (M : RGTorusPerfectEdgeMatching T) :=
    hmsosWindingParity (freeSectorMatchingWinding M)
  let sign (h : TorusParityClass) : ℂ :=
    if hh : ∃ M, parity M = h then rgBerezinMatchingSign hh.choose else 1
  have hsign (M : RGTorusPerfectEdgeMatching T) : sign (parity M) = rgBerezinMatchingSign M := by
    have hh : ∃ N, parity N = parity M := ⟨M, rfl⟩
    rw [show sign (parity M) = rgBerezinMatchingSign hh.choose by simp only [sign, dite_eq_left hh]]
    have he : parity hh.choose = parity M := hh.choose_spec
    exact freeSectorMatchingSign_eq_of_evenWinding hinj hh.choose M
      ((torusIntegerParity_eq_iff _ _).mp (congrArg Prod.fst he))
      ((torusIntegerParity_eq_iff _ _).mp (congrArg Prod.snd he))
  have hsignNorm (h : TorusParityClass) : ‖sign h‖ = 1 := by
    by_cases hh : ∃ M, parity M = h
    · rw [show sign h = rgBerezinMatchingSign hh.choose by simp only [sign, dite_eq_left hh]]
      rcases hmsosMatchingSign_cases hh.choose with hs | hs <;> simp [hs]
    · simp only [sign, dite_eq_right hh, norm_one]
  let a (τ : TorusParityClass) : ℂ :=
    (∑ h : TorusParityClass, sign h * (torusParityCharacter τ h : ℂ)) / 4
  have ha (τ : TorusParityClass) : ‖a τ‖ ≤ 1 := by
    rw [show a τ = _ from rfl, norm_div]
    have hterm (h : TorusParityClass) : ‖sign h * (torusParityCharacter τ h : ℂ)‖ = 1 := by
      rw [norm_mul, hsignNorm, hmsosNorm_parityCharacter, mul_one]
    apply (div_le_iff₀ (by norm_num : 0 < ‖(4 : ℂ)‖)).mpr
    refine (norm_sum_le _ _).trans ?_
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    norm_num [TorusParityClass]
  let z (τ : TorusParityClass) := freeSectorReciprocalCellCenter T (freeSectorParityTwist τ) 1
  have hz (τ : TorusParityClass) :
      freeSectorPeriodCharacter T (z τ) = freeSectorParityTwist τ :=
    mem_freeSectorCharacterGrid.mp (freeSectorReciprocalCellCenter_mem T _ 1)
  let g (τ : TorusParityClass) : Circle := freeSectorLatticeCharacter (z τ) (honeycombOffset 0)
  let y (τ : TorusParityClass) (d : Fin 3) : ℂ :=
    (freeSectorLatticeCharacter (z τ) (honeycombOffset d) * (g τ)⁻¹ : Circle)
  let V := Fintype.card (RGTorusBlackVertex T)
  let phase (τ : TorusParityClass) : ℂ := ((g τ ^ V : Circle) : ℂ)
  let a' (τ : TorusParityClass) := a τ * phase τ
  have hy (τ : TorusParityClass) : y τ 0 = 1 := by simp [y, g]
  have hyNorm (τ : TorusParityClass) (d : Fin 3) : ‖y τ d‖ = 1 := Circle.norm_coe _
  have ha' (τ : TorusParityClass) : ‖a' τ‖ ≤ 1 := by
    simpa only [a', norm_mul, phase, Circle.norm_coe, mul_one] using ha τ
  have hphase_ne (τ : TorusParityClass) : phase τ ≠ 0 := by
    intro hz
    have hn : ‖phase τ‖ = 1 := Circle.norm_coe _
    rw [hz, norm_zero] at hn
    norm_num at hn
  have hphase (τ : TorusParityClass) (M : RGTorusPerfectEdgeMatching T) :
      rgBerezinMatchingEdgeWeight w (y τ) M =
        (liquidEdgeWeightProduct w M : ℂ) *
        ((torusParityCharacter τ (parity M) : ℂ) * (phase τ)⁻¹) := by
    simp only [rgBerezinMatchingEdgeWeight, rgBerezinEdgeCoefficient, Finset.prod_mul_distrib]
    congr 1
    · simp only [liquidEdgeWeightProduct, Complex.ofReal_prod, rgBerezinLiquidEdgeWeight,
        coefficientRgLiquidEdgeWeight]
      apply Finset.prod_congr rfl
      intro e _
      split_ifs <;> rfl
    · have hcard : M.1.card = V := by
        rw [← Fintype.card_coe, ← Fintype.card_congr (freeSectorEdgeEquiv M)]
      simp only [y, Circle.coe_mul, Circle.coe_inv, Finset.prod_mul_distrib,
        Finset.prod_const, hcard, phase, Circle.coe_pow, inv_pow]
      congr 1
      let ψ := Circle.coeHom.comp (freeSectorLatticeCharacter (z τ)).toMonoidHom
      change (∏ e ∈ M.1, ψ (Multiplicative.ofAdd (honeycombOffset e.2))) = _
      rw [← map_prod ψ, ← ofAdd_sum, ← freeSectorDisplacement_eq_sum]
      change (freeSectorLatticeCharacter (z τ)
        (freeSectorDisplacement (rgTorusPerfectMatchingOrientationCounts M)) : ℂ) = _
      rw [latticeCharacter_displacement, hz]
      exact hmsosParityTwist_eval τ _
  have hinvert (g : TorusParityClass) :
      ∑ τ, a τ * (torusParityCharacter τ g : ℂ) = sign g := by
    simp only [a, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hchar (h : TorusParityClass) :
        ∑ τ : TorusParityClass, (torusParityCharacter τ h : ℂ) *
          (torusParityCharacter τ g : ℂ) = if h = g then 4 else 0 := by
      exact_mod_cast hmsosSum_parityCharacter h g
    simp_rw [hchar, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  refine ⟨y, a', hy, hyNorm, ha', ?_⟩
  intro Z E A
  rw [canonicalSourceMgf_mul_partition]
  simp_rw [hmsosCanonicalBerezin_eq_sourceMatchingSum, hphase, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  have hcancel : sign (parity M) * rgBerezinMatchingSign M = 1 := by
    rw [hsign]
    rcases hmsosMatchingSign_cases M with hs | hs <;> simp [hs]
  have he (τ : TorusParityClass) :
      a' τ * (rgBerezinMatchingSign M *
        ((liquidEdgeWeightProduct w M : ℂ) *
          ((torusParityCharacter τ (parity M) : ℂ) * (phase τ)⁻¹)) *
          ((rgTorusPatternCompletion (F.torusCoefficient β ξ T hT) M.1 : ℂ) *
            Complex.exp (∑ e ∈ M.1, torusFirstStepProjectSources T E A e))) =
      (a τ * (torusParityCharacter τ (parity M) : ℂ)) *
        (rgBerezinMatchingSign M *
          ((rgTorusPatternCompletion (F.torusCoefficient β ξ T hT) M.1 : ℂ) *
            (liquidEdgeWeightProduct w M : ℂ) *
            Complex.exp (∑ e ∈ M.1, torusFirstStepProjectSources T E A e))) := by
    dsimp only [a']
    field_simp [hphase_ne τ]
  simp_rw [he, ← Finset.sum_mul, hinvert, ← mul_assoc, hcancel, one_mul,
    interactingWitnessCanonicalWeight_eq, Complex.ofReal_mul]

/-- The deleted-determinant reference scale in native weights, with the same
Fourier dispersion and bulk scalar as the normalization contract
(Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
noncomputable def hmsosCanonicalSourceNormalization (T : RGTorusShape)
    (D : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ) (Δ : ℂ) : ℝ :=
  let V : ℝ := (T.basis.a * T.basis.d - T.basis.b * T.basis.c).natAbs
  Real.exp (V * hmsosCanonicalBulkExponent D Δ)

/-- Four-character summation and division by the positive canonical
partition function (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). The finite-volume numerator and
the empty-source lower bound share the same normalization scale, and the
estimate is used beyond both size thresholds. -/
theorem hmsosCanonicalSourceComparison_of_twisted
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (hinj : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (D : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ) (Δ : ℂ)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (S : ℂ)
    {N₀ NE : ℕ} (hN : max N₀ NE ≤ (T.scale : ℕ)) {c C : ℝ} (hc : 0 < c)
    (hden : N₀ ≤ (T.scale : ℕ) →
      c * hmsosCanonicalSourceNormalization T D Δ ≤
        ∑' M : RGTorusPerfectEdgeMatching T,
          interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w M)
    (htwist : NE ≤ (T.scale : ℕ) →
      ∀ (y : Fin 3 → ℂ) (hy : y 0 = 1), (∀ i, ‖y i‖ = 1) →
        ‖rgBerezin F β hβ ξ hξ T hT w y hy (torusFirstStepProjectSources T E A) -
          S * rgBerezin F β hβ ξ hξ T hT w y hy (fun _ => 0)‖ ≤
            C * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) * hmsosCanonicalSourceNormalization T D Δ) :
    ‖coefficientRgCanonicalSourceMgf F hβ hξ T hT w hne E A - S‖ ≤
      (4 * C / c) * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) := by
  let Z := ∑' M : RGTorusPerfectEdgeMatching T,
    interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w M
  let M₀ := hmsosCanonicalSourceNormalization T D Δ
  let x := (T.scale : ℝ) ^ (-(1 / 2) : ℝ)
  obtain ⟨y, a, hy, hyNorm, ha, hsum⟩ :=
    hmsosCanonicalSourceMgf_mul_partition_eq_fourCharacters F hβ hξ T hT w hne hinj
  have hzero : (Z : ℂ) =
      ∑ j, a j * rgBerezin F β hβ ξ hξ T hT w (y j) (hy j) (fun _ => 0) := by
    have hz := hsum E (0 : CoefficientRgFiniteSource E)
    rw [canonicalSourceMgf_mul_partition] at hz
    have hp : torusFirstStepProjectSources T E (0 : CoefficientRgFiniteSource E) =
        fun _ => 0 := by
      funext e
      unfold torusFirstStepProjectSources
      exact Finset.sum_eq_zero fun i _ => by split <;> rfl
    rw [hp] at hz
    simpa only [Z, Finset.sum_const_zero, Complex.exp_zero, mul_one, tsum_fintype,
      Complex.ofReal_sum] using hz
  let B (j : TorusParityClass) := rgBerezin F β hβ ξ hξ T hT w (y j) (hy j)
  let e := ‖coefficientRgCanonicalSourceMgf F hβ hξ T hT w hne E A - S‖
  have hM : 0 < M₀ := Real.exp_pos _
  have hZ : c * M₀ ≤ Z := hden ((le_max_left _ _).trans hN)
  have hZpos : 0 < Z := (mul_pos hc hM).trans_le hZ
  have he : Z * e ≤ 4 * (C * x * M₀) := by
    rw [show Z * e = ‖(Z : ℂ) *
        (coefficientRgCanonicalSourceMgf F hβ hξ T hT w hne E A - S)‖ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hZpos.le], mul_sub,
      hsum E A, mul_comm (Z : ℂ) S, hzero, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : TorusParityClass, C * x * M₀ := by
        apply Finset.sum_le_sum
        intro j _
        change ‖a j * B j (torusFirstStepProjectSources T E A) -
          S * (a j * B j (fun _ => 0))‖ ≤ C * x * M₀
        rw [show a j * B j (torusFirstStepProjectSources T E A) -
            S * (a j * B j (fun _ => 0)) =
          a j * (B j (torusFirstStepProjectSources T E A) - S * B j (fun _ => 0)) by ring,
          norm_mul]
        exact ((mul_le_mul_of_nonneg_right (ha j) (norm_nonneg _)).trans_eq
          (one_mul _)).trans (htwist ((le_max_right _ _).trans hN) _ _ (hyNorm j))
      _ = _ := by simp [TorusParityClass]
  change e ≤ (4 * C / c) * x
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  apply (mul_le_mul_iff_left₀ hM).mp
  calc
    (e * c) * M₀ = (c * M₀) * e := by ring
    _ ≤ Z * e := mul_le_mul_of_nonneg_right hZ (norm_nonneg _)
    _ ≤ 4 * (C * x * M₀) := he
    _ = (4 * C * x) * M₀ := by ring

end

end TiltedIsing.Impl.Transfer

end
