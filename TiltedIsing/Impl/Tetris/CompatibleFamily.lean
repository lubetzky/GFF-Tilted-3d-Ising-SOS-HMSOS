-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.ActivitiesBudget
public import TiltedIsing.Impl.Tetris.PolymerTorus

@[expose] public section

namespace TiltedIsing.Impl.Tetris

open scoped Classical

/-- The source's pairwise condition for a compatible family of defect supports
(the proof of Proposition 2.14 [`prop:positive-budget`]): distinct supports have no pair of equal
or square-star-adjacent members. -/
def PairwiseNonStarAdjacent (F : Finset (Finset Square)) : Prop :=
  ∀ D ∈ F, ∀ E ∈ F, D ≠ E →
    ∀ x ∈ D, ∀ y ∈ E, x ≠ y ∧ ¬ SqStarAdj x y

/-- The `BudgetCompatible` predicate is exactly the source's pairwise
non-`*`-adjacency condition (the proof of Proposition 2.14 [`prop:positive-budget`]). -/
theorem budgetCompatible_iff_pairwiseNonStarAdjacent
    (F : Finset (Finset Square)) :
    BudgetCompatible F ↔ PairwiseNonStarAdjacent F := by
  classical
  constructor
  · intro h D hD E hE hne x hx y hy
    exact h hD hE hne x hx y hy
  · intro h D hD E hE hne x hx y hy
    exact h D hD E hE hne x hx y hy

/-- The positive-budget family sum is the finite sum of products of defect
activities over precisely the allowed pairwise non-`*`-adjacent support
families (Proposition 2.14 [`prop:positive-budget`]). This is the family-gas clause;
the identification with the configuration fiber partition function is a
separate statement. -/
theorem positiveBudgetSum_eq_compatibleFamilySum (β : ℝ) (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) :
    positiveBudgetSum β h W =
      ∑ F ∈ (budgetSupports h W).powerset.filter PairwiseNonStarAdjacent,
        ∏ D ∈ F, defectActivity β h D := by
  classical
  unfold positiveBudgetSum
  have hfilter : (budgetSupports h W).powerset.filter BudgetCompatible =
      (budgetSupports h W).powerset.filter PairwiseNonStarAdjacent := by
    ext F
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hF, hcompat⟩
      exact ⟨hF, (budgetCompatible_iff_pairwiseNonStarAdjacent F).mp hcompat⟩
    · rintro ⟨hF, hpairwise⟩
      exact ⟨hF, (budgetCompatible_iff_pairwiseNonStarAdjacent F).mpr hpairwise⟩
  rw [hfilter]

/-- A family of isolated plane defects on fixed supports (Lemma 2.11 [`lem:polymer-factorization`]; the proof of Proposition 2.14 [`prop:positive-budget`]). -/
def PlaneDefectFamily (h : Square → ℤ) {k : ℕ} (D : Fin k → Finset Square) :=
  {I : Fin k → Cube → Bool // ∀ i, IsPlaneModification (I i) h (D i)}

/-- The one-step plane fiber whose defect support is a fixed finite union
(Lemma 2.11 [`lem:polymer-factorization`]; the proof of Proposition 2.14 [`prop:positive-budget`]). -/
def PlaneFiberOverFamilySupport (h : Square → ℤ) {k : ℕ}
    (D : Fin k → Finset Square) :=
  {σ : Cube → Bool // IsAdmissiblePreimage σ h ∧
    PlaneDiffSupport σ h = ⋃ i, (D i : Set Square)}

/-- The union of a finite indexed support family, as a finite transverse region. -/
def planeFamilySupport {k : ℕ} (D : Fin k → Finset Square) : Finset Square :=
  Finset.univ.biUnion D

/-- For fixed pairwise separated connected supports, choosing one admissible defect on each
support is equivalent to choosing a preimage whose defect support is their union. This is the
fixed-support fiber bijection in the proof of `prop:positive-budget` (the proof of Proposition 2.14 [`prop:positive-budget`]), obtained from the insertion and unique-decomposition clauses of
`lem:polymer-factorization` (the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
noncomputable def planeFiberFamilyEquiv {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square)
    (hconnected : ∀ i, SqStarConnected (D i : Set Square))
    (hsep : PairwiseSeparatedSupports D) :
    PlaneFiberOverFamilySupport h D ≃ PlaneDefectFamily h D := by
  classical
  refine
    { toFun := fun σ =>
        let dec := polymerFactorization_plane_unique_decomposition h D σ.1 hsep σ.2.1 σ.2.2
        ⟨dec.choose, dec.choose_spec.1.1⟩
      invFun := fun I =>
        ⟨combinePatches h D I.1,
          polymerFactorization_plane_insertion h D I.1 hconnected hsep I.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro σ
    apply Subtype.ext
    dsimp
    let dec := polymerFactorization_plane_unique_decomposition h D σ.1 hsep σ.2.1 σ.2.2
    exact dec.choose_spec.1.2
  · intro I
    apply Subtype.ext
    dsimp
    let σ := combinePatches h D I.1
    let dec := polymerFactorization_plane_unique_decomposition h D σ hsep
      (polymerFactorization_plane_insertion h D I.1 hconnected hsep I.2).1
      ((polymerFactorization_plane_support h D I.1 hsep I.2))
    have hunique := dec.choose_spec.2 I.1 ⟨I.2, rfl⟩
    exact hunique.symm

/-- A plane modification with prescribed charge has dot support equal to its changed-column
support (the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem defectSupport_eq_planeDiffSupport (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) : defectSupport σ = PlaneDiffSupport σ h := by
  have hT : T3EqHeight σ h := by
    intro x z
    have hEq := (admissiblePreimage_iff_tetris_eq σ h).mp hpre
    simpa [sosSpin] using congrFun hEq.2 (x.1, x.2, z)
  have hgraphEq (x : Square) :
      column (sosSpin h) x = fun z => decide (z < h x) := by
    funext z
    simp [column, fiber, setCubeCoord, sosSpin]
  ext x
  change (1 < dots σ x) ↔ column σ x ≠ column (sosSpin h) x
  rw [hgraphEq x]
  have hdot := dots_eq_one_iff_sosGraph_of_T3 σ hpre.1 h hT x
  have hodd := dots_odd σ hpre.1 x
  constructor
  · intro hx hcol
    have hone := hdot.mpr hcol
    omega
  · intro hcol
    by_contra hnot
    rcases hodd with ⟨m, hm⟩
    have hone : dots σ x = 1 := by omega
    exact hcol (hdot.mp hone)

/- The fixed-support statement is deliberately kept separate from a sum over all support
families: the latter additionally needs a finite connected-component carrier for an arbitrary
finite transverse region. -/

theorem planeFamilySupport_eq_iUnion {k : ℕ} (D : Fin k → Finset Square) :
    (planeFamilySupport D : Set Square) = ⋃ i, (D i : Set Square) := by
  ext x
  simp [planeFamilySupport]

/-- The one-support set of admissible plane defects (Lemma 2.11 [`lem:polymer-factorization`]). -/
def PlaneDefects (h : Square → ℤ) (D : Finset Square) :=
  {σ : Cube → Bool // IsPlaneModification σ h D}

/-- Expanding each finite count fiber in the activity definition gives the weighted sum over
the actual admissible preimages with that support (Proposition 2.12 [`prop:correct-count`]; eq. (2.8) [`eq:activity`]). -/
theorem defectActivity_eq_tsum_preimages (β : ℝ) (h : Square → ℤ)
    (D : Finset Square) :
    defectActivity β h D =
      ∑' E : ℕ, ∑' σ : OneStepPreimages h D E,
        ENNReal.ofReal (Real.exp (-β * (E : ℝ))) := by
  classical
  let w : ℕ → ENNReal := fun E =>
    ENNReal.ofReal (Real.exp (-β * (E : ℝ)))
  have hterm (E : ℕ) :
      (oneStepPreimageCount h D E : ENNReal) * w E =
        ∑' σ : OneStepPreimages h D E, w E := by
    letI := (oneStepPreimages_finite h D E).fintype
    have hcard : oneStepPreimageCount h D E = Fintype.card (OneStepPreimages h D E) := by
      simpa [oneStepPreimageCount] using
        (Set.fintypeCard_eq_ncard (OneStepPreimages h D E)).symm
    rw [hcard]
    rw [tsum_fintype]
    simp [w, Finset.sum_const, nsmul_eq_mul]
  calc
    defectActivity β h D = ∑' E : ℕ,
        (oneStepPreimageCount h D E : ENNReal) * w E := by
          rfl
    _ = ∑' E : ℕ, ∑' σ : OneStepPreimages h D E, w E := by
          apply tsum_congr
          exact hterm

/-- Excesses add over independent defects on a fixed separated support family
(the proof of Lemma 2.11 [`lem:polymer-factorization`]; the proof of Proposition 2.14 [`prop:positive-budget`]). -/
theorem planeFamilyExcess_add {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square)
    (hconnected : ∀ i, SqStarConnected (D i : Set Square))
    (hsep : PairwiseSeparatedSupports D) (I : PlaneDefectFamily h D) :
    preimageExcessOn (combinePatches h D I.1) (planeFamilySupport D) =
      ∑ i, preimageExcessOn (I.1 i) (D i) := by
  classical
  let U := planeFamilySupport D
  have hU : (U : Set Square) = ⋃ i, (D i : Set Square) := by
    exact planeFamilySupport_eq_iUnion D
  have hins := polymerFactorization_plane_insertion h D I.1 hconnected hsep I.2
  have hcombined := preimageExcessOn_eq_finiteEnergyDiff
    (combinePatches h D I.1) h hins.1 U
  have hfactor := polymerFactorization_plane_energy h D I.1 hconnected hsep I.2
    (U : Set Square) (Finset.finite_toSet U)
  have hpatchEnergy (i : Fin k) :
      (preimageExcessOn (I.1 i) (D i) : ℤ) =
        (interfaceEnergyOn (I.1 i) (U : Set Square) (Finset.finite_toSet U)
          (I.2 i).1.1.1 : ℤ) -
          interfaceEnergyOn (sosSpin h) (U : Set Square) (Finset.finite_toSet U)
            (sosSpin_hasVerticalEnds h) := by
    have hiSupport : defectSupport (I.1 i) = (D i : Set Square) :=
      (defectSupport_eq_planeDiffSupport (I.1 i) h (I.2 i).1).trans (I.2 i).2
    have hiSubset : D i ⊆ U := by
      intro x hx
      apply Finset.mem_biUnion.mpr
      exact ⟨i, Finset.mem_univ i, hx⟩
    have hlocal := preimageExcessOn_eq_of_subset
      (I.1 i) h (I.2 i).1 (D i) U hiSupport hiSubset
    have henergy := preimageExcessOn_eq_finiteEnergyDiff (I.1 i) h (I.2 i).1 U
    have hcast : (preimageExcessOn (I.1 i) (D i) : ℤ) =
        (preimageExcessOn (I.1 i) U : ℤ) := by exact_mod_cast hlocal.symm
    exact hcast.trans henergy
  have hcast :
      (preimageExcessOn (combinePatches h D I.1) U : ℤ) =
        ∑ i, (preimageExcessOn (I.1 i) (D i) : ℤ) := by
    calc
      _ = (interfaceEnergyOn (combinePatches h D I.1) (U : Set Square)
          (Finset.finite_toSet U) hins.1.1.1 : ℤ) -
          interfaceEnergyOn (sosSpin h) (U : Set Square)
            (Finset.finite_toSet U) (sosSpin_hasVerticalEnds h) := hcombined
      _ = ∑ i, ((interfaceEnergyOn (I.1 i) (U : Set Square)
          (Finset.finite_toSet U) (I.2 i).1.1.1 : ℤ) -
          interfaceEnergyOn (sosSpin h) (U : Set Square)
            (Finset.finite_toSet U) (sosSpin_hasVerticalEnds h)) := hfactor
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hpatchEnergy i).symm
  exact_mod_cast hcast

/-- Separate a function on a finite successor index into its first entry and tail. -/
def finPiSuccEquiv {k : ℕ} (α : Fin (k + 1) → Type*) :
    (∀ i, α i) ≃ α 0 × (∀ i : Fin k, α i.succ) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i
    cases i using Fin.cases <;> rfl
  right_inv p := by
    rcases p with ⟨a, f⟩
    rfl

/-- For a finite indexed family of countable sets, the sum of a product factors into the
product of the sums. The nonnegative extended reals permit this without summability premises. -/
theorem ennreal_tsum_finPi_prod :
    ∀ (k : ℕ) (α : Fin k → Type*) (f : ∀ i, α i → ENNReal),
      (∑' x : ∀ i, α i, ∏ i, f i (x i)) =
        ∏ i, ∑' a : α i, f i a := by
  intro k
  induction k with
  | zero =>
      intro α f
      simp
  | succ k ih =>
      intro α f
      let e := finPiSuccEquiv α
      have hrepr :
          (∑' x : ∀ i : Fin (k + 1), α i, ∏ i, f i (x i)) =
            ∑' p : α 0 × (∀ i : Fin k, α i.succ),
              f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i) := by
        calc
          _ = ∑' p : α 0 × (∀ i : Fin k, α i.succ),
                ∏ i : Fin (k + 1), f i ((e.symm p) i) :=
              (e.symm.tsum_eq fun x : ∀ i : Fin (k + 1), α i =>
                ∏ i : Fin (k + 1), f i (x i)).symm
          _ = _ := by
            apply tsum_congr
            intro p
            rw [Fin.prod_univ_succ]
            simp [e, finPiSuccEquiv]
      calc
        _ = ∑' p : α 0 × (∀ i : Fin k, α i.succ),
              f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i) := hrepr
        _ = ∏ i : Fin (k + 1), ∑' a : α i, f i a := by
          calc
            _ = ∑' a : α 0,
                ∑' x : ∀ i : Fin k, α i.succ,
                  f 0 a * ∏ i : Fin k, f i.succ (x i) := ENNReal.tsum_prod
            _ = (∑' a : α 0, f 0 a) *
                (∑' x : ∀ i : Fin k, α i.succ,
                  ∏ i : Fin k, f i.succ (x i)) := by
                  simp_rw [ENNReal.tsum_mul_left]
                  rw [ENNReal.tsum_mul_right]
            _ = ∏ i : Fin (k + 1), ∑' a : α i, f i a := by
                  rw [ih (fun i : Fin k => α i.succ)
                    (fun i a => f i.succ a)]
                  rw [Fin.prod_univ_succ]

/-- The finite square-star graph induced on a finite transverse region. -/
abbrev supportGraph (U : Finset Square) : SimpleGraph {x // x ∈ U} :=
  sqStarGraph.induce (U : Set Square)

/-- The ambient squares in one connected component of an induced finite region. -/
noncomputable def supportComponentFinset (U : Finset Square)
    (c : (supportGraph U).ConnectedComponent) : Finset Square := by
  classical
  exact (Finset.univ.filter fun x : {x // x ∈ U} =>
      (supportGraph U).connectedComponentMk x = c).image Subtype.val

/-- The finite family of connected components of a finite transverse region. -/
noncomputable def supportComponentFamily (U : Finset Square) :
    Finset (Finset Square) := by
  classical
  exact Finset.univ.image (supportComponentFinset U)

theorem mem_supportComponentFinset (U : Finset Square)
    (c : (supportGraph U).ConnectedComponent) (x : Square) :
    x ∈ supportComponentFinset U c ↔
      ∃ hx : x ∈ U, (supportGraph U).connectedComponentMk ⟨x, hx⟩ = c := by
  classical
  simp [supportComponentFinset]

theorem supportComponentFinset_subset (U : Finset Square)
    (c : (supportGraph U).ConnectedComponent) : supportComponentFinset U c ⊆ U := by
  intro x hx
  exact (mem_supportComponentFinset U c x).mp hx |>.choose

theorem supportComponentFinset_nonempty (U : Finset Square)
    (c : (supportGraph U).ConnectedComponent) :
    (supportComponentFinset U c).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := c.exists_rep
  refine ⟨x.1, (mem_supportComponentFinset U c x.1).mpr ?_⟩
  change (supportGraph U).connectedComponentMk x = c at hx
  exact ⟨x.2, hx⟩

theorem supportComponentFamily_union (U : Finset Square) :
    (supportComponentFamily U).biUnion id = U := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩
    rcases Finset.mem_image.mp hC with ⟨c, -, rfl⟩
    exact supportComponentFinset_subset U c hxC
  · intro hx
    let c := (supportGraph U).connectedComponentMk ⟨x, hx⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨supportComponentFinset U c, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
    · exact (mem_supportComponentFinset U c x).mpr ⟨hx, rfl⟩

theorem supportComponentFinset_connected (U : Finset Square)
    (c : (supportGraph U).ConnectedComponent) :
    SqStarConnected (supportComponentFinset U c : Set Square) := by
  classical
  intro a b ha hb
  obtain ⟨haU, hca⟩ := (mem_supportComponentFinset U c a).mp ha
  obtain ⟨hbU, hcb⟩ := (mem_supportComponentFinset U c b).mp hb
  let a' : {x : {x // x ∈ U} // x ∈ c} := ⟨⟨a, haU⟩, by simpa [hca]⟩
  let b' : {x : {x // x ∈ U} // x ∈ c} := ⟨⟨b, hbU⟩, by simpa [hcb]⟩
  have hab' : c.toSimpleGraph.Reachable a' b' := by
    exact SimpleGraph.ConnectedComponent.connected_toSimpleGraph c |>.preconnected a' b'
  obtain ⟨p⟩ := hab'
  have hchain : ∀ {x y : c}, c.toSimpleGraph.Walk x y →
      Relation.ReflTransGen
        (fun x y : Square => x ∈ supportComponentFinset U c ∧
          y ∈ supportComponentFinset U c ∧ SqStarAdj x y) x.1.1 y.1.1 := by
    intro x y p
    induction p with
    | nil => exact .refl
    | @cons a' b' d' hadj p ih =>
      have haclass : (supportGraph U).connectedComponentMk a'.1 = c := by
        change a'.1 ∈ c
        exact a'.2
      have hbclass : (supportGraph U).connectedComponentMk b'.1 = c := by
        change b'.1 ∈ c
        exact b'.2
      have hamem : a'.1.1 ∈ supportComponentFinset U c :=
        (mem_supportComponentFinset U c a'.1.1).mpr ⟨a'.1.2, haclass⟩
      have hbmem : b'.1.1 ∈ supportComponentFinset U c :=
        (mem_supportComponentFinset U c b'.1.1).mpr ⟨b'.1.2, hbclass⟩
      have hadj' : SqStarAdj a'.1.1 b'.1.1 := hadj
      exact Relation.ReflTransGen.head ⟨hamem, hbmem, hadj'⟩ ih
  exact hchain p

theorem supportComponentFinset_pairwiseSeparated (U : Finset Square) :
    PairwiseNonStarAdjacent (supportComponentFamily U) := by
  classical
  intro A hA B hB hne x hx y hy
  rcases Finset.mem_image.mp hA with ⟨c, -, rfl⟩
  rcases Finset.mem_image.mp hB with ⟨d, -, rfl⟩
  obtain ⟨hxU, hcx⟩ := (mem_supportComponentFinset U c x).mp hx
  obtain ⟨hyU, hdy⟩ := (mem_supportComponentFinset U d y).mp hy
  have hcd : c ≠ d := by
    intro h
    exact hne (by simpa [h])
  constructor
  · intro hxy
    subst y
    exact hcd (hcx.symm.trans hdy)
  · intro hxy
    have hadj : (supportGraph U).Adj ⟨x, hxU⟩ ⟨y, hyU⟩ := hxy
    have heq := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    exact hcd (hcx.symm.trans (heq.trans hdy))

theorem supportComponentFamily_member_connected (U : Finset Square)
    (C : Finset Square) (hC : C ∈ supportComponentFamily U) :
    SqStarConnected (C : Set Square) := by
  rcases Finset.mem_image.mp hC with ⟨c, -, hEq⟩
  rw [← hEq]
  exact supportComponentFinset_connected U c

theorem supportGraph_reachable_of_connected (U B : Finset Square)
    (hBU : B ⊆ U) (hconn : SqStarConnected (B : Set Square))
    {x y : Square} (hx : x ∈ B) (hy : y ∈ B) :
    (supportGraph U).Reachable ⟨x, hBU hx⟩ ⟨y, hBU hy⟩ := by
  classical
  let f : Square → {x // x ∈ U} := fun z =>
    if hz : z ∈ B then ⟨z, hBU hz⟩ else ⟨x, hBU hx⟩
  have hstep : (fun a b : Square => a ∈ B ∧ b ∈ B ∧ SqStarAdj a b) ≤
      Function.onFun (supportGraph U).Adj f := by
    intro a b hab
    simp only [supportGraph, SimpleGraph.induce_adj, f, dif_pos hab.1, dif_pos hab.2.1]
    change SqStarAdj a b
    exact hab.2.2
  have hpath : Relation.ReflTransGen (supportGraph U).Adj (f x) (f y) :=
    @Relation.ReflTransGen.lift Square {z // z ∈ U}
      (fun a b : Square => a ∈ B ∧ b ∈ B ∧ SqStarAdj a b)
      (supportGraph U).Adj f hstep x y (hconn hx hy)
  have hpath' : Relation.ReflTransGen (supportGraph U).Adj
      ⟨x, hBU hx⟩ ⟨y, hBU hy⟩ := by
    simpa [f, hx, hy] using hpath
  exact (SimpleGraph.reachable_iff_reflTransGen _ _).2 hpath'

theorem adjacent_mem_support_of_union (F : Finset (Finset Square))
    (hsep : PairwiseNonStarAdjacent F) {A : Finset Square} (hA : A ∈ F)
    {x y : Square} (hx : x ∈ A) (hy : y ∈ F.biUnion id)
    (hxy : SqStarAdj x y) : y ∈ A := by
  classical
  obtain ⟨B, hB, hyB⟩ := Finset.mem_biUnion.mp hy
  by_cases hBA : B = A
  · simpa [hBA] using hyB
  · have hAB : A ≠ B := by
      intro h
      exact hBA h.symm
    have hnot := hsep A hA B hB hAB x hx y hyB
    exact (hnot.2 hxy).elim

theorem supportComponentFinset_eq_of_family_piece
    (F : Finset (Finset Square))
    (hconn : ∀ A ∈ F, SqStarConnected (A : Set Square))
    (hsep : PairwiseNonStarAdjacent F) {A : Finset Square} (hA : A ∈ F)
    (x : Square) (hxA : x ∈ A)
    (c : (supportGraph (F.biUnion id)).ConnectedComponent)
    (hxc : (supportGraph (F.biUnion id)).connectedComponentMk
      ⟨x, Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩⟩ = c) :
    supportComponentFinset (F.biUnion id) c = A := by
  classical
  let U := F.biUnion id
  have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩
  ext y
  constructor
  · intro hy
    obtain ⟨hyU, hyc⟩ := (mem_supportComponentFinset U c y).mp hy
    have hxc' : (supportGraph U).connectedComponentMk ⟨x, hxU⟩ = c := hxc
    have hxmem : (⟨x, hxU⟩ : {z // z ∈ U}) ∈ c := by
      change (supportGraph U).connectedComponentMk ⟨x, hxU⟩ = c
      exact hxc'
    have hymem : (⟨y, hyU⟩ : {z // z ∈ U}) ∈ c := by
      change (supportGraph U).connectedComponentMk ⟨y, hyU⟩ = c
      exact hyc
    have hreach := c.reachable_of_mem_supp hxmem hymem
    obtain ⟨p⟩ := hreach
    have hwalk : ∀ {u v : {z // z ∈ U}},
        (supportGraph U).Walk u v → u.1 ∈ A → v.1 ∈ A := by
      intro u v p
      induction p with
      | nil => intro hu; exact hu
      | @cons u v w hadj p ih =>
        intro hu
        have hadj' : SqStarAdj u.1 v.1 := hadj
        have hvA := adjacent_mem_support_of_union F hsep hA hu v.2 hadj'
        exact ih hvA
    exact hwalk p hxA
  · intro hyA
    have hyU : y ∈ U := Finset.mem_biUnion.mpr ⟨A, hA, hyA⟩
    have hreach := supportGraph_reachable_of_connected U A
      (by intro z hz; exact Finset.mem_biUnion.mpr ⟨A, hA, hz⟩)
      (hconn A hA) hxA hyA
    have hxy := SimpleGraph.ConnectedComponent.sound hreach
    exact (mem_supportComponentFinset U c y).mpr ⟨hyU, hxy.symm.trans hxc⟩

/-- The connected components of a finite union of pairwise separated connected supports are
exactly those supports (Lemma 2.11 [`lem:polymer-factorization`]; the proof of Proposition 2.14 [`prop:positive-budget`]). -/
theorem supportComponentFamily_eq_of_connectedSeparated
    (F : Finset (Finset Square))
    (hnonempty : ∀ A ∈ F, A.Nonempty)
    (hconn : ∀ A ∈ F, SqStarConnected (A : Set Square))
    (hsep : PairwiseNonStarAdjacent F) :
    supportComponentFamily (F.biUnion id) = F := by
  classical
  let U := F.biUnion id
  have hU : U = F.biUnion id := rfl
  ext A
  constructor
  · intro hA
    rcases Finset.mem_image.mp hA with ⟨c, -, hcA⟩
    obtain ⟨x, hxC⟩ := supportComponentFinset_nonempty U c
    have hxU := supportComponentFinset_subset U c hxC
    obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hxU
    obtain ⟨hxUB, hxc⟩ := (mem_supportComponentFinset U c x).mp hxC
    have hBC := supportComponentFinset_eq_of_family_piece F hconn hsep hB x hxB c hxc
    exact (hcA.symm.trans hBC) ▸ hB
  · intro hA
    obtain ⟨x, hxA⟩ := hnonempty A hA
    have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩
    let c := (supportGraph U).connectedComponentMk ⟨x, hxU⟩
    have hxc : (supportGraph U).connectedComponentMk ⟨x, hxU⟩ = c := rfl
    have hAC := supportComponentFinset_eq_of_family_piece F hconn hsep hA x hxA c hxc
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hAC⟩

/-- Enumerate each member of a finite support family exactly once by a finite successor type. -/
noncomputable def supportFamilyEnum (F : Finset (Finset Square)) :
    Fin (Fintype.card {A // A ∈ F}) → Finset Square := by
  classical
  exact fun i => ((Fintype.equivFin {A // A ∈ F}).symm i).1

theorem supportFamilyEnum_mem (F : Finset (Finset Square))
    (i : Fin (Fintype.card {A // A ∈ F})) :
    supportFamilyEnum F i ∈ F := (Fintype.equivFin {A // A ∈ F}).symm i |>.2

theorem supportFamilyEnum_injective (F : Finset (Finset Square)) :
    Function.Injective (supportFamilyEnum F) := by
  intro i j hij
  have hsub : ((Fintype.equivFin {A // A ∈ F}).symm i : {A // A ∈ F}) =
      (Fintype.equivFin {A // A ∈ F}).symm j := by
    apply Subtype.ext
    exact hij
  exact (Fintype.equivFin {A // A ∈ F}).symm.injective hsub

theorem supportFamilyEnum_union (F : Finset (Finset Square)) :
    (Finset.univ : Finset (Fin (Fintype.card {A // A ∈ F}))).biUnion
      (supportFamilyEnum F) = F.biUnion id := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, -, hxi⟩
    exact Finset.mem_biUnion.mpr ⟨supportFamilyEnum F i,
      supportFamilyEnum_mem F i, hxi⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
    let e := Fintype.equivFin {A // A ∈ F}
    let i := e ⟨A, hA⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    simpa [supportFamilyEnum, e, i] using hxA

theorem supportFamilyEnum_pairwiseSeparated (F : Finset (Finset Square))
    (hsep : PairwiseNonStarAdjacent F) :
    PairwiseSeparatedSupports (supportFamilyEnum F) := by
  classical
  intro i j hij x hx y hy
  have hi : supportFamilyEnum F i ∈ F := supportFamilyEnum_mem F i
  have hj : supportFamilyEnum F j ∈ F := supportFamilyEnum_mem F j
  have hDne : supportFamilyEnum F i ≠ supportFamilyEnum F j := by
    intro hEq
    exact hij (supportFamilyEnum_injective F hEq)
  have hpair := hsep _ hi _ hj hDne x hx y hy
  intro hxy
  rcases hxy with hEq | hAdj
  · exact hpair.1 hEq
  · exact hpair.2 hAdj

/-- The finite transverse region allowed by `W`, formed from all supports whose incident
reference plaquettes lie in `W` (Proposition 2.14 [`prop:positive-budget`]). -/
noncomputable def budgetSupportCarrier (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) : Finset Square :=
  (budgetSupports h W).biUnion id

/-- A one-step preimage whose changed columns lie in the finite transverse region allowed by
`W` (Proposition 2.14 [`prop:positive-budget`]). -/
def PlaneBudgetFiber (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) :=
  {σ : Cube → Bool // IsAdmissiblePreimage σ h ∧
    PlaneDiffSupport σ h ⊆ (budgetSupportCarrier h W : Set Square)}

/-- Every connected component of a finite support contained in the allowed region is itself an
allowed defect support (Proposition 2.14 [`prop:positive-budget`]). -/
theorem supportComponent_mem_budgetSupports (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) (S : Finset Square)
    (hS : S ⊆ budgetSupportCarrier h W) (C : Finset Square)
    (hC : C ∈ supportComponentFamily S) : C ∈ budgetSupports h W := by
  classical
  rcases Finset.mem_image.mp hC with ⟨c, -, rfl⟩
  refine (mem_budgetSupports h W _).mpr ⟨supportComponentFinset_nonempty S c,
    supportComponentFinset_connected S c, ?_⟩
  intro q hq
  obtain ⟨x, hxC, hxInc⟩ := (referenceIncident_iff (supportComponentFinset S c) q.1).mp hq
  have hxS := supportComponentFinset_subset S c hxC
  obtain ⟨D, hD, hxD⟩ := Finset.mem_biUnion.mp (hS hxS)
  have hqD : ReferenceIncident (defectNeighborhood D) q.1 :=
    (referenceIncident_iff D q.1).mpr ⟨x, hxD, hxInc⟩
  exact ((mem_budgetSupports h W D).mp hD).2.2 q hqD

theorem supportComponentFamily_subset_budgetSupports (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) (S : Finset Square)
    (hS : S ⊆ budgetSupportCarrier h W) :
    supportComponentFamily S ⊆ budgetSupports h W := by
  intro C hC
  exact supportComponent_mem_budgetSupports h W S hS C hC

/-- The finite components of a changed-column set form a compatible support family inside the
allowed region (Lemma 2.11 [`lem:polymer-factorization`]; Proposition 2.14 [`prop:positive-budget`]). -/
theorem supportComponentFamily_compatible (S : Finset Square) :
    PairwiseNonStarAdjacent (supportComponentFamily S) :=
  supportComponentFinset_pairwiseSeparated S

/-- The support finset of a preimage in a finite allowed region. -/
noncomputable def planeBudgetFiberSupportFinset (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) (σ : PlaneBudgetFiber h W) :
    Finset Square := by
  classical
  have hfinite : (PlaneDiffSupport σ.1 h).Finite :=
    (Finset.finite_toSet (budgetSupportCarrier h W)).subset σ.2.2
  exact hfinite.toFinset

theorem coe_planeBudgetFiberSupportFinset (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) (σ : PlaneBudgetFiber h W) :
    (planeBudgetFiberSupportFinset h W σ : Set Square) = PlaneDiffSupport σ.1 h := by
  classical
  let hfinite : (PlaneDiffSupport σ.1 h).Finite :=
    (Finset.finite_toSet (budgetSupportCarrier h W)).subset σ.2.2
  change (hfinite.toFinset : Set Square) = PlaneDiffSupport σ.1 h
  exact hfinite.coe_toFinset

/-- A finite compatible family drawn from the supports allowed by `W`
(Proposition 2.14 [`prop:positive-budget`]). -/
abbrev CompatibleBudgetFamilies (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) :=
  {F : Finset (Finset Square) //
    F ∈ (budgetSupports h W).powerset.filter PairwiseNonStarAdjacent}

/-- The finite-support gas carrier: a compatible support family with an admissible modification
on every support (Lemma 2.11 [`lem:polymer-factorization`]; Proposition 2.14 [`prop:positive-budget`]). -/
abbrev CompatibleBudgetFamilyData (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) :=
  Σ F : CompatibleBudgetFamilies h W,
    PlaneDefectFamily h (supportFamilyEnum F.1)

theorem compatibleBudgetFamily_subset {h : Square → ℤ}
    {W : Finset (ReferencePlaquette (sosSpin h))} (F : CompatibleBudgetFamilies h W) :
    F.1 ⊆ budgetSupports h W :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp F.2).1

theorem compatibleBudgetFamily_pairwise {h : Square → ℤ}
    {W : Finset (ReferencePlaquette (sosSpin h))} (F : CompatibleBudgetFamilies h W) :
    PairwiseNonStarAdjacent F.1 := (Finset.mem_filter.mp F.2).2

theorem compatibleBudgetFamily_support {h : Square → ℤ}
    {W : Finset (ReferencePlaquette (sosSpin h))} (F : CompatibleBudgetFamilies h W)
    (i : Fin (Fintype.card {A // A ∈ F.1})) :
    IsBudgetSupport h W (supportFamilyEnum F.1 i) := by
  apply (mem_budgetSupports h W _).mp
  exact compatibleBudgetFamily_subset F (supportFamilyEnum_mem F.1 i)

theorem compatibleBudgetFamily_connected {h : Square → ℤ}
    {W : Finset (ReferencePlaquette (sosSpin h))} (F : CompatibleBudgetFamilies h W)
    (i : Fin (Fintype.card {A // A ∈ F.1})) :
    SqStarConnected (supportFamilyEnum F.1 i : Set Square) :=
  (compatibleBudgetFamily_support F i).2.1

theorem compatibleBudgetFamily_pairwiseSeparated {h : Square → ℤ}
    {W : Finset (ReferencePlaquette (sosSpin h))} (F : CompatibleBudgetFamilies h W) :
    PairwiseSeparatedSupports (supportFamilyEnum F.1) :=
  supportFamilyEnum_pairwiseSeparated F.1 (compatibleBudgetFamily_pairwise F)

/-- The activity is the extended-real Boltzmann sum over the actual one-support modifications
(Proposition 2.12 [`prop:correct-count`]; eq. (2.8) [`eq:activity`]). -/
noncomputable def defectBoltzmannWeight (β : ℝ) (E : ℕ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-β * (E : ℝ)))

/-- The sum over excess-indexed preimage fibers is equivalent to the sum over modifications
with the same support (Proposition 2.12 [`prop:correct-count`]; eq. (2.8) [`eq:activity`]). -/
noncomputable def planeDefectEnergyEquiv (h : Square → ℤ) (D : Finset Square) :
    (Σ E : ℕ, OneStepPreimages h D E) ≃ PlaneDefects h D where
  toFun p := ⟨p.2.1, ⟨p.2.2.1,
    (defectSupport_eq_planeDiffSupport p.2.1 h p.2.2.1).symm.trans p.2.2.2.1⟩⟩
  invFun σ := ⟨preimageExcessOn σ.1 D,
    ⟨σ.1, ⟨σ.2.1,
      ⟨(defectSupport_eq_planeDiffSupport σ.1 h σ.2.1).trans σ.2.2, rfl⟩⟩⟩⟩
  left_inv p := by
    rcases p with ⟨E, ⟨σ, hpre, hsupport, henergy⟩⟩
    cases henergy
    rfl
  right_inv σ := by
    apply Subtype.ext
    rfl

/-- The defect activity is the sum of Boltzmann weights over all admissible modifications
on that support (Proposition 2.12 [`prop:correct-count`]; eq. (2.8) [`eq:activity`]). -/
theorem defectActivity_eq_tsum_planeDefects (β : ℝ) (h : Square → ℤ)
    (D : Finset Square) :
    defectActivity β h D =
      ∑' σ : PlaneDefects h D,
        defectBoltzmannWeight β (preimageExcessOn σ.1 D) := by
  classical
  rw [defectActivity_eq_tsum_preimages]
  calc
    (∑' E : ℕ, ∑' σ : OneStepPreimages h D E,
        ENNReal.ofReal (Real.exp (-β * (E : ℝ)))) =
      ∑' p : Σ E : ℕ, OneStepPreimages h D E, defectBoltzmannWeight β p.1 := by
        rw [← ENNReal.tsum_sigma]
        rfl
    _ = ∑' σ : PlaneDefects h D,
        defectBoltzmannWeight β (preimageExcessOn σ.1 D) := by
          symm
          exact (planeDefectEnergyEquiv h D).symm.tsum_eq
            (fun p => defectBoltzmannWeight β p.1)

/-- A function assigning one admissible modification to each member of a fixed finite support
family (Lemma 2.11 [`lem:polymer-factorization`]; the proof of Proposition 2.14 [`prop:positive-budget`]). -/
noncomputable def planeDefectFamilyPiEquiv {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) :
    PlaneDefectFamily h D ≃ ∀ i, PlaneDefects h (D i) where
  toFun I i := ⟨I.1 i, I.2 i⟩
  invFun J := ⟨fun i => (J i).1, fun i => (J i).2⟩
  left_inv I := by
    apply Subtype.ext
    funext i
    rfl
  right_inv J := by
    funext i
    apply Subtype.ext
    rfl

/-- Boltzmann weights multiply when finite excesses add. -/
theorem defectBoltzmannWeight_sum (β : ℝ) {k : ℕ} (E : Fin k → ℕ) :
    defectBoltzmannWeight β (∑ i, E i) = ∏ i, defectBoltzmannWeight β (E i) := by
  classical
  have harg : -β * ((∑ i, E i : ℕ) : ℝ) = ∑ i, (-β * (E i : ℝ)) := by
    simp [Nat.cast_sum, Finset.mul_sum]
  simp only [defectBoltzmannWeight]
  rw [harg, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
  intro i hi
  positivity

/-- The Boltzmann partition function of the admissible preimages with a fixed union of
pairwise separated connected supports factors into the product of the source defect activities
(the proof of Lemma 2.11 [`lem:polymer-factorization`]; the proof of Proposition 2.14 [`prop:positive-budget`]). This is the fixed-family fiber identity
used in the compatible-family gas sum. -/
noncomputable def planeFixedSupportFiberPartition (β : ℝ) (h : Square → ℤ)
    {k : ℕ} (D : Fin k → Finset Square) : ENNReal :=
  ∑' σ : PlaneFiberOverFamilySupport h D,
    defectBoltzmannWeight β (preimageExcessOn σ.1 (planeFamilySupport D))

/-- Fixed-support fiber partition factorization (the proof of Lemma 2.11 [`lem:polymer-factorization`]; the proof of Proposition 2.14 [`prop:positive-budget`]). Every admissible preimage on the union has a unique isolated modification on
each connected support, and their excesses add. -/
theorem planeFixedSupportFiberPartition_eq_activityProduct {k : ℕ} (β : ℝ)
    (h : Square → ℤ) (D : Fin k → Finset Square)
    (hconnected : ∀ i, SqStarConnected (D i : Set Square))
    (hsep : PairwiseSeparatedSupports D) :
    planeFixedSupportFiberPartition β h D = ∏ i, defectActivity β h (D i) := by
  classical
  let e := planeFiberFamilyEquiv h D hconnected hsep
  calc
    planeFixedSupportFiberPartition β h D =
        ∑' I : PlaneDefectFamily h D,
          defectBoltzmannWeight β
            (preimageExcessOn (combinePatches h D I.1) (planeFamilySupport D)) := by
          unfold planeFixedSupportFiberPartition
          exact (e.symm.tsum_eq (fun σ => defectBoltzmannWeight β
            (preimageExcessOn σ.1 (planeFamilySupport D)))).symm
    _ = ∑' I : PlaneDefectFamily h D,
          ∏ i, defectBoltzmannWeight β (preimageExcessOn (I.1 i) (D i)) := by
          apply tsum_congr
          intro I
          rw [planeFamilyExcess_add h D hconnected hsep I]
          exact defectBoltzmannWeight_sum β _
    _ = ∑' I : ∀ i, PlaneDefects h (D i),
          ∏ i, defectBoltzmannWeight β (preimageExcessOn (I i).1 (D i)) := by
          exact (planeDefectFamilyPiEquiv h D).tsum_eq (fun I =>
            ∏ i, defectBoltzmannWeight β (preimageExcessOn (I i).1 (D i)))
    _ = ∏ i, ∑' I : PlaneDefects h (D i),
          defectBoltzmannWeight β (preimageExcessOn I.1 (D i)) :=
          ennreal_tsum_finPi_prod k (fun i => PlaneDefects h (D i))
            (fun i I => defectBoltzmannWeight β (preimageExcessOn I.1 (D i)))
    _ = ∏ i, defectActivity β h (D i) := by
          congr 1
          funext i
          exact (defectActivity_eq_tsum_planeDefects β h (D i)).symm

/-- The union of the supports in a compatible family stays inside the transverse region
specified by `W`. -/
theorem compatibleFamily_union_subset_budgetCarrier {h : Square → ℤ}
    {W : Finset (ReferencePlaquette (sosSpin h))}
    (F : CompatibleBudgetFamilies h W) : F.1.biUnion id ⊆ budgetSupportCarrier h W := by
  intro x hx
  obtain ⟨D, hD, hxD⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨D, compatibleBudgetFamily_subset F hD, hxD⟩

/-- Re-enumerating a finite support family does not change its union. -/
theorem supportFamilyEnum_union_coe (F : Finset (Finset Square)) :
    (⋃ i : Fin (Fintype.card {A // A ∈ F}),
      (supportFamilyEnum F i : Set Square)) = (F.biUnion id : Set Square) := by
  classical
  rw [← supportFamilyEnum_union]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ,
    true_and]

/-- The support of a finite-region preimage is the union of its connected components, indexed
once each by `supportFamilyEnum`. -/
theorem planeBudgetFiber_support_eq_component_union (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) (σ : PlaneBudgetFiber h W) :
    PlaneDiffSupport σ.1 h =
      ⋃ i : Fin (Fintype.card {A // A ∈ supportComponentFamily
        (planeBudgetFiberSupportFinset h W σ)}),
        (supportFamilyEnum (supportComponentFamily
          (planeBudgetFiberSupportFinset h W σ)) i : Set Square) := by
  rw [← coe_planeBudgetFiberSupportFinset]
  rw [supportFamilyEnum_union_coe, supportComponentFamily_union]

/-- The fixed-support decomposition is invariant under a certified equality of support
families, with the dependent finite index transported along that equality. -/
theorem planeFiberFamilyEquiv_heq_of_supportFamily_eq {h : Square → ℤ}
    {C F : Finset (Finset Square)} (hCF : C = F) (σ : Cube → Bool)
    (hpre : IsAdmissiblePreimage σ h)
    (hCsup : PlaneDiffSupport σ h =
      ⋃ i, (supportFamilyEnum C i : Set Square))
    (hFsup : PlaneDiffSupport σ h =
      ⋃ i, (supportFamilyEnum F i : Set Square))
    (hCconnected : ∀ i, SqStarConnected (supportFamilyEnum C i : Set Square))
    (hCseparated : PairwiseSeparatedSupports (supportFamilyEnum C))
    (hFconnected : ∀ i, SqStarConnected (supportFamilyEnum F i : Set Square))
    (hFseparated : PairwiseSeparatedSupports (supportFamilyEnum F)) :
    HEq
      ((planeFiberFamilyEquiv h (supportFamilyEnum C) hCconnected hCseparated)
        ⟨σ, ⟨hpre, hCsup⟩⟩)
      ((planeFiberFamilyEquiv h (supportFamilyEnum F) hFconnected hFseparated)
        ⟨σ, ⟨hpre, hFsup⟩⟩) := by
  cases hCF
  rfl

/-- The fixed-support decompositions of a finite-region preimage, grouped by their connected
components, form exactly the compatible family data in the positive-budget partition. -/
noncomputable def planeBudgetFiberFamilyEquiv (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) :
    PlaneBudgetFiber h W ≃ CompatibleBudgetFamilyData h W := by
  classical
  let toData : PlaneBudgetFiber h W → CompatibleBudgetFamilyData h W := fun σ => by
    let S := planeBudgetFiberSupportFinset h W σ
    let C := supportComponentFamily S
    have hS : (S : Set Square) ⊆ (budgetSupportCarrier h W : Set Square) := by
      rw [coe_planeBudgetFiberSupportFinset]
      exact σ.2.2
    have hCsub : C ⊆ budgetSupports h W :=
      supportComponentFamily_subset_budgetSupports h W S hS
    have hCpair : PairwiseNonStarAdjacent C := supportComponentFamily_compatible S
    let F : CompatibleBudgetFamilies h W :=
      ⟨C, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hCsub, hCpair⟩⟩
    let D := supportFamilyEnum C
    have hconnected : ∀ i, SqStarConnected (D i : Set Square) := by
      intro i
      exact supportComponentFamily_member_connected S (D i) (supportFamilyEnum_mem C i)
    have hsep : PairwiseSeparatedSupports D :=
      supportFamilyEnum_pairwiseSeparated C hCpair
    have hsupport : PlaneDiffSupport σ.1 h = ⋃ i, (D i : Set Square) := by
      simpa [S, C, D] using planeBudgetFiber_support_eq_component_union h W σ
    exact ⟨F, (planeFiberFamilyEquiv h D hconnected hsep)
      ⟨σ.1, ⟨σ.2.1, hsupport⟩⟩⟩
  let fromData : CompatibleBudgetFamilyData h W → PlaneBudgetFiber h W := fun p => by
    let D := supportFamilyEnum p.1.1
    have hconnected : ∀ i, SqStarConnected (D i : Set Square) :=
      compatibleBudgetFamily_connected p.1
    have hsep : PairwiseSeparatedSupports D :=
      compatibleBudgetFamily_pairwiseSeparated p.1
    let σ := combinePatches h D p.2.1
    have hins := polymerFactorization_plane_insertion h D p.2.1 hconnected hsep p.2.2
    have hsupport := polymerFactorization_plane_support h D p.2.1 hsep p.2.2
    have hunion : (⋃ i, (D i : Set Square)) ⊆
        (budgetSupportCarrier h W : Set Square) := by
      rw [supportFamilyEnum_union_coe]
      exact compatibleFamily_union_subset_budgetCarrier p.1
    refine ⟨σ, ⟨hins.1, ?_⟩⟩
    change PlaneDiffSupport σ h ⊆ _
    rw [hsupport]
    exact hunion
  refine
    { toFun := toData
      invFun := fromData
      left_inv := ?_
      right_inv := ?_ }
  · intro σ
    apply Subtype.ext
    dsimp [toData, fromData]
    let S := planeBudgetFiberSupportFinset h W σ
    let C := supportComponentFamily S
    let F : CompatibleBudgetFamilies h W := by
      let hS : (S : Set Square) ⊆ (budgetSupportCarrier h W : Set Square) := by
        rw [coe_planeBudgetFiberSupportFinset]
        exact σ.2.2
      exact ⟨C, Finset.mem_filter.mpr ⟨
        Finset.mem_powerset.mpr (supportComponentFamily_subset_budgetSupports h W S hS),
        supportComponentFamily_compatible S⟩⟩
    let D := supportFamilyEnum C
    have hconnected : ∀ i, SqStarConnected (D i : Set Square) := by
      intro i
      exact supportComponentFamily_member_connected S (D i) (supportFamilyEnum_mem C i)
    have hsep : PairwiseSeparatedSupports D :=
      supportFamilyEnum_pairwiseSeparated C (supportComponentFamily_compatible S)
    have hsupport : PlaneDiffSupport σ.1 h = ⋃ i, (D i : Set Square) := by
      simpa [S, C, D] using planeBudgetFiber_support_eq_component_union h W σ
    exact congrArg Subtype.val ((planeFiberFamilyEquiv h D hconnected hsep).left_inv
      ⟨σ.1, ⟨σ.2.1, hsupport⟩⟩)
  · intro p
    rcases p with ⟨Fdata, I⟩
    rcases Fdata with ⟨F, hFfamily⟩
    apply Sigma.ext
    · apply Subtype.ext
      let D := supportFamilyEnum F
      have hconnected : ∀ i, SqStarConnected (D i : Set Square) :=
        compatibleBudgetFamily_connected ⟨F, hFfamily⟩
      have hsep : PairwiseSeparatedSupports D :=
        compatibleBudgetFamily_pairwiseSeparated ⟨F, hFfamily⟩
      let σ := combinePatches h D I.1
      have hins := polymerFactorization_plane_insertion h D I.1 hconnected hsep I.2
      have hsupport := polymerFactorization_plane_support h D I.1 hsep I.2
      have hunion : (⋃ i, (D i : Set Square)) ⊆
          (budgetSupportCarrier h W : Set Square) := by
        rw [supportFamilyEnum_union_coe]
        exact compatibleFamily_union_subset_budgetCarrier ⟨F, hFfamily⟩
      let hσ : PlaneBudgetFiber h W := ⟨σ, ⟨hins.1, by
        change PlaneDiffSupport σ h ⊆ _
        rw [hsupport]
        exact hunion⟩⟩
      let S := planeBudgetFiberSupportFinset h W hσ
      have hS : S = F.biUnion id := by
        apply Finset.coe_injective
        calc
          (S : Set Square) = PlaneDiffSupport σ h := by
            calc
              _ = PlaneDiffSupport hσ.1 h := coe_planeBudgetFiberSupportFinset h W hσ
              _ = PlaneDiffSupport σ h := by
                change PlaneDiffSupport σ h = PlaneDiffSupport σ h
                rfl
          _ = ⋃ i, (D i : Set Square) := hsupport
          _ = (F.biUnion id : Set Square) := supportFamilyEnum_union_coe F
      have hC : supportComponentFamily S = F := by
        rw [hS]
        apply supportComponentFamily_eq_of_connectedSeparated
        · intro A hA
          exact ((mem_budgetSupports h W A).mp
            (compatibleBudgetFamily_subset ⟨F, hFfamily⟩ hA)).1
        · intro A hA
          exact ((mem_budgetSupports h W A).mp
            (compatibleBudgetFamily_subset ⟨F, hFfamily⟩ hA)).2.1
        · exact compatibleBudgetFamily_pairwise ⟨F, hFfamily⟩
      simpa [toData, fromData, S, hσ] using hC
    · let D := supportFamilyEnum F
      have hconnected : ∀ i, SqStarConnected (D i : Set Square) :=
        compatibleBudgetFamily_connected ⟨F, hFfamily⟩
      have hsep : PairwiseSeparatedSupports D :=
        compatibleBudgetFamily_pairwiseSeparated ⟨F, hFfamily⟩
      let σ := combinePatches h D I.1
      have hins := polymerFactorization_plane_insertion h D I.1 hconnected hsep I.2
      have hsupport := polymerFactorization_plane_support h D I.1 hsep I.2
      have hunion : (⋃ i, (D i : Set Square)) ⊆
          (budgetSupportCarrier h W : Set Square) := by
        rw [supportFamilyEnum_union_coe]
        exact compatibleFamily_union_subset_budgetCarrier ⟨F, hFfamily⟩
      let hσ : PlaneBudgetFiber h W := ⟨σ, ⟨hins.1, by
        change PlaneDiffSupport σ h ⊆ _
        rw [hsupport]
        exact hunion⟩⟩
      let S := planeBudgetFiberSupportFinset h W hσ
      have hS : S = F.biUnion id := by
        apply Finset.coe_injective
        calc
          (S : Set Square) = PlaneDiffSupport σ h := by
            calc
              _ = PlaneDiffSupport hσ.1 h := coe_planeBudgetFiberSupportFinset h W hσ
              _ = PlaneDiffSupport σ h := by
                change PlaneDiffSupport σ h = PlaneDiffSupport σ h
                rfl
          _ = ⋃ i, (D i : Set Square) := hsupport
          _ = (F.biUnion id : Set Square) := supportFamilyEnum_union_coe F
      have hC : supportComponentFamily S = F := by
        rw [hS]
        apply supportComponentFamily_eq_of_connectedSeparated
        · intro A hA
          exact ((mem_budgetSupports h W A).mp
            (compatibleBudgetFamily_subset ⟨F, hFfamily⟩ hA)).1
        · intro A hA
          exact ((mem_budgetSupports h W A).mp
            (compatibleBudgetFamily_subset ⟨F, hFfamily⟩ hA)).2.1
        · exact compatibleBudgetFamily_pairwise ⟨F, hFfamily⟩
      have hdec : (planeFiberFamilyEquiv h D hconnected hsep)
          ⟨σ, ⟨hins.1, hsupport⟩⟩ = I :=
        (planeFiberFamilyEquiv h D hconnected hsep).right_inv I
      let C := supportComponentFamily S
      have hCconnected : ∀ i, SqStarConnected
          (supportFamilyEnum C i : Set Square) := by
        intro i
        exact supportComponentFamily_member_connected S (supportFamilyEnum C i)
          (supportFamilyEnum_mem C i)
      have hCseparated : PairwiseSeparatedSupports (supportFamilyEnum C) :=
        supportFamilyEnum_pairwiseSeparated C (supportComponentFamily_compatible S)
      have hCsup := planeBudgetFiber_support_eq_component_union h W hσ
      have hdecheq := planeFiberFamilyEquiv_heq_of_supportFamily_eq hC σ hins.1
        hCsup hsupport hCconnected hCseparated hconnected hsep
      dsimp [toData]
      exact hdecheq.trans (heq_of_eq hdec)

/-- The one-step partition sum in the finite transverse region selected by `W`
(the proof of Proposition 2.14 [`prop:positive-budget`]). Its Boltzmann weight is computed on the
finite allowed carrier; this equals the excess on the actual defect support. -/
noncomputable def planeBudgetFiberPartition (β : ℝ) (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) : ENNReal :=
  ∑' σ : PlaneBudgetFiber h W,
    defectBoltzmannWeight β
      (preimageExcessOn σ.1 (budgetSupportCarrier h W))

/-- The energy excess of a family-built configuration is unchanged when measured on the full
finite `W`-carrier instead of the union of its defects. -/
theorem planeBudgetFiberFamilyEquiv_energy {h : Square → ℤ}
    (W : Finset (ReferencePlaquette (sosSpin h)))
    (p : CompatibleBudgetFamilyData h W) :
    preimageExcessOn ((planeBudgetFiberFamilyEquiv h W).symm p).1
        (budgetSupportCarrier h W) =
      preimageExcessOn ((planeBudgetFiberFamilyEquiv h W).symm p).1
        (planeFamilySupport (supportFamilyEnum p.1.1)) := by
  classical
  let F := p.1
  let I := p.2
  let D := supportFamilyEnum F.1
  let σ := (planeBudgetFiberFamilyEquiv h W).symm p
  have hconnected : ∀ i, SqStarConnected (D i : Set Square) :=
    compatibleBudgetFamily_connected F
  have hsep : PairwiseSeparatedSupports D :=
    compatibleBudgetFamily_pairwiseSeparated F
  have hins := polymerFactorization_plane_insertion h D I.1 hconnected hsep I.2
  have hsupport := polymerFactorization_plane_support h D I.1 hsep I.2
  have hσeq : σ.1 = combinePatches h D I.1 := by
    rfl
  have hDsupport : defectSupport σ.1 = (planeFamilySupport D : Set Square) := by
    rw [hσeq]
    calc
      defectSupport (combinePatches h D I.1) =
          PlaneDiffSupport (combinePatches h D I.1) h :=
        defectSupport_eq_planeDiffSupport (combinePatches h D I.1) h hins.1
      _ = ⋃ i, (D i : Set Square) := hsupport
      _ = (planeFamilySupport D : Set Square) :=
        (planeFamilySupport_eq_iUnion D).symm
  have hDsubset : planeFamilySupport D ⊆ budgetSupportCarrier h W := by
    have hUnion : planeFamilySupport D = F.1.biUnion id := by
      apply Finset.coe_injective
      change (planeFamilySupport D : Set Square) = (F.1.biUnion id : Set Square)
      rw [planeFamilySupport_eq_iUnion, supportFamilyEnum_union_coe]
    rw [hUnion]
    exact compatibleFamily_union_subset_budgetCarrier F
  exact preimageExcessOn_eq_of_subset σ.1 h σ.2.1
    (planeFamilySupport D) (budgetSupportCarrier h W) hDsupport hDsubset

/-- The compatible-family gas is precisely the partition function of the finite one-step
fiber selected by `W` (the proof of Proposition 2.14 [`prop:positive-budget`]). Compatibility is exactly
pairwise non-`*`-adjacency, and the finite-region sum is restricted to supports whose
specified reference dots and arrows belong to `W`. -/
theorem positiveBudget_compatibleFamily (β : ℝ) (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) :
    (∀ F : Finset (Finset Square),
        BudgetCompatible F ↔ PairwiseNonStarAdjacent F) ∧
      planeBudgetFiberPartition β h W =
        ∑ F ∈ (budgetSupports h W).powerset.filter PairwiseNonStarAdjacent,
          ∏ D ∈ F, defectActivity β h D := by
  classical
  constructor
  · intro F
    exact budgetCompatible_iff_pairwiseNonStarAdjacent F
  · let e := planeBudgetFiberFamilyEquiv h W
    calc
      planeBudgetFiberPartition β h W =
          ∑' p : CompatibleBudgetFamilyData h W,
            defectBoltzmannWeight β
              (preimageExcessOn (e.symm p).1 (budgetSupportCarrier h W)) := by
          unfold planeBudgetFiberPartition
          exact (e.symm.tsum_eq (fun σ => defectBoltzmannWeight β
            (preimageExcessOn σ.1 (budgetSupportCarrier h W)))).symm
      _ = ∑' F : CompatibleBudgetFamilies h W,
            ∑' I : PlaneDefectFamily h (supportFamilyEnum F.1),
              defectBoltzmannWeight β
                (preimageExcessOn (e.symm ⟨F, I⟩).1 (budgetSupportCarrier h W)) := by
          rw [ENNReal.tsum_sigma']
      _ = ∑' F : CompatibleBudgetFamilies h W,
            ∏ i, defectActivity β h (supportFamilyEnum F.1 i) := by
          apply tsum_congr
          intro F
          have hconnected : ∀ i, SqStarConnected
              (supportFamilyEnum F.1 i : Set Square) :=
            compatibleBudgetFamily_connected F
          have hsep : PairwiseSeparatedSupports (supportFamilyEnum F.1) :=
            compatibleBudgetFamily_pairwiseSeparated F
          calc
            (∑' I : PlaneDefectFamily h (supportFamilyEnum F.1),
                defectBoltzmannWeight β
                  (preimageExcessOn (e.symm ⟨F, I⟩).1 (budgetSupportCarrier h W))) =
                ∑' I : PlaneDefectFamily h (supportFamilyEnum F.1),
                  defectBoltzmannWeight β
                    (preimageExcessOn (combinePatches h (supportFamilyEnum F.1) I.1)
                      (planeFamilySupport (supportFamilyEnum F.1))) := by
              apply tsum_congr
              intro I
              have henergy := planeBudgetFiberFamilyEquiv_energy W ⟨F, I⟩
              have hσeq : (e.symm ⟨F, I⟩).1 =
                  combinePatches h (supportFamilyEnum F.1) I.1 := by
                rfl
              rw [henergy, hσeq]
            _ = ∏ i, defectActivity β h (supportFamilyEnum F.1 i) := by
              let eFixed := planeFiberFamilyEquiv h (supportFamilyEnum F.1) hconnected hsep
              have hReindex :
                  (∑' I : PlaneDefectFamily h (supportFamilyEnum F.1),
                    defectBoltzmannWeight β
                      (preimageExcessOn (combinePatches h (supportFamilyEnum F.1) I.1)
                        (planeFamilySupport (supportFamilyEnum F.1)))) =
                  planeFixedSupportFiberPartition β h (supportFamilyEnum F.1) := by
                unfold planeFixedSupportFiberPartition
                exact eFixed.symm.tsum_eq (fun σ => defectBoltzmannWeight β
                  (preimageExcessOn σ.1 (planeFamilySupport (supportFamilyEnum F.1))))
              rw [hReindex, planeFixedSupportFiberPartition_eq_activityProduct β h
                (supportFamilyEnum F.1) hconnected hsep]
      _ = ∑ F ∈ (budgetSupports h W).powerset.filter PairwiseNonStarAdjacent,
            ∏ D ∈ F, defectActivity β h D := by
          rw [tsum_fintype]
          have huniv :
              (Finset.univ : Finset (CompatibleBudgetFamilies h W)) =
                ((budgetSupports h W).powerset.filter PairwiseNonStarAdjacent).attach := by
            ext F
            simp [CompatibleBudgetFamilies]
          calc
            (∑ F : CompatibleBudgetFamilies h W,
                ∏ i, defectActivity β h (supportFamilyEnum F.1 i)) =
                ∑ F ∈ ((budgetSupports h W).powerset.filter PairwiseNonStarAdjacent).attach,
                  ∏ i, defectActivity β h (supportFamilyEnum F.1 i) := by
                    rw [huniv]
            _ = ∑ F ∈ (budgetSupports h W).powerset.filter PairwiseNonStarAdjacent,
                  ∏ i, defectActivity β h (supportFamilyEnum F i) := by
                    exact Finset.sum_attach
                      ((budgetSupports h W).powerset.filter PairwiseNonStarAdjacent)
                      (fun F => ∏ i, defectActivity β h (supportFamilyEnum F i))
            _ = ∑ F ∈ (budgetSupports h W).powerset.filter PairwiseNonStarAdjacent,
                  ∏ D ∈ F, defectActivity β h D := by
                    apply Finset.sum_congr rfl
                    intro F hF
                    have hprod :
                        (∏ i, defectActivity β h (supportFamilyEnum F i)) =
                          ∏ D ∈ F, defectActivity β h D := by
                      let eF : Fin (Fintype.card {D // D ∈ F}) ≃ {D // D ∈ F} :=
                        (Fintype.equivFin {D // D ∈ F}).symm
                      calc
                        ∏ i, defectActivity β h (supportFamilyEnum F i) =
                            ∏ D : {D // D ∈ F}, defectActivity β h D.1 := by
                              change ∏ i, defectActivity β h (eF i).1 = _
                              exact Equiv.prod_comp eF
                                (fun D => defectActivity β h D.1)
                        _ = ∏ D ∈ F, defectActivity β h D := by
                              have hattach :
                                  (Finset.univ : Finset {D // D ∈ F}) = F.attach := by
                                ext D
                                simp
                              rw [hattach, Finset.prod_attach]
                    exact hprod

end TiltedIsing.Impl.Tetris

end
