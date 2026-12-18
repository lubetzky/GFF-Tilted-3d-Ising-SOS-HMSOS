-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.GasRepresentationProof
import Mathlib

/-!
# Local estimates from the one-sheet cluster formula

The area estimate in the proof of Proposition 6.23 [`prop:ising-one-sheet-contours`], follows by assigning every
cluster touching a finite interface support to one of its touching plaquettes. This helper
isolates that finite-support summation argument for the concrete contour-cluster carrier.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open scoped symmDiff

/-- A cluster meets a finite interface support when it is anchored at at least one support
plaquette (the proof of Proposition 6.23 [`prop:ising-one-sheet-contours`]). -/
def ClusterMeetsSupport {C X : Type*} (touches : C → X → Bool)
    (c : C) (S : Finset X) : Prop :=
  ∃ x ∈ S, touches c x = true

noncomputable instance instDecidableClusterMeetsSupport {C X : Type*}
    (touches : C → X → Bool) (c : C) (S : Finset X) :
    Decidable (ClusterMeetsSupport touches c S) := Classical.propDecidable _

theorem clusterMeetsSupport_iff {C X : Type*} (touches : C → X → Bool)
    (c : C) (S : Finset X) :
    ClusterMeetsSupport touches c S ↔ ∃ x ∈ S, touches c x = true := by
  rfl

/-- The normalized cluster potential associated to a finite interface support. -/
noncomputable def clusterPotential {C X : Type*} [Countable C]
    (term : C → ℝ) (touches : C → X → Bool) (S : Finset X) : ℝ := by
  classical
  exact -∑' c, if ClusterMeetsSupport touches c S then term c else 0

private theorem supportSum_summable {C X : Type*} [Countable C]
    (S : Finset X) (f : X → C → ℝ)
    (hf : ∀ x ∈ S, Summable (f x)) :
    Summable (fun c => S.sum (fun x => f x c)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
      have hx' : x ∈ insert x S := Finset.mem_insert_self x S
      have hS : ∀ y ∈ S, Summable (f y) := by
        intro y hy
        exact hf y (Finset.mem_insert_of_mem hy)
      simpa only [Finset.sum_insert hx] using (hf x hx').add (ih hS)

private theorem tsum_supportSum {C X : Type*} [Countable C]
    (S : Finset X) (f : X → C → ℝ)
    (hf : ∀ x ∈ S, Summable (f x)) :
    ∑' c, S.sum (fun x => f x c) = S.sum (fun x => ∑' c, f x c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
      have hx' : x ∈ insert x S := Finset.mem_insert_self x S
      have hS : ∀ y ∈ S, Summable (f y) := by
        intro y hy
        exact hf y (Finset.mem_insert_of_mem hy)
      have hsum : Summable (fun c => S.sum (fun y => f y c)) := supportSum_summable S f hS
      calc
        _ = ∑' c, (f x c + S.sum (fun y => f y c)) := by
          simp only [Finset.sum_insert hx]
        _ = (∑' c, f x c) + ∑' c, S.sum (fun y => f y c) :=
          (hf x hx').tsum_add hsum
        _ = (∑' c, f x c) + S.sum (fun y => ∑' c, f y c) := by rw [ih hS]
        _ = (insert x S).sum (fun y => ∑' c, f y c) := by
          rw [Finset.sum_insert hx]

private theorem clusterMass_le_card {C X : Type*} [Countable C] [DecidableEq X]
    (term : C → ℝ) (touches : C → X → Bool) (S : Finset X) (ε : ℝ)
    (hSummable : ∀ A : Finset X,
      Summable (fun c => if ClusterMeetsSupport touches c A then |term c| else 0))
    (hAnchor : ∀ x : X,
      Summable (fun c => if touches c x = true then |term c| else 0) ∧
        (∑' c, if touches c x = true then |term c| else 0) ≤ ε) :
    (∑' c, if ClusterMeetsSupport touches c S then |term c| else 0) ≤ ε * S.card := by
  classical
  let g : X → C → ℝ := fun x c => if touches c x = true then |term c| else 0
  have hsum : Summable (fun c => S.sum (fun x => g x c)) :=
    supportSum_summable S g (fun x hx => (hAnchor x).1)
  have hmajor : ∀ c,
      (if ClusterMeetsSupport touches c S then |term c| else 0) ≤ S.sum (fun x => g x c) := by
    intro c
    by_cases hmeet : ClusterMeetsSupport touches c S
    · rcases hmeet with ⟨x, hx, htouch⟩
      calc
        (if ClusterMeetsSupport touches c S then |term c| else 0) = |term c| := if_pos ⟨x, hx, htouch⟩
        _ = g x c := by simp [g, htouch]
        _ ≤ S.sum (fun y => g y c) := Finset.single_le_sum
          (f := fun y => g y c) (fun y hy => by
            dsimp [g]
            split_ifs <;> positivity) (a := x) hx
    · simp only [if_neg hmeet]
      exact Finset.sum_nonneg fun x hx => by
        dsimp [g]
        split_ifs <;> positivity
  calc
    (∑' c, if ClusterMeetsSupport touches c S then |term c| else 0) ≤
        ∑' c, S.sum (fun x => g x c) := (hSummable S).tsum_le_tsum hmajor hsum
    _ = S.sum (fun x => ∑' c, g x c) := tsum_supportSum S g (fun x hx => (hAnchor x).1)
    _ ≤ S.sum (fun _ => ε) := Finset.sum_le_sum fun x hx => (hAnchor x).2
    _ = ε * S.card := by simp [mul_comm]

private theorem dropReservedAnchor {C X : Type*} [Countable C]
    (term : C → ℝ) (touches : C → X → Bool) (reserveExponent : C → NNReal)
    (ε : ℝ)
    (hAnchored : ∀ x : X,
      Summable (fun c => if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ∧
      (∑' c, if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ≤ ε) :
    ∀ x : X,
      Summable (fun c => if touches c x = true then |term c| else 0) ∧
      (∑' c, if touches c x = true then |term c| else 0) ≤ ε := by
  intro x
  let g : C → ℝ := fun c => if touches c x = true then |term c| else 0
  let f : C → ℝ := fun c => if touches c x = true then
    |term c| * Real.exp (reserveExponent c : ℝ) else 0
  have hgNonneg : ∀ c, 0 ≤ g c := by
    intro c
    by_cases h : touches c x = true <;> simp [g, h]
  have hgf : ∀ c, g c ≤ f c := by
    intro c
    by_cases h : touches c x = true
    · have hreserve : 1 ≤ Real.exp (reserveExponent c : ℝ) := by
        apply Real.one_le_exp
        exact_mod_cast (reserveExponent c).property
      simp only [g, f, if_pos h]
      simpa using mul_le_mul_of_nonneg_left hreserve (abs_nonneg (term c))
    · simp [g, f, h]
  have hgSummable : Summable g := Summable.of_nonneg_of_le hgNonneg hgf (hAnchored x).1
  have hsum := hgSummable.tsum_le_tsum hgf (hAnchored x).1
  exact ⟨hgSummable, hsum.trans (hAnchored x).2⟩

private theorem clusterMeets_symmDiff_left {C X : Type*} [DecidableEq X]
    (touches : C → X → Bool)
    (c : C) (A B : Finset X)
    (hA : ClusterMeetsSupport touches c A)
    (hB : ¬ ClusterMeetsSupport touches c B) :
    ClusterMeetsSupport touches c (A ∆ B) := by
  rcases hA with ⟨x, hxA, htouch⟩
  refine ⟨x, (Finset.mem_symmDiff).2 (Or.inl ⟨hxA, ?_⟩), htouch⟩
  intro hxB
  exact hB ⟨x, hxB, htouch⟩

private theorem clusterMeets_symmDiff_right {C X : Type*} [DecidableEq X]
    (touches : C → X → Bool)
    (c : C) (A B : Finset X)
    (hA : ¬ ClusterMeetsSupport touches c A)
    (hB : ClusterMeetsSupport touches c B) :
    ClusterMeetsSupport touches c (A ∆ B) := by
  rcases hB with ⟨x, hxB, htouch⟩
  refine ⟨x, (Finset.mem_symmDiff).2 (Or.inr ⟨hxB, ?_⟩), htouch⟩
  intro hxA
  exact hA ⟨x, hxA, htouch⟩

/-- Under absolute cluster convergence, the anchored estimate and the cluster formula give the
area bound for the finite-support potential. This is the finite-support algebraic part of
the proof of Proposition 6.23 [`prop:ising-one-sheet-contours`] (§6.6.1 [`sec:ising-bubbles`]); the infinite-height limit is handled separately. -/
theorem clusterPotential_abs_le_area_of_clusterConvergence
    {C X : Type*} [Countable C] [DecidableEq X]
    (term : C → ℝ) (touches : C → X → Bool) (reserveExponent : C → NNReal)
    (U : Finset X → ℝ)
    (ε : ℝ)
    (hClusterConvergence : ∀ A : Finset X,
      Summable (fun c => if ClusterMeetsSupport touches c A then term c else 0) ∧
      Summable (fun c => if ClusterMeetsSupport touches c A then |term c| else 0))
    (hAnchoredClusters : ∀ x : X,
      Summable (fun c => if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ∧
      (∑' c, if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ≤ ε)
    (hUClusters : ∀ A : Finset X, U A = clusterPotential term touches A)
    (A : Finset X) :
    |U A| ≤ ε * A.card := by
  classical
  have hAnchor := dropReservedAnchor term touches reserveExponent ε hAnchoredClusters
  have hbound := clusterMass_le_card term touches A ε
    (fun S => (hClusterConvergence S).2) hAnchor
  have hnormSummable : Summable (fun c =>
      ‖if ClusterMeetsSupport touches c A then term c else 0‖) := by
    simpa only [Real.norm_eq_abs, abs_ite, abs_zero] using (hClusterConvergence A).2
  have habs : |∑' c, if ClusterMeetsSupport touches c A then term c else 0| ≤
      ∑' c, if ClusterMeetsSupport touches c A then |term c| else 0 := by
    simpa only [Real.norm_eq_abs, abs_ite, abs_zero] using
      (norm_tsum_le_tsum_norm hnormSummable)
  calc
    |U A| = |clusterPotential term touches A| := congrArg abs (hUClusters A)
    _ = |-(∑' c, if ClusterMeetsSupport touches c A then term c else 0)| := by
      rw [clusterPotential]
    _ = |∑' c, if ClusterMeetsSupport touches c A then term c else 0| := abs_neg _
    _ ≤ ∑' c, if ClusterMeetsSupport touches c A then |term c| else 0 := habs
    _ ≤ ε * A.card := hbound

/-- Under the same three cluster inputs, the potential changes by at most the anchored constant
times the symmetric-difference area. This is the finite-support algebraic part of the second
estimate in the proof of Proposition 6.23 [`prop:ising-one-sheet-contours`] (§6.6.1 [`sec:ising-bubbles`]). -/
theorem clusterPotential_symmDiff_le_of_clusterConvergence
    {C X : Type*} [Countable C] [DecidableEq X]
    (term : C → ℝ) (touches : C → X → Bool) (reserveExponent : C → NNReal)
    (U : Finset X → ℝ)
    (ε : ℝ)
    (hClusterConvergence : ∀ A : Finset X,
      Summable (fun c => if ClusterMeetsSupport touches c A then term c else 0) ∧
      Summable (fun c => if ClusterMeetsSupport touches c A then |term c| else 0))
    (hAnchoredClusters : ∀ x : X,
      Summable (fun c => if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ∧
      (∑' c, if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ≤ ε)
    (hUClusters : ∀ A : Finset X, U A = clusterPotential term touches A)
    (A B : Finset X) :
    |U A - U B| ≤ ε * (A ∆ B).card := by
  classical
  let f : Finset X → C → ℝ := fun S c =>
    if ClusterMeetsSupport touches c S then term c else 0
  let D := A ∆ B
  have hAnchor := dropReservedAnchor term touches reserveExponent ε hAnchoredClusters
  have hsub : Summable (fun c => f A c - f B c) :=
    (hClusterConvergence A).1.sub (hClusterConvergence B).1
  have htsub : (∑' c, f A c) - ∑' c, f B c = ∑' c, (f A c - f B c) :=
    ((hClusterConvergence A).1.tsum_sub (hClusterConvergence B).1).symm
  have hmass := clusterMass_le_card term touches D ε
    (fun S => (hClusterConvergence S).2) hAnchor
  have hpoint : ∀ c, |f A c - f B c| ≤
      if ClusterMeetsSupport touches c D then |term c| else 0 := by
    intro c
    by_cases hA : ClusterMeetsSupport touches c A <;>
      by_cases hB : ClusterMeetsSupport touches c B
    · simp [f, hA, hB]
      positivity
    · have hD := clusterMeets_symmDiff_left touches c A B hA hB
      simp [f, D, hA, hB, hD]
    · have hD := clusterMeets_symmDiff_right touches c A B hA hB
      simp [f, D, hA, hB, hD]
    · simp [f, hA, hB]
      positivity
  have hboundDiff : |∑' c, (f A c - f B c)| ≤
      ∑' c, if ClusterMeetsSupport touches c D then |term c| else 0 := by
    calc
      |∑' c, (f A c - f B c)| ≤ ∑' c, |f A c - f B c| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsub.norm
      _ ≤ ∑' c, if ClusterMeetsSupport touches c D then |term c| else 0 :=
        hsub.norm.tsum_le_tsum hpoint (hClusterConvergence D).2
  have hUdiff : U A - U B = -∑' c, (f A c - f B c) := by
    rw [hUClusters A, hUClusters B]
    change (-∑' c, f A c) - (-∑' c, f B c) = _
    rw [← htsub]
    ring
  calc
    |U A - U B| = |∑' c, (f A c - f B c)| := by rw [hUdiff, abs_neg]
    _ ≤ ∑' c, if ClusterMeetsSupport touches c D then |term c| else 0 := hboundDiff
    _ ≤ ε * D.card := hmass
    _ = ε * (A ∆ B).card := by rfl

/-- Conditional finite-support helper for the proof of Proposition 6.23 [`prop:ising-one-sheet-contours`]: absolute cluster
convergence, the per-plaquette anchored estimate, and the `eq:ising-U-clusters` formula imply
both finite area bounds (§6.6.1 [`sec:ising-bubbles`]). -/
theorem isingRestrictedGas_finiteBounds_of_clusterConvergence
    {C X : Type*} [Countable C] [DecidableEq X]
    (term : C → ℝ) (touches : C → X → Bool) (reserveExponent : C → NNReal)
    (U : Finset X → ℝ)
    (ε : ℝ)
    (hClusterConvergence : ∀ A : Finset X,
      Summable (fun c => if ClusterMeetsSupport touches c A then term c else 0) ∧
      Summable (fun c => if ClusterMeetsSupport touches c A then |term c| else 0))
    (hAnchoredClusters : ∀ x : X,
      Summable (fun c => if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ∧
      (∑' c, if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ≤ ε)
    (hUClusters : ∀ A : Finset X, U A = clusterPotential term touches A) :
    (∀ A : Finset X, |U A| ≤ ε * A.card) ∧
      ∀ A B : Finset X, |U A - U B| ≤ ε * (A ∆ B).card := by
  constructor
  · intro A
    exact clusterPotential_abs_le_area_of_clusterConvergence
      term touches reserveExponent U ε hClusterConvergence hAnchoredClusters hUClusters A
  · intro A B
    exact clusterPotential_symmDiff_le_of_clusterConvergence
      term touches reserveExponent U ε hClusterConvergence hAnchoredClusters hUClusters A B

/-! The source interface is periodic, so its plaquette carrier is the finite fundamental-cell
set counted by `isingEnergy`. -/

/-- The finite fundamental-cell disagreement-bond support of a bubble-free interface. -/
noncomputable def oneSheetInterfaceSupport
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M) :
    Finset TiltedIsing.Impl.Tetris.Bond :=
  (TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ M I.1.1 I.1.2).toFinset

/-- The finite interface support has exactly the source energy area. -/
theorem oneSheetInterfaceSupport_card
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M) :
    (oneSheetInterfaceSupport n Θ₁ Θ₂ M I).card = TiltedIsing.isingEnergy n I.1.1 := by
  unfold oneSheetInterfaceSupport TiltedIsing.isingEnergy
  exact (Set.ncard_eq_toFinset_card _
    (TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ M I.1.1 I.1.2)).symm

/-- Conditional finite-cylinder estimate for the actual normalized one-sheet logarithm. The
concrete support is the fundamental-cell set counted by `isingEnergy`. It exposes the
finite-volume absolutely convergent cluster formula and its area bounds. The
translation-covariant infinite-height limit remains a separate clause of the source proposition
(the proof of Proposition 6.23 [`prop:ising-one-sheet-contours`]). -/
theorem oneSheetContourFactor_finite_and_clusterBounds_of_clusterConvergence
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    {C : Type*} [Countable C]
    (term : C → ℝ)
    (touches : C → TiltedIsing.Impl.Tetris.Bond → Bool)
    (reserveExponent : C → NNReal)
    (ε : ℝ)
    (hClusterConvergence : ∀ A : Finset TiltedIsing.Impl.Tetris.Bond,
      Summable (fun c => if ClusterMeetsSupport touches c A then term c else 0) ∧
      Summable (fun c => if ClusterMeetsSupport touches c A then |term c| else 0))
    (hAnchoredClusters : ∀ x : TiltedIsing.Impl.Tetris.Bond,
      Summable (fun c => if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ∧
      (∑' c, if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ≤ ε)
    (hUClusters : ∀ I : ErasureInterface n Θ₁ Θ₂ M,
      oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ M I =
        clusterPotential term touches (oneSheetInterfaceSupport n Θ₁ Θ₂ M I)) :
    (∀ I : ErasureInterface n Θ₁ Θ₂ M,
      (oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ M I =
        clusterPotential term touches (oneSheetInterfaceSupport n Θ₁ Θ₂ M I) ∧
        Summable (fun c => if ClusterMeetsSupport touches c
          (oneSheetInterfaceSupport n Θ₁ Θ₂ M I) then term c else 0) ∧
        Summable (fun c => if ClusterMeetsSupport touches c
          (oneSheetInterfaceSupport n Θ₁ Θ₂ M I) then |term c| else 0)) ∧
      oneSheetErasurePartitionFunction β n Θ₁ Θ₂ M I =
        interfaceCompatibleContourPartitionFunction β n Θ₁ Θ₂ M I ∧
      oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ M I ≤ 0 ∧
      |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ M I| ≤
        ε * TiltedIsing.isingEnergy n I.1.1) ∧
      ∀ I I' : ErasureInterface n Θ₁ Θ₂ M,
        |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ M I -
          oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ M I'| ≤
          ε * (oneSheetInterfaceSupport n Θ₁ Θ₂ M I ∆
            oneSheetInterfaceSupport n Θ₁ Θ₂ M I').card := by
  constructor
  · intro I
    have hGas := ising_gas_representation β n Θ₁ Θ₂ M I
    rcases hGas with ⟨_, _, _, _, _, _, hFactor, _, hNonpos⟩
    have hSign : oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ M I ≤ 0 :=
      hNonpos (oneSheetErasurePartitionFunction_pos β n Θ₁ Θ₂ M I)
        (closedContourPartitionFunction_pos β n Θ₁ Θ₂ M)
    have hClusterSize := clusterPotential_abs_le_area_of_clusterConvergence
      term touches reserveExponent (clusterPotential term touches) ε hClusterConvergence
      hAnchoredClusters (fun _ => rfl) (oneSheetInterfaceSupport n Θ₁ Θ₂ M I)
    have hSize : |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ M I| ≤
        ε * (oneSheetInterfaceSupport n Θ₁ Θ₂ M I).card := by
      simpa [hUClusters I] using hClusterSize
    have hConvergenceI := hClusterConvergence (oneSheetInterfaceSupport n Θ₁ Θ₂ M I)
    refine ⟨⟨hUClusters I, hConvergenceI.1, hConvergenceI.2⟩, hFactor, hSign, ?_⟩
    simpa [oneSheetInterfaceSupport_card] using hSize
  · intro I I'
    have hClusterDiff := clusterPotential_symmDiff_le_of_clusterConvergence
      term touches reserveExponent (clusterPotential term touches) ε hClusterConvergence
      hAnchoredClusters (fun _ => rfl) (oneSheetInterfaceSupport n Θ₁ Θ₂ M I)
        (oneSheetInterfaceSupport n Θ₁ Θ₂ M I')
    simpa [hUClusters I, hUClusters I'] using hClusterDiff

end TiltedIsing.Impl.Ising

end
