-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedChart
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFClassReadout
public import TiltedIsing.Impl.RG.JetKernelOneStepColorNorm
import Mathlib.Tactic

/-! # Complete signed selection sums in the weighted quotient chart

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. Output norms and input-slot variations are computed
before taking any exterior-algebra readout.
-/

@[expose] public section
open Classical
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG
open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private noncomputable def finiteVolumeBBFInputProductMultilinear
    {L X : Type*} {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N) (y : Fin N → L × X) :
    MultilinearMap ℂ
      (fun i => (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ) ℂ :=
  (MultilinearMap.mkPiAlgebra ℂ (Fin (r + 1)) ℂ).compLinearMap fun i =>
    { toFun := fun K => K (fun j => (y ((a.words i).get j)).1)
        (fun j => (y ((a.words i).get j)).2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Encode one selected contraction as a multilinear map on its complete
input site kernels. Each coordinate is a finite sum of products with
the original signed contraction as its covariance coefficient. -/
noncomputable def finiteVolumeBBFSelectedChartMultilinear
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (weight : ℂ) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 2)))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) :
    MultilinearMap ℂ
      (fun i => (Fin (a.words i).length → JetLeg) → (Fin (a.words i).length → Q[Γ]) → ℂ)
      (FiniteVolumeJetChart Γ) where
  toFun K := finiteVolumeJetChartOfDegree Γ κ ρ s hρ hs n
    (finiteVolumeBBFSelectedRelativeRow Γ τ weight a g K)
  map_update_add' K i u v := by
    apply Subtype.ext
    funext ⟨k, α, x⟩
    change _ * finiteVolumeJetRowsOfDegree Γ n
        (finiteVolumeBBFSelectedRelativeRow Γ τ weight a g (Function.update K i (u + v))) k α x =
      _ * finiteVolumeJetRowsOfDegree Γ n
        (finiteVolumeBBFSelectedRelativeRow Γ τ weight a g (Function.update K i u)) k α x +
      _ * finiteVolumeJetRowsOfDegree Γ n
        (finiteVolumeBBFSelectedRelativeRow Γ τ weight a g (Function.update K i v)) k α x
    by_cases hk : n = k
    · subst k
      simp only [finiteVolumeJetRowsOfDegree, dite_eq_left True.intro,
        finiteVolumeBBFSelectedRelativeRow, jetKernelOneStepContraction, tsum_fintype]
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib]
      congr 2
      apply Finset.sum_congr rfl
      intro z _
      let M := finiteVolumeBBFInputProductMultilinear a
        (jetKernelOneStepOccurrences z α (Fin.cons 0 x))
      change M (Function.update K i (u + v)) * _ =
        M (Function.update K i u) * _ + M (Function.update K i v) * _
      rw [M.map_update_add, add_mul]
    · simp [finiteVolumeJetRowsOfDegree, hk]
  map_update_smul' K i c u := by
    apply Subtype.ext
    funext ⟨k, α, x⟩
    change _ * finiteVolumeJetRowsOfDegree Γ n
        (finiteVolumeBBFSelectedRelativeRow Γ τ weight a g (Function.update K i (c • u))) k α x =
      c * (_ * finiteVolumeJetRowsOfDegree Γ n
        (finiteVolumeBBFSelectedRelativeRow Γ τ weight a g (Function.update K i u)) k α x)
    by_cases hk : n = k
    · subst k
      simp only [finiteVolumeJetRowsOfDegree, dite_eq_left True.intro,
        finiteVolumeBBFSelectedRelativeRow, jetKernelOneStepContraction, tsum_fintype]
      have hterm (z : Fin (q + q) → JetLeg × Q[Γ]) :
          jetKernelOneStepInputProduct a (Function.update K i (c • u))
            (jetKernelOneStepOccurrences z α (Fin.cons 0 x)) =
          c * jetKernelOneStepInputProduct a (Function.update K i u)
            (jetKernelOneStepOccurrences z α (Fin.cons 0 x)) :=
        (finiteVolumeBBFInputProductMultilinear a
          (jetKernelOneStepOccurrences z α (Fin.cons 0 x))).map_update_smul K i c u
      simp_rw [hterm, mul_assoc, ← Finset.mul_sum]
      ring
    · simp [finiteVolumeJetRowsOfDegree, hk]

/-- Sum the selected rows at fixed arity and input degrees. Each term is
already encoded in its output degree, so selections retaining different
numbers of legs enter the same chart. -/
noncomputable def finiteVolumeBBFCanonicalChart
    (Γ : AddSubgroup (ℤ × ℤ)) {ι : Type*} [Fintype ι]
    (term : ι → FiniteVolumeJetChart Γ) : FiniteVolumeJetChart Γ :=
  ∑ i, term i

/-- The coefficient readout of the assembled chart is the signed sum
of selected readouts. -/
theorem finiteVolumeBBFCanonicalChart_readout
    (Γ : AddSubgroup (ℤ × ℤ)) {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℂ E]
    (term : ι → FiniteVolumeJetChart Γ) (read : FiniteVolumeJetChart Γ →ₗ[ℂ] E) :
    read (finiteVolumeBBFCanonicalChart Γ term) = ∑ i, read (term i) :=
  map_sum read term Finset.univ

/-- At fixed input degrees the bulk counting theorem applies directly to
the sum of the actual quotient charts, given the selected norm
comparisons and the disjoint partition of the original input color masses. -/
theorem finiteVolumeBBFCanonicalChart_norm_le_of_datum
    (Γ : AddSubgroup (ℤ × ℤ)) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r : ℕ} (f : Fin (r + 1) → ℕ) (E : Finset (Fin (r + 1) → ℕ))
    (hE : E ⊆ Fintype.piFinset (fun i => Finset.range (f i + 1)))
    (mass : Fin (r + 1) → ℝ) (hmass : ∀ i, 0 ≤ mass i)
    (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (B : (e : {e // e ∈ E}) → JetKernelOneStepSelections f e.val → Type*)
    [∀ e S, Fintype (B e S)]
    (sectorMass : (e : {e // e ∈ E}) → (S : JetKernelOneStepSelections f e.val) →
      B e S → Fin (r + 1) → ℝ)
    (hpartition : ∀ e S, (∑ b, ∏ i, sectorMass e S b i) ≤ ∏ i, mass i)
    (D : (e : {e // e ∈ E}) → (S : JetKernelOneStepSelections f e.val) →
      (b : B e S) → JetKernelOneStepNormData JetLeg Q[Γ] H f e.val (sectorMass e S b) lam)
    (term : (e : {e // e ∈ E}) → (S : JetKernelOneStepSelections f e.val) →
      B e S → FiniteVolumeJetChart Γ)
    (hterm : ∀ e S b, ‖term e S b‖ ≤ (D e S b).norm a τ) :
    let out := finiteVolumeBBFCanonicalChart Γ
      (fun i : Σ (e : {e // e ∈ E}) (S : JetKernelOneStepSelections f e.val), B e S =>
        term i.1 i.2.1 i.2.2)
    ‖out‖ ≤ ∑ e, ∑ S, ∑ b, ‖term e S b‖ ∧
      (∑ e, ∑ S, ∑ b, ‖term e S b‖) ≤
        jetKernelOneStepCountedBranching f a τ lam * ∏ i, mass i := by
  dsimp only [finiteVolumeBBFCanonicalChart]
  constructor
  · simpa only [Fintype.sum_sigma] using
      (norm_sum_le Finset.univ (fun i : Σ (e : {e // e ∈ E})
        (S : JetKernelOneStepSelections f e.val), B e S => term i.1 i.2.1 i.2.2))
  · refine (Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun S _ =>
      Finset.sum_le_sum (fun b _ => hterm e S b)))).trans ?_
    exact jetKernelOneStep_color_degree_norm_of_partition_le f E hE mass hmass
      a τ lam ha hτ hlam B sectorMass hpartition D

end TiltedIsing.Impl.RG
