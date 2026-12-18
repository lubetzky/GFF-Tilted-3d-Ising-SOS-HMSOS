-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeMarkedNorm
import TiltedIsing.Impl.RG.JetKernelOneStepWeightGluing
import Mathlib.Tactic

/-! # Gluing the spatial weight on the torus quotient -/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- Every quotient class admits a lift of minimum radius in the norm
that occurs in the jet row. -/
theorem finiteVolumeJetDistance_attained
    (Γ : AddSubgroup (ℤ × ℤ)) (q : (ℤ × ℤ) ⧸ Γ) :
    ∃ x : ℤ × ℤ, (x : (ℤ × ℤ) ⧸ Γ) = q ∧ finiteVolumeJetDistance Γ q = ‖rgIntegerDisplacement x‖ := by
  let r (x : ℤ × ℤ) := max x.1.natAbs x.2.natAbs
  have hr (x : ℤ × ℤ) : ‖rgIntegerDisplacement x‖ = (r x : ℝ) := by
    simp [r, rgIntegerDisplacement, Prod.norm_def, Real.norm_eq_abs, Nat.cast_natAbs]
  have hex : ∃ m : ℕ, ∃ x : ℤ × ℤ, (x : (ℤ × ℤ) ⧸ Γ) = q ∧ r x = m :=
    ⟨_, q.out, Quotient.out_eq q, rfl⟩
  obtain ⟨x, hx, hm⟩ := Nat.find_spec hex
  refine ⟨x, hx, le_antisymm ?_ ?_⟩
  · apply csInf_le
    · exact ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _⟩
    · exact ⟨x, hx, rfl⟩
  · apply le_csInf
    · exact ⟨_, x, hx, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      rw [hr, hr, hm]
      exact_mod_cast Nat.find_min' hex ⟨y, hy, rfl⟩

private theorem finiteVolumeJetDistance_neg
    (Γ : AddSubgroup (ℤ × ℤ)) (q : (ℤ × ℤ) ⧸ Γ) :
    finiteVolumeJetDistance Γ (-q) = finiteVolumeJetDistance Γ q := by
  have h (u : (ℤ × ℤ) ⧸ Γ) : finiteVolumeJetDistance Γ (-u) ≤ finiteVolumeJetDistance Γ u := by
    obtain ⟨x, hx, hdist⟩ := finiteVolumeJetDistance_attained Γ u
    rw [hdist, ← hx]
    change finiteVolumeJetDistance Γ (-(QuotientAddGroup.mk' Γ x)) ≤ _
    rw [← map_neg]
    have he : rgIntegerDisplacement (-x) = -rgIntegerDisplacement x := by
      ext <;> simp [rgIntegerDisplacement]
    exact (finiteVolumeJetDistance_le_lift Γ (-x)).trans_eq (by rw [he, norm_neg])
  exact le_antisymm (h q) (by simpa only [neg_neg] using h (-q))

/-- The quotient distance used in the jet row determines a pseudometric.
Use this structure locally to reuse the spatial tree-gluing inequality. -/
@[expose, instance_reducible] noncomputable def finiteVolumeJetPseudoMetric
    (Γ : AddSubgroup (ℤ × ℤ)) : PseudoMetricSpace ((ℤ × ℤ) ⧸ Γ) where
  dist x y := finiteVolumeJetDistance Γ (x - y)
  dist_self x := by
    rw [sub_self]
    apply le_antisymm
    · simpa [rgIntegerDisplacement] using finiteVolumeJetDistance_le_lift Γ 0
    · exact finiteVolumeJetDistance_nonneg Γ 0
  dist_comm x y := by
    rw [← neg_sub, finiteVolumeJetDistance_neg]
  dist_triangle x y z := by
    obtain ⟨u, hu, hU⟩ := finiteVolumeJetDistance_attained Γ (x - y)
    obtain ⟨v, hv, hV⟩ := finiteVolumeJetDistance_attained Γ (y - z)
    have hsum : ((u + v : ℤ × ℤ) : (ℤ × ℤ) ⧸ Γ) = x - z := by
      change QuotientAddGroup.mk' Γ (u + v) = _
      rw [map_add]
      change (u : (ℤ × ℤ) ⧸ Γ) + (v : (ℤ × ℤ) ⧸ Γ) = _
      rw [hu, hv]
      abel
    have he : rgIntegerDisplacement (u + v) = rgIntegerDisplacement u + rgIntegerDisplacement v := by
      ext <;> simp [rgIntegerDisplacement]
    rw [← hsum, hU, hV]
    exact (finiteVolumeJetDistance_le_lift Γ (u + v)).trans (by rw [he]; exact norm_add_le _ _)

/-- The diameter of a finite occurrence word in the quotient
pseudometric is exactly the diameter in its jet row weight. -/
theorem finiteVolumeJetDiameter_eq_diam
    (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (x : Fin n → (ℤ × ℤ) ⧸ Γ) :
    letI := finiteVolumeJetPseudoMetric Γ
    finiteVolumeJetDiameter Γ x = Metric.diam (Set.range x) := by
  letI := finiteVolumeJetPseudoMetric Γ
  have hdist (i j : Fin n) :
      dist (x i) (x j) =
        (Real.toNNReal (finiteVolumeJetDistance Γ (x i - x j)) : ℝ) :=
    (Real.coe_toNNReal _ dist_nonneg).symm
  refine le_antisymm ?_ ?_
  · change (↑(Finset.univ.sup fun ij : Fin n × Fin n =>
        Real.toNNReal (finiteVolumeJetDistance Γ (x ij.1 - x ij.2))) : ℝ) ≤ _
    rw [← Real.coe_toNNReal _ Metric.diam_nonneg, NNReal.coe_le_coe]
    apply Finset.sup_le
    rintro ⟨i, j⟩ _
    rw [← NNReal.coe_le_coe, ← hdist, Real.coe_toNNReal _ Metric.diam_nonneg]
    exact Metric.dist_le_diam_of_mem (Set.finite_range x).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩
  · apply Metric.diam_le_of_forall_dist_le (NNReal.coe_nonneg _)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hdist]
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (s := Finset.univ)
      (f := fun ij : Fin n × Fin n => Real.toNNReal (finiteVolumeJetDistance Γ (x ij.1 - x ij.2)))
      (Finset.mem_univ (i, j)))

/-- The output weight of a torus contraction is bounded by the product
of its child weights and the weights of its selected spanning-tree lines.
The output may retain any subset of the child occurrences. -/
theorem finiteVolumeJetWeight_tree_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    {n m : ℕ} (arity : Fin (n + 1) → ℕ)
    (child : (i : Fin (n + 1)) → Fin (arity i) → (ℤ × ℤ) ⧸ Γ)
    (output : Fin m → (ℤ × ℤ) ⧸ Γ)
    (houtput : Set.range output ⊆ ⋃ i, Set.range (child i))
    (parent : Fin n → Fin (n + 1)) (hp : ∀ i, (parent i).val ≤ i.val)
    (a b : Fin n → (ℤ × ℤ) ⧸ Γ) (ha : ∀ i, a i ∈ Set.range (child (parent i)))
    (hb : ∀ i, b i ∈ Set.range (child i.succ))
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ output)) ≤
      (∏ i, Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (child i)))) *
        ∏ i, Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ (a i - b i))) := by
  letI := finiteVolumeJetPseudoMetric Γ
  simp only [finiteVolumeJetDiameter_eq_diam]
  have hbound : Bornology.IsBounded (⋃ i, Set.range (child i)) := (Set.toFinite _).isBounded
  have h := Metric.diam_mono houtput hbound
  have hw := Real.exp_le_exp.mpr
     (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hs)) hκ)
  exact hw.trans (jetKernelOneStep_weight_tree_fin n _ parent hp a b ha hb κ s hκ hs)

end TiltedIsing.Impl.RG
