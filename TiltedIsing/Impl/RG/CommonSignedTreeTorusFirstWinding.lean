-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSignedDefect
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveRows
import Mathlib.Tactic

/-! # The first winding entry of a signed residual term

After a common lift of the endpoint and tree positions has been fixed,
the columns of a determinant permutation give an order on the residual
occurrences. Each nonprincipal image vector has one first nonprincipal
entry. This refines the signed defect decomposition without multiplying
by the number of residual entries.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators Classical

private theorem tsum_partition_firstWinding {n : ℕ} {Y : Type*}
    (p : Fin n → Y) (f : (Fin n → Y) → ℂ)
    (hf : Summable (fun y => ‖f y‖)) :
    (∑' y, if y = p then 0 else f y) =
      ∑ k : Fin n, ∑' y, if y k ≠ p k ∧ ∀ j < k, y j = p j then f y else 0 := by
  classical
  let first (k : Fin n) (y : Fin n → Y) :=
    if y k ≠ p k ∧ ∀ j < k, y j = p j then f y else 0
  change (∑' y, if y = p then 0 else f y) = ∑ k, ∑' y, first k y
  have hfirst (k : Fin n) : Summable (first k) := by
    have hnorm : Summable (fun y => ‖first k y‖) :=
      hf.of_nonneg_of_le (fun y => norm_nonneg (first k y)) (fun y => by
        dsimp only [first]
        split
        · exact le_rfl
        · rw [norm_zero]
          exact norm_nonneg (f y))
    exact hnorm.of_norm
  rw [← Summable.tsum_finsetSum (fun k _ => hfirst k)]
  apply tsum_congr
  intro y
  by_cases hy : y = p
  · subst y
    simp [first]
  · rw [ite_eq_right hy]
    let bad := (Finset.univ : Finset (Fin n)).filter (fun j => y j ≠ p j)
    have hbad : bad.Nonempty := by
      by_contra h
      apply hy
      funext j
      by_contra hj
      exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let k := bad.min' hbad
    have hk : y k ≠ p k := (Finset.mem_filter.mp (bad.min'_mem hbad)).2
    have hprev (j : Fin n) (hj : j < k) : y j = p j := by
      by_contra h
      exact (not_le_of_gt hj) (Finset.min'_le _ _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
    rw [Finset.sum_eq_single k]
    · exact (ite_eq_left (And.intro hk hprev)).symm
    · intro j _ hj
      by_cases hjk : j < k
      · simp [first, hprev j hjk]
      · have hkj : k < j := lt_of_le_of_ne (le_of_not_gt hjk) (Ne.symm hj)
        exact ite_eq_right (fun h => hk (h.2 k hkj))
    · simp

/-- Split the signed image defect by the least residual column whose
image differs from the chosen lift. Earlier columns use the principal
image and later columns are unrestricted. -/
theorem finiteVolumeBBF_residualDet_sub_eq_firstWinding
    {n : ℕ} {Y : Type*} (row : Fin n → Fin n → Y → ℂ)
    (principal : Fin n → Fin n → Y) (hs : ∀ i j, Summable (fun y => ‖row i j y‖)) :
    let A : Matrix (Fin n) (Fin n) ℂ := fun i j => ∑' y, row i j y
    let B : Matrix (Fin n) (Fin n) ℂ := fun i j => row i j (principal i j)
    A.det - B.det =
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
        ∑ k : Fin n, ∑' y : Fin n → Y,
          if y k ≠ principal (σ k) k ∧ ∀ j < k, y j = principal (σ j) j then
            ∏ j, row (σ j) j (y j)
          else 0 := by

  classical
  dsimp only
  rw [finiteVolumeBBF_residualDet_sub_eq_winding row principal hs]
  apply Finset.sum_congr rfl
  intro σ _
  apply congrArg (fun z : ℂ => Equiv.Perm.sign σ • z)
  apply tsum_partition_firstWinding
  simp only [norm_prod]
  exact (jetKernelOneStep_fintype_product_rows (fun j y => ‖row (σ j) j y‖)
    (fun j => ∑' y, ‖row (σ j) j y‖) (fun _ _ => norm_nonneg _)
    (fun j => hs (σ j) j) (fun _ => le_rfl)).1

/-- Expand a product of absolutely summable image factors and assign
each nonprincipal image vector to the first position where it differs
from the chosen lift. -/
theorem finiteVolumeBBF_product_sub_eq_firstWinding
    {n : ℕ} {Y : Type*} (row : Fin n → Y → ℂ)
    (principal : Fin n → Y) (hs : ∀ i, Summable (fun y => ‖row i y‖)) :
    (∏ i, ∑' y, row i y) - (∏ i, row i (principal i)) =
      ∑ k : Fin n, ∑' y : Fin n → Y,
        if y k ≠ principal k ∧ ∀ j < k, y j = principal j then
          ∏ j, row j (y j)
        else 0 := by
  let f (y : Fin n → Y) := ∏ i, row i (y i)
  have hf : Summable (fun y => ‖f y‖) := by
    simp only [f, norm_prod]
    exact (jetKernelOneStep_fintype_product_rows (fun i y => ‖row i y‖)
      (fun i => ∑' y, ‖row i y‖) (fun _ _ => norm_nonneg _) hs (fun _ => le_rfl)).1
  have hsum := jetWick_split_product_hasSum row (fun i => ∑' y, row i y) hs
    (fun i => (hs i).of_norm.hasSum)
  change HasSum f (∏ i, ∑' y, row i y) at hsum
  have hsub := hsum.sub (hasSum_ite_eq principal (f principal))
  have hterm : (fun y => f y - (if y = principal then f principal else 0)) =
      (fun y => if y = principal then 0 else f y) := by
    funext y
    by_cases hy : y = principal <;> simp [hy]
  change HasSum (fun y => f y - (if y = principal then f principal else 0)) _ at hsub
  rw [hterm] at hsub
  exact hsub.tsum_eq.symm.trans (tsum_partition_firstWinding principal f hf)

/-- For a fixed signed contraction history, the difference from the
all-principal product is assigned first to endpoint images, next to
selected tree lines, and finally to residual columns. The earlier
factors are principal and the later factors retain their entire image
sums. The residual terms keep the determinant permutation signs. -/
theorem finiteVolumeBBF_row_sub_eq_firstWinding
    {ne nt nr : ℕ} {Ye Yt Yr : Type*}
    (endpoint : Fin ne → Ye → ℂ) (line : Fin nt → Yt → ℂ)
    (residual : Fin nr → Fin nr → Yr → ℂ)
    (e₀ : Fin ne → Ye) (t₀ : Fin nt → Yt) (r₀ : Fin nr → Fin nr → Yr)
    (he : ∀ i, Summable (fun y => ‖endpoint i y‖))
    (ht : ∀ i, Summable (fun y => ‖line i y‖))
    (hr : ∀ i j, Summable (fun y => ‖residual i j y‖)) (phase : ℂ) :
    let E := ∏ i, ∑' y, endpoint i y
    let E₀ := ∏ i, endpoint i (e₀ i)
    let T := ∏ i, ∑' y, line i y
    let T₀ := ∏ i, line i (t₀ i)
    let A : Matrix (Fin nr) (Fin nr) ℂ := fun i j => ∑' y, residual i j y
    let A₀ : Matrix (Fin nr) (Fin nr) ℂ := fun i j => residual i j (r₀ i j)
    let endpointError :=
      ∑ k : Fin ne, ∑' y : Fin ne → Ye,
        if y k ≠ e₀ k ∧ ∀ j < k, y j = e₀ j then ∏ j, endpoint j (y j) else 0
    let lineError :=
      ∑ k : Fin nt, ∑' y : Fin nt → Yt,
        if y k ≠ t₀ k ∧ ∀ j < k, y j = t₀ j then ∏ j, line j (y j) else 0
    let residualError :=
      ∑ σ : Equiv.Perm (Fin nr), Equiv.Perm.sign σ •
        ∑ k : Fin nr, ∑' y : Fin nr → Yr,
          if y k ≠ r₀ (σ k) k ∧ ∀ j < k, y j = r₀ (σ j) j then
            ∏ j, residual (σ j) j (y j)
          else 0
    phase * (E * T * A.det) - phase * (E₀ * T₀ * A₀.det) =
      phase * (endpointError * T * A.det + E₀ * lineError * A.det + E₀ * T₀ * residualError) := by
  intro E E₀ T T₀ A A₀ endpointError lineError residualError
  have hE : E - E₀ = endpointError :=
    finiteVolumeBBF_product_sub_eq_firstWinding endpoint e₀ he
  have hT : T - T₀ = lineError :=
    finiteVolumeBBF_product_sub_eq_firstWinding line t₀ ht
  have hR : A.det - A₀.det = residualError :=
    finiteVolumeBBF_residualDet_sub_eq_firstWinding residual r₀ hr
  rw [← hE, ← hT, ← hR]
  ring

/-- On a fixed common lift, the actual selected tree product has one
nonprincipal contribution for each first differing line. Its entries
are the shell's gauged image covariances on the line occurrences,
indexed by the original slots of the contraction history. -/
theorem sourceRGShellBounds_treeProduct_sub_eq_firstWinding
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    {q t : ℕ} (h : ContractionHistory q t) (u v : Fin q → JetLeg × (ℤ × ℤ)) :
    let s := infraredScale D.shell k
    let F := fun a b : JetLeg => fun z : ℤ × ℤ => τ (infraredLabelFlavor a.1) z *
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (a, z) (b, 0)
    let J : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
        ((u i).1, ((u i).2 : (ℤ × ℤ) ⧸ Γ)) ((v j).1, ((v j).2 : (ℤ × ℤ) ⧸ Γ))
    let J₀ : Matrix (Fin q) (Fin q) ℂ := fun i j => F (u i).1 (v j).1 ((u i).2 - (v j).2)
    let B := fun i => u (jetKernelOneStepHistoryBlackEmbedding h i)
    let W := fun i => v (jetKernelOneStepHistoryWhiteEmbedding h i)
    let row := fun (i : Fin t) (γ : Γ) => F (B i).1 (W i).1 (((B i).2 - (W i).2) + γ.val)
    contractionCovarianceProduct J h - contractionCovarianceProduct J₀ h =
      ∑ k : Fin t, ∑' γ : Fin t → Γ,
        if γ k ≠ 0 ∧ ∀ i < k, γ i = 0 then ∏ i, row i (γ i) else 0 := by
  intro s F J J₀ B W row
  have hrows i := sourceRGShellBounds_unitPairing_hasSum_at_lift Γ τ hτ D k κ c₁ cΓ cGram
    g hm hg (B i).1 (W i).1 ((B i).2 - (W i).2)
  have hJ (i : Fin t) : J (jetKernelOneStepHistoryBlackEmbedding h i)
      (jetKernelOneStepHistoryWhiteEmbedding h i) = ∑' γ, row i γ := by
    rw [(hrows i).2.1.tsum_eq]
    simp only [J, B, W, finiteVolumeJetBBFUnitPairing, QuotientAddGroup.mk_sub, sub_zero, s]
  have hJ₀ (i : Fin t) : J₀ (jetKernelOneStepHistoryBlackEmbedding h i)
      (jetKernelOneStepHistoryWhiteEmbedding h i) = row i 0 := by
    simp [J₀, B, W, row]
  rw [jetKernelOneStep_history_covariance_prod, jetKernelOneStep_history_covariance_prod]
  simp_rw [hJ, hJ₀]
  refine (finiteVolumeBBF_product_sub_eq_firstWinding row (fun _ => 0)
    (fun i => (hrows i).1)).trans ?_
  apply Finset.sum_congr rfl
  intro k _
  apply tsum_congr
  intro γ
  by_cases hγ : γ k ≠ 0 ∧ ∀ i < k, γ i = 0
  · rw [ite_eq_left hγ, ite_eq_left hγ]
  · rw [ite_eq_right hγ, ite_eq_right hγ]

end TiltedIsing.Impl.RG.Packet3
