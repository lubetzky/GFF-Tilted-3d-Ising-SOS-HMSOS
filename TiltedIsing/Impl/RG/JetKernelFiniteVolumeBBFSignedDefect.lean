-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedWinding
import Mathlib.Tactic

/-! # Signed winding terms in a BBF residual determinant

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. After choosing the endpoint and selected tree lifts,
a residual edge is consistent precisely when it joins those same
lifted occurrences. Expanding the residual determinant identifies
the winding terms algebraically. The norm estimate uses the intact
difference of determinants.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- For each permutation of the residual block, precisely one vector
of edge images uses the fixed lifted positions at both endpoints of
every edge. All other vectors contribute to the signed defect. -/
theorem finiteVolumeBBF_residualDet_sub_eq_winding
    {n : ℕ} {Y : Type*} (row : Fin n → Fin n → Y → ℂ)
    (planar : Fin n → Fin n → Y) (hs : ∀ i j, Summable (fun y => ‖row i j y‖)) :
    let A : Matrix (Fin n) (Fin n) ℂ := fun i j => ∑' y, row i j y
    let B : Matrix (Fin n) (Fin n) ℂ := fun i j => row i j (planar i j)
    A.det - B.det =
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
        ∑' y : Fin n → Y, if y = (fun j => planar (σ j) j) then 0
          else ∏ j, row (σ j) j (y j) := by
  classical
  intro A B
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← smul_sub]
  congr 1
  let f (y : Fin n → Y) := ∏ j, row (σ j) j (y j)
  let p (j : Fin n) := planar (σ j) j
  have hf := jetWick_split_product_hasSum (fun j => row (σ j) j)
    (fun j => A (σ j) j) (fun j => hs (σ j) j) (fun j => (hs (σ j) j).of_norm.hasSum)
  have hsingle : HasSum (fun y => if y = p then f p else 0) (f p) :=
    hasSum_ite_eq p (f p)
  have hrest := hf.sub hsingle
  change HasSum (fun y => f y - (if y = p then f p else 0))
    ((∏ j, A (σ j) j) - f p) at hrest
  have he : (fun y => f y - (if y = p then f p else 0)) =
      (fun y => if y = p then 0 else f y) := by
    funext y
    by_cases hy : y = p <;> simp [hy]
  rw [he] at hrest
  exact hrest.tsum_eq.symm

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The image row based at an arbitrary lattice displacement. The
zero image is the gauged bulk pairing at the chosen displacement. -/
theorem sourceRGShellBounds_unitPairing_hasSum_at_lift
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (l m : JetLeg) (x : ℤ × ℤ) :
    let s := infraredScale D.shell k
    let F := fun z : ℤ × ℤ => τ (infraredLabelFlavor l.1) z *
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, z) (m, 0)
    Summable (fun γ : Γ => ‖F (x + γ.val)‖) ∧
      HasSum (fun γ : Γ => F (x + γ.val))
        (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s) (l, (x : Q[Γ])) (m, 0)) ∧
      (∑' γ : Γ, ‖F (x + γ.val)‖) ≤ ∑' z, ‖F z‖ := by
  intro s F
  obtain ⟨S⟩ := hg.1.2
  have hdecay : Summable (fun z => ‖(sourceRGShellPairing D g).value (l, z) (m, 0)‖) := by
    apply (S.line_summable l m).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro z
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp
      (mul_nonneg S.kappa_nonneg (Real.sqrt_nonneg _)))
  have hF : Summable (fun z => ‖F z‖) := by
    simp only [F, norm_mul, hτ, one_mul, jetKernelOneStepUnitPairing,
      jetKernelOneStepJetPairing]
    exact (hdecay.mul_left _).mul_left _
  have hinj : Function.Injective (fun γ : Γ => x + γ.val) :=
    fun _ _ h => Subtype.ext (add_left_cancel h)
  have habs : Summable (fun γ : Γ => ‖F (x + γ.val)‖) := hF.comp_injective hinj
  refine ⟨habs, ?_, habs.tsum_le_tsum_of_inj _ hinj (fun _ _ => norm_nonneg _) (fun _ => le_rfl) hF⟩
  rw [sourceRGShellBounds_unitPairing_eq_image_sum Γ τ hτ D k κ c₁ cΓ cGram g hm hg,
    sub_zero]
  let q : Q[Γ] := x
  let z := infraredTorusImageEquiv Γ (q, 0)
  have hz : (z : Q[Γ]) = (x : Q[Γ]) := infraredTorusImageEquiv_quotient Γ q 0
  let δ : Γ := ⟨z - x, QuotientAddGroup.eq_iff_sub_mem.mp hz⟩
  change HasSum (fun γ : Γ => F (x + γ.val))
    (∑' γ : Γ, F (infraredTorusImageEquiv Γ (q, γ)))
  have he (γ : Γ) : infraredTorusImageEquiv Γ (q, γ) = x + (δ + γ).val := by
    rw [infraredTorusImageEquiv_add]
    change z + γ.val = x + ((z - x) + γ.val)
    abel
  simp_rw [he]
  rw [show (∑' γ : Γ, F (x + (δ + γ).val)) = ∑' γ : Γ, F (x + γ.val) from
    (Equiv.addLeft δ).tsum_eq (fun γ : Γ => F (x + γ.val))]
  exact habs.of_norm.hasSum

/-- The actual interpolated residual block on a lifted occurrence
configuration. The zero period uses the lifted bulk covariance, while
every nonzero residual image vector winds relative to that lift. -/
theorem sourceRGShellBounds_residualDet_sub_eq_winding
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (t : S → ℝ)
    (l m : Fin q → JetLeg × (ℤ × ℤ)) :
    let s := infraredScale D.shell k
    let F := fun a b : JetLeg => fun z : ℤ × ℤ => τ (infraredLabelFlavor a.1) z *
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (a, z) (b, 0)
    let J : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
        ((l i).1, ((l i).2 : Q[Γ])) ((m j).1, ((m j).2 : Q[Γ]))
    let G : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      F (l i).1 (m j).1 ((l i).2 - (m j).2)
    let L := fun i => l (contractionResidualBlack h i)
    let R := fun j => m (contractionResidualWhite h j)
    let W := wickResidualMatrix S b w (fun _ _ => 1) t h
    let row := fun i j (γ : Γ) => W i j *
      F (L i).1 (R j).1 (((L i).2 - (R j).2) + γ.val)
    (wickResidualMatrix S b w J t h).det - (wickResidualMatrix S b w G t h).det =
      ∑ σ : Equiv.Perm (Fin (q - S.toList.length)), Equiv.Perm.sign σ •
        ∑' γ : Fin (q - S.toList.length) → Γ, if γ = 0 then 0 else ∏ j, row (σ j) j (γ j) := by
  classical
  intro s F J G L R W row
  have hrows i j := sourceRGShellBounds_unitPairing_hasSum_at_lift Γ τ hτ D k κ c₁ cΓ cGram
    g hm hg (L i).1 (R j).1 ((L i).2 - (R j).2)
  have hsum i j : Summable (fun γ => ‖row i j γ‖) := by
    simpa only [row, F, norm_mul] using (hrows i j).1.mul_left ‖W i j‖
  have hJ :
      wickResidualMatrix S b w J t h = (fun i j => ∑' γ, row i j γ) := by
    ext i j
    change wickResidualMatrix S b w J t h i j = ∑' γ, row i j γ
    rw [show (∑' γ, row i j γ) = W i j * ∑' γ : Γ,
        F (L i).1 (R j).1 (((L i).2 - (R j).2) + γ.val) from tsum_mul_left]
    rw [(hrows i j).2.1.tsum_eq]
    simp only [J, wickResidualMatrix, W, mul_one, L, R, finiteVolumeJetBBFUnitPairing,
      QuotientAddGroup.mk_sub, sub_zero, s]
  have hG :
      wickResidualMatrix S b w G t h = (fun i j => row i j 0) := by
    ext i j
    simp [wickResidualMatrix, G, W, L, R, row]
  rw [hJ, hG]
  rw [finiteVolumeBBF_residualDet_sub_eq_winding row (fun _ _ => (0 : Γ)) hsum]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  apply tsum_congr
  intro γ
  by_cases hγ : γ = 0
  · have hγ' : γ = fun _ => (0 : Γ) := hγ
    rw [if_pos hγ', if_pos hγ]
  · have hγ' : γ ≠ fun _ => (0 : Γ) := hγ
    rw [if_neg hγ', if_neg hγ]

end TiltedIsing.Impl.RG
