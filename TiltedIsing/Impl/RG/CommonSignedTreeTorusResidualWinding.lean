-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelChart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFirstWinding
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedDatumTransport
import Mathlib.Tactic

/-! # The first residual image on a compatible lift -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical MeasureTheory
open scoped BigOperators

/-- Image expansion of a residual entry with the forest interpolation
factor already applied. The zero image is taken on the same lifted
positions as the ordered endpoint and selected tree factors. -/
@[expose] noncomputable def shellResidualImage
    (Γ : AddSubgroup Pt) (τ : Fin 2 → AddChar Pt ℂ)
    (D : AdaptedInfraredCutoffData) (g : Fin 2 → (ℝ × ℝ) → ℂ) (s cGram : ℝ)
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (t : S → ℝ)
    (l m : Fin q → JetLeg × Pt) (i j : Fin (q - S.toList.length)) (γ : Γ) : ℂ :=
  let L := l (contractionResidualBlack h i)
  let R := m (contractionResidualWhite h j)
  wickResidualMatrix S b w (fun _ _ => 1) t h i j *
    finiteVolumeBBFLiftedUnitPairing D τ g s cGram (L.1,L.2 + γ.val) R

/-- The signed BBF determinant defect at the actual interpolated minor
is assigned to the first nonzero residual image. It uses actual
covariance images, without any invertibility hypothesis on the minor. -/
theorem sourceRGShellBounds_residualDet_sub_eq_firstWinding
    (Γ : AddSubgroup Pt) [Fintype (Pt ⧸ Γ)]
    (τ : Fin 2 → AddChar Pt ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (t : S → ℝ)
    (l m : Fin q → JetLeg × Pt) :
    let s := infraredScale D.shell k
    let J : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
        ((l i).1, ((l i).2 : Pt ⧸ Γ)) ((m j).1, ((m j).2 : Pt ⧸ Γ))
    let G : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      finiteVolumeBBFLiftedUnitPairing D τ g s cGram (l i) (m j)
    let row := shellResidualImage Γ τ D g s cGram S b w h t l m
    (wickResidualMatrix S b w J t h).det - (wickResidualMatrix S b w G t h).det =
      ∑ σ : Equiv.Perm (Fin (q - S.toList.length)), Equiv.Perm.sign σ •
        ∑ a : Fin (q - S.toList.length), ∑' γ : Fin (q - S.toList.length) → Γ,
          if γ a ≠ 0 ∧ ∀ i < a, γ i = 0 then ∏ i, row (σ i) i (γ i) else 0 := by
  intro s J G row
  let W := wickResidualMatrix S b w (fun _ _ => 1) t h
  let L i := l (contractionResidualBlack h i)
  let R j := m (contractionResidualWhite h j)
  let F := fun a b : JetLeg => fun z : Pt => τ (infraredLabelFlavor a.1) z *
    jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (a, z) (b, 0)
  have hrow i j (γ : Γ) : row i j γ =
      W i j * F (L i).1 (R j).1 (((L i).2 - (R j).2) + γ.val) := by
    change W i j * F (L i).1 (R j).1 (((L i).2 + γ.val) - (R j).2) = _
    congr 2
    abel
  have himg i j := sourceRGShellBounds_unitPairing_hasSum_at_lift Γ τ hτ D k κ c₁ cΓ cGram
    g hm hg (L i).1 (R j).1 ((L i).2 - (R j).2)
  have hs i j : Summable (fun γ => ‖row i j γ‖) := by
    simp only [hrow, norm_mul]
    exact ((himg i j).1).mul_left ‖W i j‖
  have hJ : wickResidualMatrix S b w J t h = (fun i j => ∑' γ, row i j γ) := by
    ext i j
    change wickResidualMatrix S b w J t h i j = ∑' γ, row i j γ
    simp_rw [hrow i j]
    rw [tsum_mul_left, (himg i j).2.1.tsum_eq]
    simp only [J, wickResidualMatrix, W, mul_one, L, R, finiteVolumeJetBBFUnitPairing,
      QuotientAddGroup.mk_sub, sub_zero, s]
  have hG : wickResidualMatrix S b w G t h = (fun i j => row i j 0) := by
    ext i j
    change wickResidualMatrix S b w G t h i j = row i j 0
    rw [hrow]
    simp only [G, wickResidualMatrix, W, mul_one, L, R, F, finiteVolumeBBFLiftedUnitPairing,
      ZeroMemClass.coe_zero, add_zero]
  rw [hJ, hG]
  refine (finiteVolumeBBF_residualDet_sub_eq_firstWinding row (fun _ _ => 0) hs).trans ?_
  apply Finset.sum_congr rfl
  intro σ _
  apply congrArg (fun z : ℂ => Equiv.Perm.sign σ • z)
  apply Finset.sum_congr rfl
  intro i _
  apply tsum_congr
  intro γ
  by_cases hγ : γ i ≠ 0 ∧ ∀ j < i, γ j = 0
  · rw [ite_eq_left hγ, ite_eq_left hγ]
  · rw [ite_eq_right hγ, ite_eq_right hγ]

/-- The signed first-residual contribution integrated on the same
forest interpolation cube as the selected contraction. -/
@[expose] noncomputable def shellResidualWindingIntegral
    (Γ : AddSubgroup Pt) (τ : Fin 2 → AddChar Pt ℂ)
    (D : AdaptedInfraredCutoffData) (g : Fin 2 → (ℝ × ℝ) → ℂ) (s cGram : ℝ)
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (l m : Fin q → JetLeg × Pt) : ℂ :=
  ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    ∑ σ : Equiv.Perm (Fin (q - S.toList.length)), Equiv.Perm.sign σ •
      ∑ a : Fin (q - S.toList.length), ∑' γ : Fin (q - S.toList.length) → Γ,
        if γ a ≠ 0 ∧ ∀ i < a, γ i = 0 then
          ∏ i, shellResidualImage Γ τ D g s cGram S b w h t l m (σ i) i (γ i)
        else 0

/-- The integral of the signed first-residual terms equals the intact
minor difference. The image sum stays inside the cube integral. -/
theorem sourceRGShellBounds_residualIntegral_sub_eq_firstWinding
    (Γ : AddSubgroup Pt) [Fintype (Pt ⧸ Γ)]
    (τ : Fin 2 → AddChar Pt ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees (V := V))
    (b w : Fin q → V) (h : ContractionHistory q S.toList.length) (l m : Fin q → JetLeg × Pt) :
    let s := infraredScale D.shell k
    let J : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
        ((l i).1, ((l i).2 : Pt ⧸ Γ)) ((m j).1, ((m j).2 : Pt ⧸ Γ))
    let G : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      finiteVolumeBBFLiftedUnitPairing D τ g s cGram (l i) (m j)
    let I (C : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1), (wickResidualMatrix S b w C t h).det
    I J - I G = shellResidualWindingIntegral Γ τ D g s cGram S b w h l m := by
  intro s J G I
  let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  have hi (C : Matrix (Fin q) (Fin q) ℂ) :
      IntegrableOn (fun t => (wickResidualMatrix S b w C t h).det) cube := by
    simpa only [cube, eval_contractionHistoryMinor] using integrableOn_contractionHistoryMinor hS b w C h
  change (∫ t in cube, (wickResidualMatrix S b w J t h).det) -
    (∫ t in cube, (wickResidualMatrix S b w G t h).det) = _
  rw [← integral_sub (hi J) (hi G)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t =>
    sourceRGShellBounds_residualDet_sub_eq_firstWinding Γ τ hτ D k κ c₁ cΓ cGram
      g hm hg S b w h t l m)

end TiltedIsing.Impl.RG.Packet3

