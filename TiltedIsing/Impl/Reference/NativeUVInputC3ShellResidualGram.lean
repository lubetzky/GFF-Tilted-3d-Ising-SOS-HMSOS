-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BandSplit
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCutoff
public import TiltedIsing.Impl.Reference.NativeUVInputC3AmbientBand
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacedBBF
public import TiltedIsing.Impl.RG.FirstTreesCumulant

/-! # Residual BBF determinants for the actual C.3 covariances -/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem residualIntegral_le_of_signedChiralGram
    {V E : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ}
    (K : Bool → (ℝ × ℝ) → ℂ) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (A B : Bool → (ℝ × ℝ) → E)
    (hK : ∀ ω x y, K ω (x - y) = ⟪A ω x, B ω y⟫_ℂ)
    (hA : ∀ ω x, ‖A ω x‖^2 ≤ Γ) (hB : ∀ ω x, ‖B ω x‖^2 ≤ Γ)
    (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ)
    (S : Finset (ForestPair V)) (b w : Fin m → V)
    (H : ContractionHistory m S.toList.length) :
    let C := Matrix.of (fun i j => if χ i = ψ j then -K (χ i) (x i - y j) else 0)
    ‖∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S b w C t H).det‖ ≤ Γ^(m-S.toList.length) := by
  classical
  intro C
  let E₂ := PiLp 2 (fun _ : Bool => E)
  let U : Fin m → E₂ := fun i => PiLp.single 2 (χ i) (A (χ i) (x i))
  let W : Fin m → E₂ := fun i => PiLp.single 2 (ψ i) (-B (ψ i) (y i))
  have hC : C = Matrix.of (fun i j => ⟪U i, W j⟫_ℂ) := by
    ext i j
    simp only [C, Matrix.of_apply, hK]
    rw [PiLp.inner_apply (f := fun _ : Bool => E) (U i) (W j)]
    cases hc : χ i <;> cases hd : ψ j <;>
      simp [U, W, hc, hd, PiLp.single_apply, Fintype.sum_bool]
  have hU (i : Fin m) : ‖U i‖ ≤ Real.sqrt Γ := by
    rw [show ‖U i‖ = ‖A (χ i) (x i)‖ from PiLp.norm_single 2 (fun _ : Bool => E) _ _]
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      ((hA _ _).trans_eq (Real.sq_sqrt hΓ).symm)
  have hW (i : Fin m) : ‖W i‖ ≤ Real.sqrt Γ := by
    rw [show ‖W i‖ = ‖-B (ψ i) (y i)‖ from PiLp.norm_single 2 (fun _ : Bool => E) _ _, norm_neg]
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      ((hB _ _).trans_eq (Real.sq_sqrt hΓ).symm)
  rw [hC]
  refine (firstTreeResidualIntegral_le S b w U W H).trans ?_
  unfold firstTreeResidualGramWeight
  calc
    _ ≤ (∏ _ : Fin (m - S.toList.length), Real.sqrt Γ) *
        (∏ _ : Fin (m - S.toList.length), Real.sqrt Γ) :=
      mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hU _))
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hW _))
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
    _ = _ := by simp [← mul_pow, Real.mul_self_sqrt hΓ]

/-- The transported partial top shell has the same residual estimate with
its uniform Gram constant `1700` and the actual cutoff dilation. -/
theorem nativeUVC3TopShellResidualIntegral_le
    {V : Type*} [Fintype V] [LinearOrder V]
    (L : ℝ) (hL : 0 < L) (hside : 1 ≤ L) (top : NativeUVC3TopDilation) (M : ℕ)
    {m : ℕ} (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ)
    (S : Finset (ForestPair V)) (b w : Fin m → V)
    (H : ContractionHistory m S.toList.length) :
    let C := Matrix.of (fun i j => if χ i = ψ j then
      -nativeUVC3TopShellKernel L hL top M (χ i) (x i - y j) else 0)
    ‖∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S b w C t H).det‖ ≤ (1700 * (2 : ℝ)^M)^(m-S.toList.length) := by
  classical
  choose A B hK hA hB using nativeUVC3TopShell_gram L hL hside top M
  exact residualIntegral_le_of_signedChiralGram _ _ (by positivity) A B hK hA hB χ ψ x y S b w H

/-- The covariance of the Fourier shell contracts the original labelled
black–white position probes to the signed C.3 occurrence matrix. -/
theorem nativeUVC3ShellOccurrenceCovariance_eq_pullback
    (L : ℝ) (hL : 0 < L) (M : ℕ) (k : ℤ) {m : ℕ}
    (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ) :
    nativeUVC3ShellOccurrenceCovariance L hL k M χ ψ x y =
      Matrix.of (fun i j => ∑ a, ∑ b,
        referenceUV_positionProbe L hL M (χ i) (x i) a *
          (-nativeUVC3BandCovariance L hL (k-1) k M) a b *
          referenceUV_positionProbe L hL M (ψ j) (-y j) b) := by
  rw [← nativeUVC3OccurrenceCovarianceOn_eq_pullback L hL M (k-1) k]
  have hkernel (ω : Bool) (u : ℝ × ℝ) :
      nativeUVC3SpatialBandOn L hL (k-1) k M ω u = nativeUVC3FiniteShellKernel L hL M k ω u := by
    classical
    unfold nativeUVC3SpatialBandOn nativeUVC3FiniteShellKernel nativeUVC3ShellActive
    rw [Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    have hm : nativeUVC3BandMultiplier L (k-1) k ω n.1 =
        nativeUVC3ShellPropagator k ω (referenceDensityShellMomentum L n.1) := rfl
    rw [hm]
    by_cases hn : nativeUVC3ShellCutoff L k n.1 ≠ 0
    · rw [ite_eq_left hn]
    · have hz : nativeUVC3ShellPropagator k ω (referenceDensityShellMomentum L n.1) = 0 := by
        change (nativeUVC3ShellCutoff L k n.1 : ℂ) / _ = 0
        rw [not_ne_iff.mp hn, Complex.ofReal_zero, zero_div]
      simp [hn, hz]
  ext i j
  simp only [nativeUVC3ShellOccurrenceCovariance, nativeUVC3OccurrenceCovarianceOn,
    Matrix.of_apply, hkernel]

/-- For a balanced placement the pointwise spatial shell cumulant is
the signed BBF tree sum on the original occurrences. The two position
lists in its covariance are the actual black and white contracted slots. -/
theorem nativeUVC3ShellPlacedCumulant_eq_markedTree_of_balanced
    {b d t : ℕ} [Nonempty (Fin b)] {f q : Fin b → ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (κ : ∀ i, Fin (f i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    (hb : ∀ i, Even (f i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (x : ∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) (u : Finset (Fin (2*d))) :
    let role := referenceUV_torusPlacedRole β κ
    let n := firstTreeRoleCount role .fastBlack
    let σ := firstTreeBalancedRoleEnum role hc
    let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
    let B := fun j : Fin n =>
      slot (Fin.castAdd (firstTreeRoleCount role .external) (Fin.castAdd n j))
    let W := fun j : Fin n =>
      slot (Fin.castAdd (firstTreeRoleCount role .external) (Fin.natAdd n j))
    let E := fun j : Fin (firstTreeRoleCount role .external) =>
      let z := slot (Fin.natAdd (n+n) j)
      (κ z.1 z.2).elim 0 e
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
    let C := nativeUVC3ShellOccurrenceCovariance L hL h M
      (fun j => (β (B j).1 (B j).2).1) (fun j => (β (W j).1 (W j).2).1)
      (fun j => x (B j).1 (.inl (B j).2)) (fun j => x (W j).1 (.inl (W j).2))
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant
      (-nativeUVC3BandCovariance L hL (h-1) h M)
      (fun i => referenceUV_torusPlacedWord L hL M β κ e i (x i))) =
      gaussianMarkedTreeCoefficient a id id E C u := by
  intro role n σ slot B W E a C
  let N := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let Bp := fun j : Fin n =>
    referenceUV_positionProbe L hL M (β (B j).1 (B j).2).1 (x (B j).1 (.inl (B j).2))
  let Wp := fun j : Fin n =>
    referenceUV_positionProbe L hL M (β (W j).1 (W j).2).1 (-x (W j).1 (.inl (W j).2))
  let g := (firstStepGaussianLinearGeneratorMap Bp Wp).prodMap
    (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
  let V (z : JetKernelOneStepInputSlots f) : GeneratorSpace N × GeneratorSpace d :=
    (κ z.1 z.2).elim
      (referenceUV_positionFieldVector L hL M (β z.1 z.2).1 (β z.1 z.2).2 (x z.1 (.inl z.2)), 0)
      (fun j => (0,e j))
  have hV : g ∘ gaussianPhysicalSourceVectors id id E = V ∘ slot := by
    funext j
    cases j using Fin.addCases with
    | left j =>
      cases j using Fin.addCases with
      | left j =>
        have hr := firstTreeBalancedRoleEnum_black role hc j
        change (match κ (B j).1 (B j).2 with
          | some _ => FirstTreeFieldRole.external
          | none => if (β (B j).1 (B j).2).2 then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = FirstTreeFieldRole.fastBlack at hr
        cases hκ : κ (B j).1 (B j).2 <;> cases hβ : (β (B j).1 (B j).2).2 <;>
          simp [hκ, hβ] at hr
        change g (gaussianPhysicalSourceVectors id id E _) = V (B j)
        simp [gaussianPhysicalSourceVectors, g, V, hκ, hβ, Bp, referenceUV_positionFieldVector]
      | right j =>
        have hr := firstTreeBalancedRoleEnum_white role hc j
        change (match κ (W j).1 (W j).2 with
          | some _ => FirstTreeFieldRole.external
          | none => if (β (W j).1 (W j).2).2 then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = FirstTreeFieldRole.fastWhite at hr
        cases hκ : κ (W j).1 (W j).2 <;> cases hβ : (β (W j).1 (W j).2).2 <;>
          simp [hκ, hβ] at hr
        change g (gaussianPhysicalSourceVectors id id E
          (Fin.castAdd (firstTreeRoleCount role .external) (Fin.natAdd n j))) = V (W j)
        rw [gaussianPhysicalSourceVectors, Fin.append_left, Fin.append_right]
        simp [g, V, hκ, hβ, Wp, referenceUV_positionFieldVector]
    | right j =>
      have hr := firstTreeBalancedRoleEnum_external role hc j
      let z := slot (Fin.natAdd (n+n) j)
      change (match κ z.1 z.2 with
        | some _ => FirstTreeFieldRole.external
        | none => if (β z.1 z.2).2 then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = FirstTreeFieldRole.external at hr
      cases hκ : κ z.1 z.2 with
      | none => cases hβ : (β z.1 z.2).2 <;> simp [hκ,hβ] at hr
      | some k =>
        change g (gaussianPhysicalSourceVectors id id E _) = V z
        have hE : E j = e k := by change (κ z.1 z.2).elim 0 e = e k; simp [hκ]
        simp [gaussianPhysicalSourceVectors, g, hE, V, hκ]
  have hw (i : Fin b) :
      ExteriorAlgebra.map g (a.insertion (gaussianPhysicalSourceVectors id id E) i) =
        referenceUV_torusPlacedWord L hL M β κ e i (x i) := by
    rw [GaussianOccurrenceFamily.insertion_map_linear, hV]
    change (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ).insertion
      ((V ∘ (jetKernelOneStepInputEnum f).symm) ∘ σ) i = _
    rw [firstTreeOccurrenceRelabel_insertion]
    simp only [GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, ExteriorAlgebra.ιMulti_apply, referenceUV_torusPlacedWord,
      List.map_ofFn, Function.comp_def]
    have hh (l : Fin (f i)) :
        (jetKernelOneStepInputEnum f).symm ((jetKernelOneStepInputEnum f) ⟨i,l⟩) = ⟨i,l⟩ :=
      (jetKernelOneStepInputEnum f).symm_apply_apply ⟨i,l⟩
    simp only [hh, V]
  have hEven := firstTreeOccurrenceRelabel_even (jetKernelOneStepInputFamily f) σ
    (fun i => by simpa [jetKernelOneStepInputFamily, jetKernelOneStepInputWords] using hb i)
  simp_rw [← hw]
  rw [referenceUV_covarianceCumulant_linear]
  have hC : C = Matrix.of (fun i j => ∑ k, ∑ l, Bp i k *
      (-nativeUVC3BandCovariance L hL (h-1) h M) k l * Wp j l) :=
    nativeUVC3ShellOccurrenceCovariance_eq_pullback L hL M h _ _ _ _
  rw [← hC, a.physical_tree_expansion id id E C hEven]
  simp only [map_sum, gaussianMarkedTreeCoefficient]

end TiltedIsing.Impl.Reference
