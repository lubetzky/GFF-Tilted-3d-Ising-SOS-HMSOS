-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSourcePrefix
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOrder
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic

/-! # Marked connected orders of the finite sampled prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG Classical
open scoped FirstSourceGaussianBanach

private theorem prod_add_sub_prod {I : Type*} [Fintype I] [DecidableEq I] (u v : I → ℂ) :
    (∏ i, (u i + v i)) - (∏ i, u i) =
      ∑ S ∈ (Finset.univ : Finset (Finset I)).erase ∅,
        ∏ i, if i ∈ S then v i else u i := by
  have hprod (S : Finset I) :
      (∏ i, if i ∈ S then v i else u i) = (∏ i ∈ S, v i) * ∏ i ∈ Sᶜ, u i := by
    rw [Finset.prod_ite]
    rw [show Finset.univ.filter (fun i => i ∈ S) = S by ext i; simp,
      show Finset.univ.filter (fun i => i ∉ S) = Sᶜ by ext i; simp]
  rw [show (∏ i, (u i + v i)) = ∏ i, (v i + u i) by simp only [add_comm],
    Fintype.prod_add]
  simp_rw [← hprod]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset I))]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- At a fixed connected order the centered shell is the sum over all
nonempty source-slot sets of the same BBF words. The finite input word
representation includes the source-independent kinetic term in the
baseline. The surviving wedge uses the actual active projection and
field scaling. Input coefficients may distinguish every absolute site
assignment, and no partition value is inverted (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosCanonicalSampledShells.logOrder_sub_eq_markedWords_of_wordSum
    {d : ℕ} (G : HmsosCanonicalSampledShells d) (j r : ℕ)
    {I : Type*} [Fintype I] (word : I → List (Bool × Fin d))
    (u v : I → ℂ) (heven : ∀ i, Even (word i).length)
    (U V : Algebra d)
    (hU : U + bilinearForm d (G.kinetic j) =
      ∑ i, u i • ((word i).map (fun x =>
        ExteriorAlgebra.ι ℂ (if x.1 then blackVector x.2 else whiteVector x.2))).prod)
    (hV : V =
      ∑ i, v i • ((word i).map (fun x =>
        ExteriorAlgebra.ι ℂ (if x.1 then blackVector x.2 else whiteVector x.2))).prod) :
    let C := Matrix.diagonal (G.eigenvalue j)
    let P := G.fieldScale j • finiteVolumeActiveModeProjection (G.active (j + 1))
    G.logOrder j (U + V) (r + 1) - G.logOrder j U (r + 1) =
      ∑ p : Fin (r + 1) → I,
        ((((r + 1).factorial : ℂ)⁻¹ *
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))).erase ∅,
            ∏ i, if i ∈ S then v (p i) else u (p i)) : ℂ) •
          let words := word ∘ p
          let a := firstTreeInputWordFamily words
          let label := firstTreeInputSlotLabel words
          finiteVolumeBBFWordPolynomial C a (Prod.fst ∘ label)
            (Prod.snd ∘ label) (Prod.snd ∘ label)
            (fun i => P (if (label i).1 then blackVector (label i).2 else whiteVector (label i).2)) := by
  classical
  intro C P
  let η (x : Bool × Fin d) := if x.1 then blackVector x.2 else whiteVector x.2
  have hUV : U + V + bilinearForm d (G.kinetic j) =
      ∑ i, (u i + v i) • ((word i).map (fun x => ExteriorAlgebra.ι ℂ (η x))).prod := by
    rw [add_right_comm, hU, hV, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm
  have hread (A : Algebra d) (c : I → ℂ)
      (hA : A + bilinearForm d (G.kinetic j) =
        ∑ i, c i • ((word i).map (fun x => ExteriorAlgebra.ι ℂ (η x))).prod) :
      G.logOrder j A (r + 1) =
        finiteVolumeBBFOrderPolynomial C word c Prod.fst Prod.snd Prod.snd (P ∘ η) r :=
    (finiteVolumeBBFOrderPolynomial_eq_logCoefficient_of_wordSum C LinearMap.id P
      _ word c η Prod.fst Prod.snd Prod.snd (fun _ => rfl) heven hA r).symm
  rw [hread (U + V) (fun i => u i + v i) hUV, hread U u hU]
  rw [finiteVolumeBBFOrderPolynomial, finiteVolumeBBFOrderPolynomial, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp only [smul_smul, ← sub_smul, ← mul_sub, prod_add_sub_prod]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The centered signed order on an actual sampled shell also reads in
site and jet coordinates mapped to the finite slow grid. The covariance
on those coordinates is exactly the two-sided pullback of the diagonal
shell multiplier. The two input rows may depend on absolute positions.
The correction uses the baseline row and the outgoing wedge uses the
same active projection and rescaling as the physical prefix
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosCanonicalSampledShells.logOrder_sub_eq_markedWords_of_colourPullback
    {d n : ℕ} (G : HmsosCanonicalSampledShells d) (j r : ℕ)
    {X I : Type*} [Fintype I] (word : I → List X)
    (black : X → Bool) (b w : X → Fin n) (B W : Fin n → Fin d → ℂ)
    (u v : I → ℂ) (heven : ∀ i, Even (word i).length)
    (U V : Algebra d) :
    let M := firstStepGaussianLinearGeneratorMap B W
    let field := fun x => if black x then blackVector (b x) else whiteVector (w x)
    let input (c : I → ℂ) : Algebra n :=
      ∑ i, c i • ((word i).map (fun x => ExteriorAlgebra.ι ℂ (field x))).prod
    U + bilinearForm d (G.kinetic j) = ExteriorAlgebra.map M (input u) →
    V = ExteriorAlgebra.map M (input v) →
    let C : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i l => ∑ a, B i a * G.eigenvalue j a * W l a
    let P := G.fieldScale j • finiteVolumeActiveModeProjection (G.active (j + 1))
    G.logOrder j (U + V) (r + 1) - G.logOrder j U (r + 1) =
      ∑ p : Fin (r + 1) → I,
        ((((r + 1).factorial : ℂ)⁻¹ *
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))).erase ∅,
            ∏ i, if i ∈ S then v (p i) else u (p i)) : ℂ) •
          let words := word ∘ p
          let a := firstTreeInputWordFamily words
          let label := firstTreeInputSlotLabel words
          finiteVolumeBBFWordPolynomial C a (black ∘ label) (b ∘ label) (w ∘ label)
            ((P.comp M) ∘ field ∘ label) := by
  classical
  intro M field input hU hV C P
  let C₀ := Matrix.diagonal (G.eigenvalue j)
  let Q := (LinearMap.id (R := ℂ) (M := GeneratorSpace d)).prod P
  let Q' := M.prod (P.comp M)
  have hQ : Q.comp M = Q' := by
    ext x <;> rfl
  have hread (A : Algebra d) (c : I → ℂ)
      (hA : A + bilinearForm d (G.kinetic j) = ExteriorAlgebra.map M (input c)) :
      G.logOrder j A (r + 1) =
        finiteVolumeBBFOrderPolynomial C word c black b w ((P.comp M) ∘ field) r := by
    have hcov : C = Matrix.of (fun i l => ∑ a, ∑ z, B i a * C₀ a z * W l z) := by
      ext i l
      simp only [C, C₀, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, zero_mul,
        ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hcov]
    have h := finiteVolumeBBFOrderPolynomial_eq_logCoefficient_of_colourLinearWordSum
      C₀ B W (P.comp M) (input c) word c black b w heven rfl r
    change _ = firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      ((externalCovarianceFunctional C₀).comp (ExteriorAlgebra.map Q').toLinearMap) (input c))
      (r + 1) at h
    have hmom :
      firstSourceExternalMomentSeries
        ((externalCovarianceFunctional C₀).comp (ExteriorAlgebra.map Q').toLinearMap) (input c) =
      firstSourceExternalMomentSeries (G.expectation j).toLinearMap
        (ExteriorAlgebra.map M (input c)) := by
      ext k
      simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, HmsosCanonicalSampledShells.expectation,
        LinearMap.coe_toContinuousLinearMap']
      rw [← hQ, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, map_pow]
      rfl
    rw [hmom, ← hA] at h
    exact h.symm
  have hUV : U + V + bilinearForm d (G.kinetic j) =
      ExteriorAlgebra.map M (input fun i => u i + v i) := by
    rw [add_right_comm, hU, hV, ← map_add]
    simp only [input, add_smul, Finset.sum_add_distrib]
  rw [hread (U + V) (fun i => u i + v i) hUV, hread U u hU]
  rw [finiteVolumeBBFOrderPolynomial, finiteVolumeBBFOrderPolynomial, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp only [smul_smul, ← sub_smul, ← mul_sub, prod_add_sub_prod]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- At a fixed connected order the actual log readout is polynomial in
the incoming finite action. Thus an analytic incoming source action
gives analytic centered order rows everywhere on the same disc. This
uses the finite formal logarithm coefficient and is valid for singular
Gaussian covariance (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosCanonicalSampledShells.analyticAt_logOrder
    {d : ℕ} (G : HmsosCanonicalSampledShells d) (j r : ℕ)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {V : X → Algebra d} {A : X} (hV : AnalyticAt ℂ V A) :
    AnalyticAt ℂ (fun a => G.logOrder j (V a) r) A := by
  let f (a : X) := firstSourceExternalMomentSeries (G.expectation j).toLinearMap
    (V a + bilinearForm d (G.kinetic j))
  have hm (k : ℕ) : AnalyticAt ℂ (fun a => PowerSeries.coeff k (f a)) A := by
    simp only [f, firstSourceExternalMomentSeries, PowerSeries.coeff_mk,
      ContinuousLinearMap.coe_coe]
    let Z (a : X) := (V a + bilinearForm d (G.kinetic j)) ^ k
    have hz : AnalyticAt ℂ Z A := (hV.add
      (analyticAt_const (v := bilinearForm d (G.kinetic j)))).pow k
    have hp := ((G.expectation j).analyticAt (Z A)).comp hz
    exact hp.const_smul (c := ((k.factorial : ℂ)⁻¹))
  have hsub (k : ℕ) : AnalyticAt ℂ (fun a => PowerSeries.coeff k (f a - 1)) A := by
    simp only [map_sub]
    exact (hm k).sub analyticAt_const
  have hpow (l k : ℕ) : AnalyticAt ℂ (fun a => PowerSeries.coeff k ((f a - 1) ^ l)) A := by
    induction l generalizing k with
    | zero =>
      simp only [pow_zero]
      exact analyticAt_const
    | succ l ih =>
      simp only [pow_succ, PowerSeries.coeff_mul]
      exact Finset.analyticAt_fun_sum _ fun kl _ => (ih kl.1).mul (hsub kl.2)
  change AnalyticAt ℂ (fun a => firstSourceOrdinaryLogCoefficient (f a) r) A
  exact Finset.analyticAt_fun_sum _ fun l _ =>
    (hpow l r).const_smul (c := ((-1 : ℂ) ^ (l - 1) / (l : ℂ)))

end TiltedIsing.Impl.Transfer

end
