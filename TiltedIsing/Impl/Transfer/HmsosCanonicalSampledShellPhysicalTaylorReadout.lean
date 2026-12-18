-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellTaylorAllocation
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellMarkedOrder
import Mathlib.Tactic

/-! # Signed fixed-order Taylor readout of a finite sampled shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Filter
open scoped FirstSourceGaussianBanach Topology

set_option backward.isDefEq.respectTransparency false in
/-- The actual finite sampled shell order on the physical grid, expressed
in the incoming site words. Its pullback pairs those words with the
sampled covariance and applies the same outgoing field map. -/
theorem HmsosCanonicalSampledShells.logOrder_eq_colourWords_of_wordSum
    {d n : ℕ} (G : HmsosCanonicalSampledShells d) (j r : ℕ)
    {X I : Type*} [Fintype I] (word : I → List X)
    (black : X → Bool) (b w : X → Fin n) (B W : Fin n → Fin d → ℂ)
    (c : I → ℂ) (heven : ∀ i, Even (word i).length) (U : Algebra d) :
    let M := firstStepGaussianLinearGeneratorMap B W
    let field := fun x => if black x then blackVector (b x) else whiteVector (w x)
    let input : Algebra n :=
      ∑ i, c i • ((word i).map (fun x => ExteriorAlgebra.ι ℂ (field x))).prod
    U + bilinearForm d (G.kinetic j) = ExteriorAlgebra.map M input →
    let C : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i l => ∑ a, B i a * G.eigenvalue j a * W l a
    let P := G.fieldScale j • finiteVolumeActiveModeProjection (G.active (j + 1))
    G.logOrder j U (r + 1) =
      finiteVolumeBBFOrderPolynomial C word c black b w ((P.comp M) ∘ field) r := by
  intro M field input hU C P
  let C₀ := Matrix.diagonal (G.eigenvalue j)
  let Q := (LinearMap.id (R := ℂ) (M := GeneratorSpace d)).prod P
  let Q' := M.prod (P.comp M)
  have hQ : Q.comp M = Q' := by ext x <;> rfl
  have hcov : C = Matrix.of (fun i l => ∑ a, ∑ z, B i a * C₀ a z * W l z) := by
    ext i l
    simp only [C, C₀, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, zero_mul,
      ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hcov]
  have h := finiteVolumeBBFOrderPolynomial_eq_logCoefficient_of_colourLinearWordSum
    C₀ B W (P.comp M) input word c black b w heven rfl r
  change _ = firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
    ((externalCovarianceFunctional C₀).comp (ExteriorAlgebra.map Q').toLinearMap) input)
    (r + 1) at h
  have hmom :
      firstSourceExternalMomentSeries
        ((externalCovarianceFunctional C₀).comp (ExteriorAlgebra.map Q').toLinearMap) input =
      firstSourceExternalMomentSeries (G.expectation j).toLinearMap
        (ExteriorAlgebra.map M input) := by
    ext k
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, HmsosCanonicalSampledShells.expectation]
    rw [← hQ, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, map_pow]
    rfl
  rw [hmom, ← hU] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- At each positive source order, the derivative of the actual sampled
shell is the signed sum over input words and assignments of labelled
source directions. Each term has the original connected factorial and
the ratio of child to root Taylor factorials. The kinetic term enters
the incoming row and is independent of the source. The same signed
readout covers the vacuum and retained fields, including repeated
edge labels and singular shell covariances (§5.5.1 [`sec:bulk-sources`]; Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosCanonicalSampledShells.taylorLogOrder_eq_allocatedColourWords
    {d n : ℕ} (G : HmsosCanonicalSampledShells d) (j r : ℕ)
    {X I F : Type*} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (word : I → List X) (black : X → Bool) (b w : X → Fin n) (B W : Fin n → Fin d → ℂ)
    (c : I → F → ℂ) (hc : ∀ i, AnalyticAt ℂ (c i) 0)
    (heven : ∀ i, Even (word i).length) (U : F → Algebra d) {m : ℕ} (hm : 0 < m)
    (v : Fin m → F) :
    let M := firstStepGaussianLinearGeneratorMap B W
    let field := fun x => if black x then blackVector (b x) else whiteVector (w x)
    let input (A : F) : Algebra n :=
      ∑ i, c i A • ((word i).map (fun x => ExteriorAlgebra.ι ℂ (field x))).prod
    (∀ᶠ A in 𝓝 0, U A + bilinearForm d (G.kinetic j) = ExteriorAlgebra.map M (input A)) →
    let C : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i l => ∑ a, B i a * G.eigenvalue j a * W l a
    let P := G.fieldScale j • finiteVolumeActiveModeProjection (G.active (j + 1))
    let K (p : Fin (r + 1) → I) :=
      let words := word ∘ p
      let label := firstTreeInputSlotLabel words
      finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily words)
        (black ∘ label) (b ∘ label) (w ∘ label) ((P.comp M) ∘ field ∘ label)
    let D := referenceUV_labelAllocationDegrees (I := Fin (r + 1)) (r := m)
    let L (a : Fin m → Fin (r + 1)) (i : Fin (r + 1)) := hmsosSampledShell_allocatedDirections a v i
    let child (p : Fin (r + 1) → I) (a : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :=
      (((D a i).factorial : ℂ)⁻¹) * iteratedFDeriv ℂ (L a i).length (c (p i)) 0 (L a i).get
    ((m.factorial : ℂ)⁻¹) •
        iteratedFDeriv ℂ m (fun A => G.logOrder j (U A) (r + 1) - G.logOrder j (U 0) (r + 1)) 0 v =
      ∑ p : Fin (r + 1) → I, ((r + 1).factorial : ℂ)⁻¹ •
        ∑ a : Fin m → Fin (r + 1),
          (((∏ i, ((D a i).factorial : ℂ)) / (m.factorial : ℂ)) * ∏ i, child p a i) • K p := by
  classical
  intro M field input hU C P K D L child
  let f (p : Fin (r + 1) → I) (A : F) := ∏ i, c (p i) A
  let g (A : F) := ∑ p : Fin (r + 1) → I, f p A • (((r + 1).factorial : ℂ)⁻¹ • K p)
  let z := G.logOrder j (U 0) (r + 1)
  have hlog : (fun A => G.logOrder j (U A) (r + 1) - z) =ᶠ[𝓝 0] fun A => g A - z := by
    filter_upwards [hU] with A hA
    have h := G.logOrder_eq_colourWords_of_wordSum j r word black b w B W
      (fun i => c i A) heven (U A) hA
    rw [h]
    congr 1
    change (∑ p, ((r + 1).factorial : ℂ)⁻¹ • (f p A • K p)) = g A
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [smul_smul]
    exact congrArg (fun a : ℂ => a • K p) (mul_comm _ _)
  have hf (p : Fin (r + 1) → I) : AnalyticAt ℂ (f p) 0 :=
    Finset.analyticAt_fun_prod _ fun i _ => hc (p i)
  have hg₁ (p : Fin (r + 1) → I) :
      AnalyticAt ℂ (fun A => f p A • (((r + 1).factorial : ℂ)⁻¹ • K p)) 0 :=
    (hf p).smul analyticAt_const
  have hg : AnalyticAt ℂ g 0 := Finset.analyticAt_fun_sum _ fun p _ => hg₁ p
  rw [(hlog.iteratedFDeriv ℂ m).eq_of_nhds,
    fun_iteratedFDeriv_sub_apply hg.contDiffAt contDiffAt_const,
    iteratedFDeriv_const_of_ne hm.ne']
  simp only [Pi.zero_apply, sub_zero]
  change ((m.factorial : ℂ)⁻¹) •
    iteratedFDeriv ℂ m (fun A => ∑ p : Fin (r + 1) → I,
      f p A • (((r + 1).factorial : ℂ)⁻¹ • K p)) 0 v = _
  rw [iteratedFDeriv_fun_sum_apply (fun p _ => (hg₁ p).contDiffAt),
    ContinuousMultilinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [iteratedFDeriv_smul_const_apply (hf p).contDiffAt]
  change ((m.factorial : ℂ)⁻¹) •
    (iteratedFDeriv ℂ m (f p) 0 v • (((r + 1).factorial : ℂ)⁻¹ • K p)) = _
  rw [hmsosSampledShell_iteratedFDeriv_prod (fun i => c (p i)) (fun i => hc (p i)) v,
    Finset.sum_smul, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [smul_smul]
  congr 1
  have hchild (i : Fin (r + 1)) :
      ((D a i).factorial : ℂ) * child p a i =
        iteratedFDeriv ℂ (L a i).length (c (p i)) 0 (L a i).get := by
    rw [show child p a i = ((D a i).factorial : ℂ)⁻¹ * _ from rfl,
      ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (D a i)), one_mul]
  rw [div_eq_mul_inv, mul_right_comm (∏ i, ((D a i).factorial : ℂ)),
    ← Finset.prod_mul_distrib]
  simp_rw [hchild]
  ring

end TiltedIsing.Impl.Transfer

end
