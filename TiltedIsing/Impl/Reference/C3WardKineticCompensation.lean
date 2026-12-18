-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3FixedStopGaussian
import all TiltedIsing.Impl.Transfer.LastModeActiveShellAbsorption
public import TiltedIsing.Impl.Reference.GMT20UVVertexComparison
import all TiltedIsing.Impl.Reference.GMT20UVVertexComparison
import Mathlib.Tactic

/-! # Kinetic compensation on the full fixed C.3 carrier

The native action subtracts the local quadratic on every retained
coordinate. The scalar Gaussian discards the inactive coordinates and
therefore sees the same compensator as active-mode absorption.
-/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Transfer
  GMT20Parameters TwoBlock

private theorem ward_activeProjection_bilinearExp {m : ℕ} (S : Finset (Fin m)) (a : Fin m → ℂ) :
    ExteriorAlgebra.map (finiteVolumeActiveModeProjection S)
        (bilinearExp m (movingSlowJetKernel a)) =
      bilinearExp m (movingSlowJetKernel fun i => if i ∈ S then a i else 0) := by
  classical
  have hn (b : Fin m → ℂ) :
      bilinearForm m (movingSlowJetKernel b) = ∑ i, b i • pair i i := by
    simp [bilinearForm, movingSlowJetKernel, Matrix.diagonal_apply, ite_smul]
  have h : ExteriorAlgebra.map (finiteVolumeActiveModeProjection S)
      (∑ i, a i • pair i i) = ∑ i, (if i ∈ S then a i else 0) • pair i i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · change ExteriorAlgebra.map _ (a i •
        (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i))) = _
      simp [hi]
      rfl
    · change ExteriorAlgebra.map _ (a i •
        (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i))) = _
      simp [hi]
  simp only [bilinearExp, hn, finiteExp, map_sum, map_smul, map_pow, h]

/-- The Gaussian absorbs the actual unmasked kinetic counterterm. All
inactive modes cancel by projection on the same fixed exterior carrier.
The determinant depends on the ordinary kinetic ratio alone. -/
theorem packet7C3WardGaussian_absorb_full_kinetic {m : ℕ} (χ μ : Fin m → ℂ) (z : ℂ)
    (hμ : ∀ i, μ i ≠ 0) (hz : ∀ i, 1 + z * χ i ≠ 0) (X : Algebra m) :
    let C := Matrix.diagonal fun i => χ i / μ i
    let D := Matrix.diagonal fun i => χ i / ((1 + z * χ i) * μ i)
    let J := movingSlowJetKernel fun i => -(z * μ i)
    gaussianCovarianceFunctional C X =
      (∏ i, (1 + z * χ i)) * gaussianCovarianceFunctional D (X * bilinearExp m J) := by
  classical
  intro C D J
  let ν i := (1 + z * χ i) * μ i
  let S := Finset.univ.filter fun i => χ i ≠ 0
  let a i := -(z * μ i)
  let j i := if χ i = 0 then 0 else a i
  have hS (i : Fin m) : i ∈ S ↔ χ i ≠ 0 := by simp [S]
  have hν (i : Fin m) : ν i ≠ 0 := mul_ne_zero (hz i) (hμ i)
  have hd (i : Fin m) : μ i - ν i = χ i * j i := by
    by_cases hi : χ i = 0 <;> simp only [ν, j, a, hi, ite_true, ite_false] <;> ring
  have h := lastMode_activeGaussian_absorption_of_nonzero χ μ ν j (fun i _ => hμ i)
    (fun i _ => hν i) hd (fun i hi => ite_eq_left hi) X
  have hf (i : Fin m) : (if χ i = 0 then 1 else ν i / μ i) = 1 + z * χ i := by
    by_cases hi : χ i = 0 <;> simp [hi, ν, hμ i]
  simp only [hf] at h
  have hp (i : Fin m) (hi : i ∉ S) : χ i / ν i = 0 := by
    rw [show χ i = 0 from not_ne_iff.mp (hi ∘ (hS i).mpr), zero_div]
  let P := ExteriorAlgebra.map (finiteVolumeActiveModeProjection S)
  have hX (Y : Algebra m) : gaussianCovarianceFunctional D (P Y) = gaussianCovarianceFunctional D Y :=
    finiteVolumeActiveModeProjection_diagonal S (fun i => χ i / ν i) hp Y
  have hA : P (bilinearExp m J) = bilinearExp m (movingSlowJetKernel j) := by
    rw [show J = movingSlowJetKernel a from rfl, show P =
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection S) from rfl, ward_activeProjection_bilinearExp]
    apply congrArg (fun v => bilinearExp m (movingSlowJetKernel v))
    funext i
    by_cases hi : χ i = 0
    · simp [hS, hi, j]
    · simp [hS, hi, j]
  have hA' : P (bilinearExp m (movingSlowJetKernel j)) = bilinearExp m (movingSlowJetKernel j) :=
    lastMode_activeProjection_jet S j (fun i hi => ite_eq_left (not_ne_iff.mp (hi ∘ (hS i).mpr)))
  have hsame : gaussianCovarianceFunctional D (X * bilinearExp m (movingSlowJetKernel j)) =
      gaussianCovarianceFunctional D (X * bilinearExp m J) := by
    rw [← hX (X * bilinearExp m (movingSlowJetKernel j)), ← hX (X * bilinearExp m J)]
    simp only [map_mul P, hA, hA']
  exact h.trans (congrArg ((∏ i, (1 + z * χ i)) * ·) hsame)

/-- The native kinetic counterterm in the Wick colour order is the
diagonal kinetic form, with dispersion divided by the torus area. -/
theorem packet7C3WardKinetic_colourForm (P : GMT20Parameters) (c L : ℝ) (z : ℂ) :
    let μ i :=
      let a := (irEquiv c L).symm i
      P.dispersion a.2 (P.modeMomentum L a.1.val) / (L : ℂ)^2
    gmt20NativeUVBareColourMap (irDim c L)
      (localQuadratic c L (fun _ => 0) (fun w =>
        (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))) =
        bilinearForm (irDim c L) (movingSlowJetKernel fun i => z * μ i) := by
  classical
  intro μ
  let M := gmt20NativeUVBareColourMap (irDim c L)
  have hpair (n : ℤ × ℤ) (hn : n ∈ irModes c L) (w : ℤˣ) :
      M (phiMode c L false n w * phiMode c L true n w) =
        pair (irEquiv c L (⟨n,hn⟩,w)) (irEquiv c L (⟨n,hn⟩,w)) := by
    simp only [M, phiMode, dite_eq_left hn, map_mul, bareColourMap_phi, pair]
    rfl
  have hdiag : bilinearForm (irDim c L) (movingSlowJetKernel fun i => z * μ i) =
      ∑ i, (z * μ i) • pair i i := by
    simp [bilinearForm, movingSlowJetKernel, Matrix.diagonal_apply, ite_smul]
  rw [packet7C3_localKinetic_eq_blackWhite, hdiag]
  simp only [map_smul, map_sum, Finset.smul_sum, smul_smul]
  rw [← (irEquiv c L).sum_comp (fun i => (z * μ i) • pair i i), Fintype.sum_prod_type]
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro w _
  change (((L : ℂ)^2)⁻¹ * (z * P.dispersion w (P.modeMomentum L n.val))) •
    M (phiMode c L false n.val w * phiMode c L true n.val w) = _
  rw [hpair n.val n.property w]
  congr 1
  simp only [μ, Equiv.symm_apply_apply, div_eq_mul_inv]
  ring

/-- The shell's degree-wise rescaling agrees with substitution by any
square root on an input with only even exterior degrees. -/
theorem packet7C3Ward_rescaleEven_eq_substitution {m : ℕ} (a : ℂ) (X : Alg m)
    (hEven : ∀ S : Finset (Fin (4*m)), ¬ Even S.card → (basis m).repr X S = 0) :
    rescaleEven (a^2) X = torus (fun _ => a) X := by
  apply (basis m).repr.injective
  ext S
  rw [repr_torus, Finset.prod_const]
  let f := (basis m).coord S
  have h : f.comp (rescaleEven (a^2)) = ((a^2)^(S.card / 2)) • f := by
    apply (basis m).ext
    intro T
    simp only [f, LinearMap.comp_apply, LinearMap.smul_apply, rescaleEven,
      Module.Basis.constr_basis, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      smul_eq_mul, Finsupp.single_apply]
    split_ifs with hST
    · subst T
      rfl
    · simp
  have hX := LinearMap.congr_fun h X
  change (basis m).repr (rescaleEven (a^2) X) S =
    (a^2)^(S.card / 2) * (basis m).repr X S at hX
  rw [hX]
  by_cases he : Even S.card
  · obtain ⟨k, hk⟩ := he
    have h₂ : S.card = 2*k := by omega
    have hdiv : S.card / 2 = k := by omega
    rw [hdiv, ← pow_mul, ← h₂]
  · simp [hEven S he]

end TiltedIsing.Impl.Reference
