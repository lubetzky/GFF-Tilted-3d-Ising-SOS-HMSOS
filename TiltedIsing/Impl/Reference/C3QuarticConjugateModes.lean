-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticConjugateAlgebra
import all TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import all TiltedIsing.Impl.Reference.GMT17PureLocalOnsiteCovariance
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedCumulant
import Mathlib.Tactic

/-! # Signed conjugate relabelling of finite Fourier fields -/

public section

namespace TiltedIsing.Impl.Reference

open TwoBlock GMT20Parameters TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Conjugate the coefficients, relabel the pairs, and negate the plus fields. -/
@[expose] noncomputable def packet7C3ConjugateModes {m : ℕ} (e : Equiv.Perm (Fin m)) :
    Alg m →+* Alg m :=
  (signedModeMap e).toRingHom.comp (packet7C3ConjugateAlg m)

private theorem conjugateModes_apply {m : ℕ} (e : Equiv.Perm (Fin m)) (V : Alg m) :
    packet7C3ConjugateModes e V = signedModeMap e (packet7C3ConjugateAlg m V) := rfl

theorem packet7C3ConjugateModes_smul {m : ℕ} (e : Equiv.Perm (Fin m)) (a : ℂ) (V : Alg m) :
    packet7C3ConjugateModes e (a • V) = star a • packet7C3ConjugateModes e V := by
  simp only [conjugateModes_apply,
    packet7C3ConjugateAlg_smul, map_smul]

theorem packet7C3ConjugateModes_gen {m : ℕ} (e : Equiv.Perm (Fin m))
    (b : Bool) (a : Fin m) (p : Bool) :
    packet7C3ConjugateModes e (gen (if b then xiIdx a p else phiIdx a p)) =
      (if p then (-1 : ℂ) else 1) • gen (if b then xiIdx (e a) p else phiIdx (e a) p) := by
  simpa only [conjugateModes_apply,
    packet7C3ConjugateAlg_gen, fieldIndex] using signedModeMap_gen e b a p

theorem packet7C3ConjugateModes_pairCoeff {m : ℕ} (e : Equiv.Perm (Fin m)) (a : Fin m)
    (V : Alg m) :
    pairCoeff (packet7C3ConjugateModes e V) (e a) = -star (pairCoeff V a) := by
  simp only [conjugateModes_apply,
    signedModeMap_pairCoeff]
  unfold pairCoeff
  rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply, packet7C3ConjugateAlg_coord, star_neg]

private theorem signedModeMap_partialWick_of_covariance {m : ℕ} (e : Equiv.Perm (Fin m))
    (C D : Fin m → ℂ) (hCD : ∀ i, D (e i) = -C i) (V : Alg m) :
    signedModeMap e (partialWick C V) = partialWick D (signedModeMap e V) := by
  classical
  let B (i j : Fin m) : ℂ := if j = e i then 1 else 0
  let W (i j : Fin m) : ℂ := if j = e i then -1 else 0
  let f := firstStepGaussianLinearGeneratorMap B W
  let t := phiGen.comp ((signedModeGen e).comp phiEmbedGen)
  have hcov : (Matrix.of fun i j => ∑ a, ∑ b, B i a * (Matrix.diagonal D) a b * W j b) =
      Matrix.diagonal C := by
    ext i j
    simp only [Matrix.of_apply, B, W, ite_mul, zero_mul, one_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases h : i = j
    · subst j
      simp [hCD]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (fun h' => h (e.injective h'))]
  have hξ (a : Fin m) (p : Bool) :
      signedModeGen e (Pi.single (xiIdx a p) 1) =
        (if p then (-1 : ℂ) else 1) • Pi.single (xiIdx (e a) p) 1 :=
    signedModeGen_single e true a p
  have hφ (a : Fin m) (p : Bool) :
      signedModeGen e (Pi.single (phiIdx a p) 1) =
        (if p then (-1 : ℂ) else 1) • Pi.single (phiIdx (e a) p) 1 :=
    signedModeGen_single e false a p
  have hp (a : Fin m) (p : Bool) : (phiIdx a p).val < 2*m := by
    change 2*a.val+(if p then 1 else 0) < 2*m
    split_ifs <;> omega
  have hx (a : Fin m) (p : Bool) : 2*m ≤ (xiIdx a p).val := by
    change 2*m+2*a.val+(if p then 1 else 0) ≥ 2*m
    omega
  have hb (a : Fin m) : f (blackVector a) = blackVector (e a) := by
    simp [f, B]
  have hw (a : Fin m) : f (whiteVector a) = -whiteVector (e a) := by
    simp [f, W]
  have hsplit :
      (xiGen.prod phiGen).comp (signedModeGen e) =
        (f.prodMap t).comp (xiGen.prod phiGen) := by
    apply (Pi.basisFun ℂ (Fin (4*m))).ext
    intro i
    rw [← single_eq_basisFun]
    obtain ⟨a,p,rfl⟩ | ⟨a,p,rfl⟩ := phi_or_xi i
    · simp only [LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_def, LinearMap.prodMap_apply,
        hφ, map_smul, xiGen_single, phiGen_single, xiPart_of_lt (hp _ _), map_zero, t, Prod.smul_mk, smul_zero,
        phiEmbedGen_phiPart (hp _ _)]
    · cases p <;>
        simp only [LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_def, LinearMap.prodMap_apply,
          hξ, xiGen_single, phiGen_single, phiPart_of_le (hx _ _), map_zero,
          xiPart_xiIdx_false, xiPart_xiIdx_true, Bool.false_eq_true, ite_true, ite_false, one_smul,
          neg_smul, map_neg, Prod.neg_mk, neg_zero, hb, hw]
  have hembed : (signedModeGen e).comp phiEmbedGen = phiEmbedGen.comp t := by
    apply (Pi.basisFun ℂ (Fin (2*m))).ext
    intro j
    have hi : j.val < 4*m := by omega
    let i : Fin (4*m) := ⟨j.val,hi⟩
    have hpi : i.val < 2*m := j.isLt
    have hj : (Pi.basisFun ℂ (Fin (2*m))) j = phiPart i := by
      simp [phiPart, hpi, i]
    obtain ⟨a,p,he⟩ | ⟨a,p,he⟩ := phi_or_xi i
    · simp only [hj, LinearMap.comp_apply, t, he, hφ,
        map_smul, phiGen_single, phiEmbedGen_phiPart (hp _ _)]
    · exfalso
      rw [he] at hpi
      exact (not_lt_of_ge (hx _ _)) hpi
  have hs : splitAlg (signedModeMap e V) =
      ExteriorAlgebra.map (f.prodMap t) (splitAlg V) := by
    unfold signedModeMap splitAlg
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hsplit,
      ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  rw [partialWick_eq_external, partialWick_eq_external]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hs]
  rw [externalCovarianceFunctional_colourLinear_naturality, hcov]
  unfold signedModeMap phiEmbed
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hembed,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]

/-- The sign on each integrated pair is exactly the negative sign
in the covariance of the conjugate relabelling. -/
theorem packet7C3ConjugateModes_partialWick {m : ℕ} (e : Equiv.Perm (Fin m))
    (C D : Fin m → ℂ) (hCD : ∀ i, D (e i) = -star (C i)) (V : Alg m) :
    packet7C3ConjugateModes e (partialWick C V) =
      partialWick D (packet7C3ConjugateModes e V) := by
  simp only [conjugateModes_apply,
    packet7C3ConjugateAlg_partialWick]
  exact signedModeMap_partialWick_of_covariance e _ _ hCD _

theorem packet7C3ConjugateModes_substitute {m : ℕ} (e : Equiv.Perm (Fin m)) (V : Alg m) :
    packet7C3ConjugateModes e (substitute V) = substitute (packet7C3ConjugateModes e V) := by
  simp only [conjugateModes_apply,
    packet7C3ConjugateAlg_substitute, signedModeMap_substitute]

theorem packet7C3ConjugateModes_expTrunc {m : ℕ} (e : Equiv.Perm (Fin m)) (V : Alg m) :
    packet7C3ConjugateModes e (expTrunc V) = expTrunc (packet7C3ConjugateModes e V) := by
  simp only [expTrunc, map_sum, map_pow, packet7C3ConjugateModes_smul, star_inv₀, star_natCast]

theorem packet7C3ConjugateModes_logNormalized {m : ℕ} (e : Equiv.Perm (Fin m)) (V : Alg m) :
    packet7C3ConjugateModes e (logNormalized V) = logNormalized (packet7C3ConjugateModes e V) := by
  simp only [conjugateModes_apply,
    packet7C3ConjugateAlg_logNormalized, signedModeMap_logNormalized]

theorem packet7C3ConjugateModes_rescaleEven {m : ℕ} (e : Equiv.Perm (Fin m)) (z : ℂ) (V : Alg m) :
    packet7C3ConjugateModes e (rescaleEven z V) =
      rescaleEven (star z) (packet7C3ConjugateModes e V) := by
  simp only [conjugateModes_apply,
    packet7C3ConjugateAlg_rescaleEven, signedModeMap_rescaleEven]

end TiltedIsing.Impl.Reference
