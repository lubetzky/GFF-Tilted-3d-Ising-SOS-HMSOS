-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
public import TiltedIsing.Impl.Reference.GMT17PureLocalPositionQuartic
public import TiltedIsing.Impl.Reference.GMT17PureLocalShellGram
public import TiltedIsing.Impl.RG.ReferenceUVGaussianProbeNaturality
import Mathlib.Tactic

/-!
# Position probes for the first pure-local step

Ingredient (b) of the cluster bound (sub-step (3) of the construction lemma ) at the
first step `J = 0`. The tree (Battle–Brydges–Federbush) expansion of a truncated expectation is
run on vertices that are monomials in single integrated generators (GMT17 §6.1,
arXiv:1406.7710; BM04 §2, arXiv:cond-mat/0303319; D. Brydges, *A short course on cluster
expansions*, Les Houches 1984). The integrated fields of the reference model are mode fields
`ξ̂^±_{n,ω}`, and the local quartic is a position integral. This file replaces the integrated
mode fields by position probes `ξ^±_{x_j,ω}`, which are colour-linear combinations of them,
and identifies the pulled-back covariance with the position propagator.

## Statement

* `probeDim N`: the number `2N²` of probe sites `(j, ω)`, `j ∈ (ℤ/Nℤ)²`, `ω = ±`.
* `probeBlack c0 L N`, `probeWhite c0 L N` (`B`, `W`): the coefficients of the black (`ξ^-`) and
 white (`ξ^+`) mode generators in the probes,
 `B((j,ω),(n,ω')) = δ_{ωω'} L^{-2} e^{-i p_n·x_j}`, `W((j,ω),(n,ω')) = δ_{ωω'} L^{-2} e^{i p_n·x_j}`.
* `probeExponent c0 L N t` (`Y`): `t (L/N)² Σ_j Π_{ℓ<4} (ξ_ℓ(x_j) + φ_ℓ(x_j))` on the probe
 generators, legs ordered `ψ^+_+ ψ^-_+ ψ^+_- ψ^-_-` as in `localQuartic_eq_sampled`.
* `splitAlg_pureLocalStepExponent_zero` (PROVEN): if `4|n_i| < N` for every infrared mode,
 `splitAlg X₀ = map (G_{B,W} × id) Y` where `X₀ = pureLocalStepExponent c0 t 0 L`.
* `probeCovariance_eq` (PROVEN): `Σ_{a,b} B_{p a} diag(g₀)_{a b} W_{p' b}` equals
 `δ_{ω ω'} positionPropagator c0 L 0 0 ω (x_{j'} - x_j)` for `p = (j,ω)`, `p' = (j',ω')`.
* `pureLocalCumulant_zero_eq_probe` (PROVEN): the `n`-fold joint cumulant of the first step equals
 the joint cumulant of `Y` with the probe covariance (`RG.referenceUV_covarianceCumulant_linear`).
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TwoBlock TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-! ### Probe sites and legs -/

/-- A probe site: a sample point and a chirality. -/
abbrev ProbeSite (N : ℕ) : Type := (Fin N × Fin N) × ℤˣ

/-- Number of probe sites. -/
noncomputable def probeDim (N : ℕ) : ℕ := Fintype.card (ProbeSite N)

/-- A fixed enumeration of the probe sites. -/
noncomputable def probeEquiv (N : ℕ) : ProbeSite N ≃ Fin (probeDim N) := Fintype.equivFin _

/-- The sign `±` of leg `ℓ` of `ψ^+_+ ψ^-_+ ψ^+_- ψ^-_-` (`true` for `ψ^+`). -/
def legPlus (ℓ : Fin 4) : Bool := ℓ.val % 2 = 0

/-- The chirality of leg `ℓ` of `ψ^+_+ ψ^-_+ ψ^+_- ψ^-_-`. -/
def legChir (ℓ : Fin 4) : ℤˣ := if ℓ.val < 2 then 1 else -1

/-- The coefficient `L^{-2} e^{± i p_n·x_j}` of `φ̂^±_{n,ω}` in `ψ^±_{x_j,ω}`. -/
noncomputable def probeCoeff (L : ℝ) (N : ℕ) (plus : Bool) (n : ℤ × ℤ) (j : Fin N × Fin N) : ℂ :=
  ((L : ℂ) ^ 2)⁻¹ * (if plus then samplePhase N n j else (samplePhase N n j)⁻¹)

/-- The generator vector of the position field `ψ^±_{x_j,ω}`. -/
noncomputable def fieldVec (L : ℝ) (N : ℕ) (plus : Bool) (w : ℤˣ) (j : Fin N × Fin N) :
    Gen (irDim c0 L) :=
  ∑ n : {n // n ∈ irModes c0 L},
    probeCoeff L N plus n.1 j • (Pi.single (phiIdx (irEquiv c0 L (n, w)) plus) 1 : Gen _)

theorem positionField_eq_ι (L : ℝ) (N : ℕ) (plus : Bool) (w : ℤˣ) (j : Fin N × Fin N) :
    positionField c0 L N plus w j = ExteriorAlgebra.ι ℂ (fieldVec c0 L N plus w j) := by
  unfold positionField fieldVec
  rw [map_sum, ← Finset.sum_coe_sort (irModes c0 L)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul]
  simp only [phiMode, dif_pos n.2, phi, gen, probeCoeff]

/-- The black (`ξ^-`) coefficients of the probes. -/
noncomputable def probeBlack (L : ℝ) (N : ℕ) : Fin (probeDim N) → Fin (irDim c0 L) → ℂ :=
  fun p a => if ((irEquiv c0 L).symm a).2 = ((probeEquiv N).symm p).2 then
    probeCoeff L N false ((irEquiv c0 L).symm a).1.1 ((probeEquiv N).symm p).1 else 0

/-- The white (`ξ^+`) coefficients of the probes. -/
noncomputable def probeWhite (L : ℝ) (N : ℕ) : Fin (probeDim N) → Fin (irDim c0 L) → ℂ :=
  fun p a => if ((irEquiv c0 L).symm a).2 = ((probeEquiv N).symm p).2 then
    probeCoeff L N true ((irEquiv c0 L).symm a).1.1 ((probeEquiv N).symm p).1 else 0

/-- The colour-linear substitution of the probes, extended by the identity on externals. -/
noncomputable def probeMap (L : ℝ) (N : ℕ) :
    GeneratorSpace (probeDim N) × GeneratorSpace (irDim c0 L) →ₗ[ℂ]
      GeneratorSpace (irDim c0 L) × GeneratorSpace (irDim c0 L) :=
  (firstStepGaussianLinearGeneratorMap (probeBlack c0 L N) (probeWhite c0 L N)).prodMap
    (LinearMap.id : GeneratorSpace (irDim c0 L) →ₗ[ℂ] GeneratorSpace (irDim c0 L))

/-- The probe generator of leg `ℓ` at the sample point `j`. -/
noncomputable def legProbe (L : ℝ) (N : ℕ) (ℓ : Fin 4) (j : Fin N × Fin N) :
    GeneratorSpace (probeDim N) :=
  if legPlus ℓ then whiteVector (probeEquiv N (j, legChir ℓ))
  else blackVector (probeEquiv N (j, legChir ℓ))

/-- The external vector of leg `ℓ` at the sample point `j`. -/
noncomputable def legExternal (L : ℝ) (N : ℕ) (ℓ : Fin 4) (j : Fin N × Fin N) :
    GeneratorSpace (irDim c0 L) :=
  phiGen (fieldVec c0 L N (legPlus ℓ) (legChir ℓ) j)

/-- The complete probe vertex `Π_ℓ (ξ_ℓ(x_j) + φ_ℓ(x_j))` at the sample point `j`. -/
noncomputable def probeVertex (L : ℝ) (N : ℕ) (j : Fin N × Fin N) :
    GaussianExternalAlgebra (probeDim N) (irDim c0 L) :=
  (List.ofFn fun ℓ : Fin 4 =>
    ExteriorAlgebra.ι ℂ ((legProbe L N ℓ j, 0) + (0, legExternal c0 L N ℓ j))).prod

/-- The probe exponent `Y = t (L/N)² Σ_j Π_ℓ (ξ_ℓ(x_j) + φ_ℓ(x_j))`. -/
noncomputable def probeExponent (L : ℝ) (N : ℕ) (t : ℝ) :
    GaussianExternalAlgebra (probeDim N) (irDim c0 L) :=
  ((t : ℂ) * ((L : ℂ) / N) ^ 2) • ∑ j : Fin N × Fin N, probeVertex c0 L N j

/-! ### The generator identity -/

theorem shiftGen_phiIdx {m : ℕ} (a : Fin m) (plus : Bool) :
    shiftGen (Pi.single (phiIdx a plus) (1 : ℂ) : Gen m) =
      Pi.single (phiIdx a plus) 1 + Pi.single (xiIdx a plus) 1 := by
  have hlt : (phiIdx a plus).val < 2 * m := by
    have := a.isLt; simp only [phiIdx]; split_ifs <;> omega
  have hx : (⟨(phiIdx a plus).val + 2 * m, by omega⟩ : Fin (4 * m)) = xiIdx a plus := by
    cases plus <;> (apply Fin.ext; simp [phiIdx, xiIdx]; omega)
  rw [single_eq_basisFun, shiftGen, Module.Basis.constr_basis, dif_pos hlt]
  ext k
  rw [← hx]
  simp only [Pi.add_apply, Pi.single_apply, Pi.basisFun_apply]

theorem split_shift_phiIdx {m : ℕ} (a : Fin m) (plus : Bool) :
    (LinearMap.prod xiGen phiGen) (shiftGen (Pi.single (phiIdx a plus) (1 : ℂ) : Gen m)) =
      ((if plus then whiteVector a else blackVector a), phiGen (Pi.single (phiIdx a plus) 1)) := by
  have hlt : (phiIdx a plus).val < 2 * m := by
    have := a.isLt; simp only [phiIdx]; split_ifs <;> omega
  have hge : 2 * m ≤ (xiIdx a plus).val := by simp only [xiIdx]; omega
  change (xiGen (shiftGen _), phiGen (shiftGen _)) = _
  rw [shiftGen_phiIdx, map_add, map_add, xiGen_single, xiGen_single, phiGen_single,
    phiGen_single, xiPart_of_lt hlt, phiPart_of_le hge, zero_add, add_zero]
  cases plus
  · simp [xiPart_xiIdx_false]
  · simp [xiPart_xiIdx_true]

theorem probeMap_leg (L : ℝ) (N : ℕ) (ℓ : Fin 4) (j : Fin N × Fin N) :
    probeMap c0 L N ((legProbe L N ℓ j, 0) + (0, legExternal c0 L N ℓ j)) =
      (LinearMap.prod xiGen phiGen) (shiftGen (fieldVec c0 L N (legPlus ℓ) (legChir ℓ) j)) := by
  simp only [fieldVec, map_sum, map_smul, split_shift_phiIdx, probeMap, Prod.mk_add_mk, add_zero,
    zero_add, LinearMap.prodMap_apply, LinearMap.id_apply, legExternal]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    simp only [Prod.smul_fst]
    have hre : ∀ (v : Fin (irDim c0 L) → GeneratorSpace (irDim c0 L))
        (c : Fin (irDim c0 L) → ℂ),
        ∑ k, c k • v k = ∑ A : IRPair c0 L, c (irEquiv c0 L A) • v (irEquiv c0 L A) :=
      fun v c => (Equiv.sum_comp (irEquiv c0 L) (fun k => c k • v k)).symm
    unfold legProbe
    cases hp : legPlus ℓ
    · simp only [Bool.false_eq_true, if_false, firstStepGaussianLinearGeneratorMap_black]
      rw [hre, Fintype.sum_prod_type]
      simp only [probeBlack, Equiv.symm_apply_apply, hp]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_eq_single (legChir ℓ)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [if_true, firstStepGaussianLinearGeneratorMap_white]
      rw [hre, Fintype.sum_prod_type]
      simp only [probeWhite, Equiv.symm_apply_apply, hp]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_eq_single (legChir ℓ)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Prod.snd_sum]
    simp only [Prod.smul_snd]

/-- **The first step on position probes** (PROVEN): if the sample grid resolves the infrared
modes, the split first-step exponent is the colour-linear substitution of the probe exponent. -/
theorem splitAlg_pureLocalStepExponent_zero (t : ℝ) {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN0 : 0 < N)
    (hN : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N) :
    splitAlg (P.pureLocalStepExponent c0 t 0 L) =
      ExteriorAlgebra.map (probeMap c0 L N) (probeExponent c0 L N t) := by
  rw [P.pureLocalStepExponent_zero c0 t L, localQuartic_eq_sampled c0 L hL N hN0 hN]
  simp only [probeExponent, map_smul, map_sum, smul_smul, probeVertex, map_list_prod,
    List.map_ofFn, Function.comp_def, ExteriorAlgebra.map_apply_ι, probeMap_leg]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [positionField_eq_ι, splitAlg, substitute, map_mul, ExteriorAlgebra.map_apply_ι,
    List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  rfl

/-! ### The probe covariance -/

/-- The sample point `x_j = (L/N) j` in adapted coordinates. -/
noncomputable def samplePoint (L : ℝ) (N : ℕ) (j : Fin N × Fin N) : ℝ × ℝ :=
  ((L / N) * ((j.1 : ℕ) : ℝ), (L / N) * ((j.2 : ℕ) : ℝ))

/-- The probe covariance: `δ_{ωω'} G_ω(x_{j'} - x_j)`. -/
noncomputable def probeCovariance (L : ℝ) (N : ℕ) : Matrix (Fin (probeDim N)) (Fin (probeDim N)) ℂ :=
  fun p p' => if ((probeEquiv N).symm p).2 = ((probeEquiv N).symm p').2 then
    P.positionPropagator c0 L 0 0 ((probeEquiv N).symm p).2
      (samplePoint L N ((probeEquiv N).symm p').1 - samplePoint L N ((probeEquiv N).symm p).1)
  else 0

theorem samplePhase_div (L : ℝ) (hL : L ≠ 0) (N : ℕ) (hN : 0 < N) (n : ℤ × ℤ)
    (j j' : Fin N × Fin N) :
    samplePhase N n j' * (samplePhase N n j)⁻¹ =
      Complex.exp (Complex.I * (momentumPairing (adaptedMode L n)
        (samplePoint L N j' - samplePoint L N j) : ℂ)) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  rw [samplePhase, samplePhase, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  simp only [momentumPairing, adaptedMode, samplePoint, Prod.fst_sub, Prod.snd_sub]
  push_cast
  field_simp
  ring

/-- **The pulled-back covariance is the position propagator** (PROVEN). -/
theorem probeCovariance_eq {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N) :
    (Matrix.of fun p p' => ∑ a, ∑ b, probeBlack c0 L N p a *
      Matrix.diagonal (P.shellCovariance c0 L 0 0) a b * probeWhite c0 L N p' b) =
      P.probeCovariance c0 L N := by
  ext p p'
  have hL2 : ((L : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL)
  simp only [Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← (irEquiv c0 L).sum_comp, Fintype.sum_prod_type]
  simp only [probeBlack, probeWhite, Equiv.symm_apply_apply, probeCovariance]
  set ω := ((probeEquiv N).symm p).2
  set ω' := ((probeEquiv N).symm p').2
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single ω]
  · by_cases hω : ω = ω'
    · rw [if_pos hω, positionPropagator, Finset.mul_sum, ← Finset.sum_coe_sort (irModes c0 L)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [shellCovariance, Equiv.symm_apply_apply, if_pos hω]
      simp only [probeCoeff, Bool.false_eq_true, if_false, if_true]
      rw [← samplePhase_div L hL N hN n.1]
      simp only [shellMultiplier, modeMomentum]
      push_cast
      field_simp
    · rw [if_neg hω]
      refine Finset.sum_eq_zero fun n _ => ?_
      simp [hω]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The first-step cumulant on position probes** (PROVEN): the `n`-fold joint cumulant of the
split first-step exponent with covariance `diag g₀` equals the joint cumulant of the probe exponent
with the probe covariance. -/
theorem pureLocalCumulant_zero_eq_probe (t : ℝ) {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN0 : 0 < N)
    (hN : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N) (n : ℕ) :
    gaussianCovarianceJointCumulant (Matrix.diagonal (P.pureLocalStepCovariance c0 t 0 L))
        (fun _ : Fin n => splitAlg (P.pureLocalStepExponent c0 t 0 L)) =
      gaussianCovarianceJointCumulant (P.probeCovariance c0 L N)
        (fun _ : Fin n => probeExponent c0 L N t) := by
  rw [P.pureLocalStepCovariance_zero c0 t L, P.splitAlg_pureLocalStepExponent_zero c0 t hL hN0 hN]
  rw [probeMap, referenceUV_covarianceCumulant_linear, P.probeCovariance_eq c0 hL hN0]

end GMT20Parameters

end TiltedIsing.Impl.Reference
