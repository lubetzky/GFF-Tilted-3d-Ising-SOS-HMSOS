-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GMT20FiniteWardObservables
public import TiltedIsing.Impl.RG.ReferenceDensityPairOccurrences
public import TiltedIsing.Impl.RG.ReferenceDensityTorusChainWeights
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardNormalization
import all TiltedIsing.Impl.RG.ReferenceDensityPairOccurrences
import TiltedIsing.Impl.RG.TruncatedExpectationColourBalance
import Mathlib.Tactic

/-! # Symmetries of the finite GMT20 Ward model

§5.7.2 [`sec:height-covariance`] with GMT20 (4.3)–(4.12).

* Evenness of the bubble and of the sampled potential under `k ↦ -k`.
* The fermionic sign of the paired occurrence family is `+1`: the pairs
  `ψ̄_i ψ_i` commute, and the Berezin integral of their product is one.
* Momentum conservation: the diagonal phase rotation
  `ψ̄_i ↦ e^{iθ·k_i} ψ̄_i`, `ψ_i ↦ e^{-iθ·k_i} ψ_i` preserves the Gaussian
  measure and the interaction and multiplies `ρ̂(p)` by `e^{iθ·p}`. Hence
  every expectation of density modes with nonzero total transfer vanishes.
* `ρ̂(p) = 0` off the finite set of retained differences.
-/

@[expose] public section

open Classical
open TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

/-! ## Evenness -/

/-- The finite-cutoff bubble is even in the transfer. -/
theorem referenceDensityTorusBubble_neg (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool)
    (p : ℤ × ℤ) :
    referenceDensityTorusBubble L hL N ω (-p) = referenceDensityTorusBubble L hL N ω p := by
  have h1 := referenceDensityTorusPairedLabels_eq_neg_bubble L hL N ω p
  have h2 := referenceDensityTorusPairedLabels_eq_neg_bubble L hL N ω (-p)
  have hswap : (∑ k : ReferenceDensityRetainedMode L hL N,
      ∑ j : ReferenceDensityRetainedMode L hL N,
        if j.val - k.val = -p then
          (((L : ℂ)^2)⁻¹ * referenceDensityPropagatorMultiplier L hL N ω j) *
          (((L : ℂ)^2)⁻¹ * referenceDensityPropagatorMultiplier L hL N ω k) else 0) =
      ∑ k : ReferenceDensityRetainedMode L hL N,
      ∑ j : ReferenceDensityRetainedMode L hL N,
        if j.val - k.val = p then
          (((L : ℂ)^2)⁻¹ * referenceDensityPropagatorMultiplier L hL N ω j) *
          (((L : ℂ)^2)⁻¹ * referenceDensityPropagatorMultiplier L hL N ω k) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    have hc : (k.val - j.val = -p) ↔ (j.val - k.val = p) := by
      constructor
      · intro h; rw [← neg_sub, h, neg_neg]
      · intro h; rw [← neg_sub, h]
    simp only [hc, mul_comm]
  rw [hswap, h1] at h2
  have hL2 : ((L : ℂ) ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne'))
  exact (mul_left_cancel₀ hL2 (neg_injective h2)).symm

/-- The sampled Fourier potential is even: the potential is radial. -/
theorem gmt20WardPotentialSample_neg (P : GMT20WardTorusParameters) (L : ℝ) (p : ℤ × ℤ) :
    gmt20WardPotentialSample P L (-p) = gmt20WardPotentialSample P L p := by
  unfold gmt20WardPotentialSample GMT20WardTorusParameters.adaptedPotentialFourier
  rw [← MeasureTheory.integral_neg_eq_self]
  congr 1
  funext x
  have hr : P.adaptedPotential (-x) = P.adaptedPotential x :=
    P.adaptedPotential_radial _ _ (by simp [momentumNorm])
  rw [hr]
  congr 2
  simp only [momentumPairing, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Int.cast_neg]
  push_cast
  ring_nf

/-! ## The paired Wick sign -/

/-- The fermionic sign of the paired occurrence family is one. -/
theorem referenceDensityPairedOccurrenceFamily_wickSign
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ} (owner : Fin q → V) :
    (referenceDensityPairedOccurrenceFamily owner).wickSign = 1 := by
  set a := referenceDensityPairedOccurrenceFamily owner
  have hq : q + q + 0 = 2 * q := by omega
  let vec : Fin (q + q + 0) → GeneratorSpace q :=
    fun j => Pi.basisFun ℂ (Fin (2 * q)) (Fin.cast hq j)
  have hprod := a.product vec
  -- the reassembled product is the product of the diagonal pairs
  have hins (v : V) : a.insertion vec v =
      ((referenceDensityCurrentSlots owner v).map (fun i => pair i i)).prod := by
    change (((referenceDensityCurrentSlots owner v).flatMap
      (fun i => [Fin.castAdd 0 (Fin.castAdd q i), Fin.castAdd 0 (Fin.natAdd q i)])).map
        (fun j => ExteriorAlgebra.ι ℂ (vec j))).prod = _
    rw [List.flatMap, List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, pair, psiB, psiW, vec, Pi.basisFun_apply]
    congr 3 <;> ext <;> simp [Fin.castAdd, Fin.natAdd]
  have hperm : ((Finset.univ.sort (· ≤ ·)).flatMap
      (referenceDensityCurrentSlots owner)).Perm (List.finRange q) := by
    have hn : ((Finset.univ.sort (· ≤ ·)).flatMap
        (referenceDensityCurrentSlots owner)).Nodup := by
      apply List.nodup_flatMap.mpr
      refine ⟨fun v _ => Finset.sort_nodup _ _, ?_⟩
      refine (Finset.sort_nodup _ _).imp fun {u v} huv => ?_
      intro i hu hv
      simp only [referenceDensityCurrentSlots, Finset.mem_sort, Finset.mem_filter,
        Finset.mem_univ, true_and] at hu hv
      exact huv (hu.symm.trans hv)
    apply (List.perm_ext_iff_of_nodup hn (List.nodup_finRange _)).mpr
    intro i
    simp only [List.mem_finRange, iff_true]
    exact List.mem_flatMap.mpr ⟨owner i, by simp, by simp [referenceDensityCurrentSlots]⟩
  have hLHS : ((Finset.univ.sort (· ≤ ·)).map (a.insertion vec)).prod =
      (List.ofFn fun i : Fin q => pair i i).prod := by
    rw [show a.insertion vec = _ from funext hins]
    have e : (List.map (fun x => (List.map (fun i => pair i i)
          (referenceDensityCurrentSlots owner x)).prod) (Finset.univ.sort (· ≤ ·))).prod =
        (((Finset.univ.sort (· ≤ ·)).flatMap (referenceDensityCurrentSlots owner)).map
          (fun i => pair i i)).prod := by
      rw [List.map_flatMap, List.flatMap, List.prod_flatten, List.map_map]
      rfl
    rw [e, List.ofFn_eq_map]
    exact (hperm.map _).prod_eq' (List.pairwise_map.mpr
      (List.pairwise_of_forall fun i j => pair_commute i i (pair j j)))
  have hι : ExteriorAlgebra.ιMulti ℂ (q + q + 0) vec = monomialBasis q Finset.univ := by
    rw [monomialBasis_univ, ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply,
      List.ofFn_congr hq]
    simp [vec]
  have hB := congrArg (berezin q) hprod
  rw [hLHS, berezin_diagonal_pairs, map_smul, hι] at hB
  simp only [berezin_monomial, ↓reduceIte, smul_eq_mul] at hB
  rw [GaussianOccurrenceFamily.wickSign]
  exact_mod_cast hB.symm

/-! ## Momentum conservation -/

private noncomputable def wardModeWeights {n : ℕ} (t : Fin n → ℂ) : Fin (2 * n) → ℂ :=
  fun i => Fin.addCases t (fun j => (t j)⁻¹) (Fin.cast (two_mul n) i)

/-- The diagonal gauge `ψ̄_i ↦ t_i ψ̄_i`, `ψ_i ↦ t_i⁻¹ ψ_i`. -/
private noncomputable def wardModeGauge {n : ℕ} (t : Fin n → ℂ) : Algebra n →ₐ[ℂ] Algebra n :=
  ExteriorAlgebra.map (gaussianDiagonalScale (wardModeWeights t))

private theorem wardModeGauge_black {n : ℕ} (t : Fin n → ℂ) (i : Fin n) :
    wardModeGauge t (psiB i) = t i • psiB i := by
  unfold wardModeGauge psiB
  rw [ExteriorAlgebra.map_apply_ι, ← map_smul]
  congr 1
  ext j
  by_cases hj : j = i.castLE (by omega)
  · subst j
    simp [gaussianDiagonalScale, wardModeWeights]
    exact Fin.addCases_left _
  · simp [gaussianDiagonalScale, hj]

private theorem wardModeGauge_white {n : ℕ} (t : Fin n → ℂ) (i : Fin n) :
    wardModeGauge t (psiW i) = (t i)⁻¹ • psiW i := by
  unfold wardModeGauge psiW
  rw [ExteriorAlgebra.map_apply_ι, ← map_smul]
  congr 1
  ext j
  by_cases hj : j = (⟨n + i.val, by omega⟩ : Fin (2 * n))
  · subst j
    change wardModeWeights t (Fin.cast (two_mul n).symm (Fin.natAdd n i)) * _ = _
    simp only [wardModeWeights, Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_right,
      Pi.single_eq_same, mul_one, Pi.smul_apply, smul_eq_mul]
  · simp [gaussianDiagonalScale, hj]

private theorem wardModeGauge_bilinear {n : ℕ} (t : Fin n → ℂ) (c : ℂ)
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : ∀ i j, K i j ≠ 0 → t i * (t j)⁻¹ = c) :
    wardModeGauge t (bilinearForm n K) = c • bilinearForm n K := by
  simp only [bilinearForm, map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : K i j = 0
  · simp [h]
  rw [pair, map_mul, wardModeGauge_black, wardModeGauge_white, smul_mul_smul_comm, hK i j h,
    smul_comm]

private theorem wardModeGauge_berezin {n : ℕ} (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0)
    (F : Algebra n) : berezin n (wardModeGauge t F) = berezin n F := by
  rw [wardModeGauge, berezin_map_diagonal]
  have hProd : (∏ i : Fin (2*n), wardModeWeights t i) = 1 := by
    calc
      _ = ∏ i : Fin (n+n), (Fin.addCases t (fun j => (t j)⁻¹) i : ℂ) :=
        (finCongr (two_mul n)).prod_comp _
      _ = 1 := by
        rw [Fin.prod_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (ht i)
  rw [hProd, one_mul]

private theorem wardModeGauge_finiteExp {n : ℕ} (t : Fin n → ℂ) (V : Algebra n)
    (h : wardModeGauge t V = V) (degree : ℕ) :
    wardModeGauge t (finiteExp degree V) = finiteExp degree V := by
  simp [finiteExp, h]

/-- The Gaussian expectation with the interaction is invariant under every diagonal gauge
that fixes the interaction. -/
private theorem gmt20WardInsertion_wardModeGauge
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (t : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) → ℂ) (ht : ∀ i, t i ≠ 0)
    (hV : wardModeGauge t (gmt20WardInteraction P L hL N) = gmt20WardInteraction P L hL N)
    (F : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    gmt20WardInsertion P L hL N (wardModeGauge t F) = gmt20WardInsertion P L hL N F := by
  have hK : wardModeGauge t (bilinearForm _ (gmt20WardGaussianKernel P L hL N)) =
      bilinearForm _ (gmt20WardGaussianKernel P L hL N) := by
    rw [wardModeGauge_bilinear t 1, one_smul]
    intro i j h
    have hij : i = j := by
      by_contra hne
      exact h (Matrix.diagonal_apply_ne _ hne)
    subst hij
    exact mul_inv_cancel₀ (ht i)
  unfold gmt20WardInsertion gaussianExpectation
  let E := gmt20WardInteraction_even_zeroScalar P L hL N
  have hBerezin := wardModeGauge_berezin t ht
    (grassmannExp (gmt20WardInteraction P L hL N) E.1 E.2 * F *
      bilinearExp _ (gmt20WardGaussianKernel P L hL N))
  have hVE : wardModeGauge t (grassmannExp (gmt20WardInteraction P L hL N) E.1 E.2) =
      grassmannExp (gmt20WardInteraction P L hL N) E.1 E.2 :=
    wardModeGauge_finiteExp t _ hV _
  have hKE : wardModeGauge t (bilinearExp _ (gmt20WardGaussianKernel P L hL N)) =
      bilinearExp _ (gmt20WardGaussianKernel P L hL N) :=
    wardModeGauge_finiteExp t _ hK _
  simp only [map_mul (wardModeGauge t), hVE, hKE] at hBerezin
  rw [hBerezin]

/-- The torus character `p ↦ e^{iθ·p}`. -/
private noncomputable def wardCharacter (θ : ℝ × ℝ) (p : ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.I * ((θ.1 * p.1 + θ.2 * p.2 : ℝ) : ℂ))

private noncomputable def wardMomentumWeights (L : ℝ) (hL : 0 < L) (N : ℕ) (θ : ℝ × ℝ) :
    Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) → ℂ :=
  fun i => wardCharacter θ (referenceDensityTorusDecode L hL N i).2.val

private theorem wardCharacter_sub (θ : ℝ × ℝ) (p q : ℤ × ℤ) :
    wardCharacter θ p * (wardCharacter θ q)⁻¹ = wardCharacter θ (p - q) := by
  unfold wardCharacter
  rw [← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

private theorem wardCharacter_add (θ : ℝ × ℝ) (p q : ℤ × ℤ) :
    wardCharacter θ (p + q) = wardCharacter θ p * wardCharacter θ q := by
  unfold wardCharacter
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

private theorem wardMomentumGauge_densityFourier (L : ℝ) (hL : 0 < L) (N : ℕ) (θ : ℝ × ℝ)
    (ω : Bool) (p : ℤ × ℤ) :
    wardModeGauge (wardMomentumWeights L hL N θ) (referenceDensityTorusDensityFourier L hL N ω p) =
      wardCharacter θ p • referenceDensityTorusDensityFourier L hL N ω p := by
  apply wardModeGauge_bilinear
  intro i j h
  simp only [referenceDensityTorusDensityMatrix] at h
  split at h
  · rename_i hs
    rw [wardMomentumWeights, wardMomentumWeights, wardCharacter_sub, ← hs.2.2]
    rfl
  · exact (h rfl).elim

private theorem wardMomentumGauge_interaction (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) (θ : ℝ × ℝ) :
    wardModeGauge (wardMomentumWeights L hL N θ) (gmt20WardInteraction P L hL N) =
      gmt20WardInteraction P L hL N := by
  simp only [gmt20WardInteraction, referenceDensityTorusInteraction, map_sum, map_smul, map_mul,
    wardMomentumGauge_densityFourier, smul_mul_smul_comm, ← wardCharacter_add, add_neg_cancel]
  simp [wardCharacter]

private theorem wardMomentumWeights_ne_zero (L : ℝ) (hL : 0 < L) (N : ℕ) (θ : ℝ × ℝ) (i) :
    wardMomentumWeights L hL N θ i ≠ 0 := Complex.exp_ne_zero _

/-- An insertion of nonzero total transfer has zero expectation. -/
private theorem gmt20WardInsertion_eq_zero_of_transfer
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (F : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
    (s : ℤ × ℤ) (hs : s ≠ 0)
    (hF : ∀ θ, wardModeGauge (wardMomentumWeights L hL N θ) F = wardCharacter θ s • F) :
    gmt20WardInsertion P L hL N F = 0 := by
  have hθ : ∃ θ : ℝ × ℝ, wardCharacter θ s = -1 := by
    by_cases h1 : s.1 = 0
    · have h2 : s.2 ≠ 0 := fun h2 => hs (Prod.ext h1 h2)
      refine ⟨(0, Real.pi / s.2), ?_⟩
      have : ((0 : ℝ) * s.1 + Real.pi / s.2 * s.2 : ℝ) = Real.pi := by
        field_simp
        simp
      simp only [wardCharacter, this, mul_comm Complex.I, Complex.exp_pi_mul_I]
    · refine ⟨(Real.pi / s.1, 0), ?_⟩
      have : (Real.pi / s.1 * s.1 + (0 : ℝ) * s.2 : ℝ) = Real.pi := by
        field_simp
        simp
      simp only [wardCharacter, this, mul_comm Complex.I, Complex.exp_pi_mul_I]
  obtain ⟨θ, hθ⟩ := hθ
  have h := gmt20WardInsertion_wardModeGauge P L hL N (wardMomentumWeights L hL N θ)
    (wardMomentumWeights_ne_zero L hL N θ) (wardMomentumGauge_interaction P L hL N θ) F
  rw [hF θ, hθ, neg_one_smul] at h
  have hneg : gmt20WardInsertion P L hL N (-F) = -gmt20WardInsertion P L hL N F := by
    unfold gmt20WardInsertion gaussianExpectation
    rw [mul_neg, neg_mul, map_neg, neg_div]
  rw [hneg] at h
  linear_combination -h / 2

/-- Momentum conservation for one density mode. -/
theorem gmt20WardInsertion_densityFourier_eq_zero
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ) (a : Bool) (p : ℤ × ℤ)
    (hp : p ≠ 0) :
    gmt20WardInsertion P L hL N (referenceDensityTorusDensityFourier L hL N a p) = 0 :=
  gmt20WardInsertion_eq_zero_of_transfer P L hL N _ p hp fun θ =>
    wardMomentumGauge_densityFourier L hL N θ a p

/-- Momentum conservation for two density modes. -/
theorem gmt20WardInsertion_densityFourier_mul_eq_zero
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ) (a b : Bool) (p p' : ℤ × ℤ)
    (hp : p + p' ≠ 0) :
    gmt20WardInsertion P L hL N (referenceDensityTorusDensityFourier L hL N a p *
      referenceDensityTorusDensityFourier L hL N b p') = 0 :=
  gmt20WardInsertion_eq_zero_of_transfer P L hL N _ _ hp fun θ => by
    rw [map_mul, wardMomentumGauge_densityFourier, wardMomentumGauge_densityFourier,
      smul_mul_smul_comm, wardCharacter_add]

/-- The connected two-density insertion vanishes unless the transfers cancel. -/
theorem gmt20WardConnected_densityFourier_eq_zero
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ) (a b : Bool) (p p' : ℤ × ℤ)
    (hp : p + p' ≠ 0) :
    let A := referenceDensityTorusDensityFourier L hL N a p
    let B := referenceDensityTorusDensityFourier L hL N b p'
    let W := gmt20WardInsertion P L hL N
    W (A * B) / W 1 - W A * W B / (W 1) ^ 2 = 0 := by
  intro A B W
  have hAB : W (A * B) = 0 := gmt20WardInsertion_densityFourier_mul_eq_zero P L hL N a b p p' hp
  have hprod : W A * W B = 0 := by
    by_cases h : p = 0
    · subst h
      rw [zero_add] at hp
      simp only [W, B, gmt20WardInsertion_densityFourier_eq_zero P L hL N b p' hp, mul_zero]
    · simp only [W, A, gmt20WardInsertion_densityFourier_eq_zero P L hL N a p h, zero_mul]
  rw [hAB, hprod, zero_div, zero_div, sub_zero]

/-- Density modes outside the retained difference set vanish. -/
theorem referenceDensityTorusDensityFourier_eq_zero_of_not_mem (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω : Bool) (p : ℤ × ℤ) (hp : p ∉ referenceDensityTorusDifferenceSet L hL N) :
    referenceDensityTorusDensityFourier L hL N ω p = 0 := by
  have hK : referenceDensityTorusDensityMatrix L hL N ω p = 0 := by
    ext i j
    simp only [referenceDensityTorusDensityMatrix, Matrix.zero_apply]
    split_ifs with h
    · exact absurd (Finset.mem_image.mpr ⟨((referenceDensityTorusDecode L hL N i).2,
        (referenceDensityTorusDecode L hL N j).2), Finset.mem_univ _, h.2.2⟩) hp
    · rfl
  simp [referenceDensityTorusDensityFourier, hK, bilinearForm]

end TiltedIsing.Impl.RG
