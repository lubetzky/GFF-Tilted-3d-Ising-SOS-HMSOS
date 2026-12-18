-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeProjection
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeConservation
import TiltedIsing.Impl.Reference.GMT17PureLocalJetScaling
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestart
import Mathlib.Tactic

/-! # Exact conservation for the unaveraged shell coefficients

The nonzero exterior coefficients of the actual fixed-order mode
operation lie on the zero total signed momentum constraint. The
integer formulation uses twice each antiperiodic momentum label.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- The signed doubled antiperiodic momentum index of a split mode
generator. Black mode labels carry the negative sign. -/
@[expose] noncomputable def signedSplitModeMomentum (c0 L : ℝ) (i : Fin (2*irDim c0 L)) : ℤ × ℤ :=
  if h : i.val < irDim c0 L then
    let n := ((irEquiv c0 L).symm ⟨i.val,h⟩).1.1
    (-(2*n.1+1), -(2*n.2+1))
  else
    let n := ((irEquiv c0 L).symm ⟨i.val-irDim c0 L, by omega⟩).1.1
    (2*n.1+1, 2*n.2+1)

private theorem splitTranslationWeight_eq_exponential (c0 L : ℝ) {N : ℕ}
    (a : Fin N × Fin N) (i : Fin (2*irDim c0 L)) :
    let m := signedSplitModeMomentum c0 L i
    splitTranslationWeight c0 L a i = Complex.exp (Real.pi * Complex.I *
      ((m.1 : ℂ)*(a.1.val : ℂ) + (m.2 : ℂ)*(a.2.val : ℂ)) / N) := by
  by_cases h : i.val < irDim c0 L
  · simp only [signedSplitModeMomentum, splitTranslationWeight, dite_eq_left h, samplePhase,
      Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, ← Complex.exp_neg]
    congr 1
    ring
  · simp only [signedSplitModeMomentum, splitTranslationWeight, dite_eq_right h, samplePhase,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    congr 1
    ring

private theorem int_eq_zero_of_momentum_exponential {N : ℕ} (hN : 0 < N) {m : ℤ}
    (hm : |m| < N)
    (he : Complex.exp (Real.pi * Complex.I * m / N) = 1) : m = 0 := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp he
  have hπI : (Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hh : (Real.pi * Complex.I : ℂ) * ((m : ℂ) / N) =
      (Real.pi * Complex.I : ℂ) * (2 * k) := by
    calc
      _ = Real.pi * Complex.I * m / N := by ring
      _ = _ := hk.trans (by ring)
  have hc : (m : ℂ) = (2 * (k : ℂ)) * (N : ℂ) :=
    (div_eq_iff hNc).mp (mul_left_cancel₀ hπI hh)
  have hmk : m = 2 * k * (N : ℤ) := by exact_mod_cast hc
  by_contra hm₀
  have hk₀ : k ≠ 0 := by
    rintro rfl
    simp only [mul_zero,zero_mul] at hmk
    exact hm₀ hmk
  have hk₁ : 1 ≤ |k| := Int.one_le_abs hk₀
  rw [hmk,abs_mul,abs_mul,Nat.abs_cast,abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at hm
  nlinarith only [hm, (Nat.cast_nonneg N : (0 : ℤ) ≤ N),
    mul_le_mul_of_nonneg_right hk₁ (Nat.cast_nonneg N : (0 : ℤ) ≤ N)]

private theorem taylorUnprojectedModeHistory_translate
    (P : GMT20Parameters) (c0 t L : ℝ) {N : ℕ} (a : Fin N × Fin N)
    (z : ℕ → ℂ) (r : ℕ → ℕ → LocalValues) (k n : ℕ) :
    taylorModeTranslate c0 L N a (P.taylorUnprojectedModeHistory c0 t L z r k n) =
      P.taylorUnprojectedModeHistory c0 t L z r k n := by
  induction k generalizing n with
  | zero => simp only [taylorUnprojectedModeHistory,map_zero]
  | succ k ih =>
    let V q := rescaleEven (1+z k)⁻¹ (P.taylorUnprojectedModeHistory c0 t L z r k q) +
      if q = 0 then (t : ℂ) • localQuartic c0 L else 0
    let g := P.shellCovariance c0 L k (z k)
    let X := embedSplitModes (irDim c0 L) (siteLogTotalOrder (Matrix.diagonal g)
      (fun q => ExteriorAlgebra.map (splitModeGen (irDim c0 L)) (V q)) (n+1))
    have hV q : taylorModeTranslate c0 L N a (V q) = V q := by
      simp only [V,map_add,taylorModeTranslate_rescaleEven,ih]
      split_ifs <;> simp only [map_smul,taylorModeTranslate_localQuartic,map_zero]
    have hX : taylorModeTranslate c0 L N a X = X :=
      modeOrder_invariant_of_modeInput c0 L a g V (n+1) hV
    change taylorModeTranslate c0 L N a (X - algebraMap ℂ _ (scalarPart X) -
      localValuesPolynomial c0 L (r k n)) = X - algebraMap ℂ _ (scalarPart X) -
        localValuesPolynomial c0 L (r k n)
    simp only [map_sub,hX,AlgHom.commutes,taylorModeTranslate_localValuesPolynomial]

private theorem signedSplitModeMomentum_sum_eq_zero_of_invariant
    (c0 L : ℝ) (X : Algebra (irDim c0 L)) (S : Finset (Fin (2*irDim c0 L)))
    (hX : (monomialBasis (irDim c0 L)).coord S X ≠ 0)
    (hInv : ∀ (N : ℕ) (a : Fin N × Fin N), siteScaleBy (splitTranslationWeight c0 L a) X = X) :
    ∑ i ∈ S, signedSplitModeMomentum c0 L i = 0 := by
  let m := ∑ i ∈ S, signedSplitModeMomentum c0 L i
  have he (N : ℕ) (a : Fin N × Fin N) :
      Complex.exp (Real.pi * Complex.I *
        ((m.1 : ℂ)*(a.1.val : ℂ) + (m.2 : ℂ)*(a.2.val : ℂ)) / N) = 1 := by
    have hs := hInv N a
    have hcoord := congrArg ((monomialBasis (irDim c0 L)).coord S) hs
    rw [coord_siteScaleBy] at hcoord
    have hp := mul_right_cancel₀ hX (hcoord.trans (one_mul _).symm)
    simp_rw [splitTranslationWeight_eq_exponential] at hp
    rw [← Complex.exp_sum] at hp
    let f (i : Fin (2*irDim c0 L)) := (signedSplitModeMomentum c0 L i).1
    let g (i : Fin (2*irDim c0 L)) := (signedSplitModeMomentum c0 L i).2
    have hsum : (∑ i ∈ S, (Real.pi * Complex.I *
        ((f i : ℂ)*(a.1.val : ℂ) + (g i : ℂ)*(a.2.val : ℂ)) / N)) =
        Real.pi * Complex.I * ((m.1 : ℂ)*(a.1.val : ℂ) + (m.2 : ℂ)*(a.2.val : ℂ)) / N := by
      have hm₁ : m.1 = ∑ i ∈ S, f i := Prod.fst_sum
      have hm₂ : m.2 = ∑ i ∈ S, g i := Prod.snd_sum
      rw [hm₁,hm₂]
      simp only [Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum, div_eq_mul_inv]
    rwa [hsum] at hp
  let N := max m.1.natAbs m.2.natAbs + 2
  have hN : 1 < N := by dsimp only [N]; omega
  let a : Fin N := ⟨1,hN⟩
  let b : Fin N := ⟨0,by omega⟩
  have h₁ : |m.1| < N := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (lt_of_le_of_lt (le_max_left m.1.natAbs m.2.natAbs)
      (show max m.1.natAbs m.2.natAbs < N from Nat.lt_add_of_pos_right (by decide : 0 < 2)))
  have h₂ : |m.2| < N := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (lt_of_le_of_lt (le_max_right m.1.natAbs m.2.natAbs)
      (show max m.1.natAbs m.2.natAbs < N from Nat.lt_add_of_pos_right (by decide : 0 < 2)))
  apply Prod.ext
  · refine int_eq_zero_of_momentum_exponential (by omega : 0 < N) h₁ ?_
    simpa only [a,b,Nat.cast_one,Nat.cast_zero,mul_one,mul_zero,add_zero] using he N (a,b)
  · refine int_eq_zero_of_momentum_exponential (by omega : 0 < N) h₂ ?_
    simpa only [a,b,Nat.cast_one,Nat.cast_zero,mul_one,mul_zero,zero_add] using he N (b,a)

/-- At every order of the actual mode-shell recurrence the signed
momentum of a nonzero split exterior coefficient vanishes exactly. -/
theorem taylorUnprojectedModeShellOrder_momentum_eq_zero_of_coord_ne_zero
    (P : GMT20Parameters) (c0 t L : ℝ) (z : ℕ → ℂ) (r : ℕ → ℕ → LocalValues) (k n : ℕ)
    (S : Finset (Fin (2*irDim c0 L))) :
    let V q := rescaleEven (1+z k)⁻¹ (P.taylorUnprojectedModeHistory c0 t L z r k q) +
      if q = 0 then (t : ℂ) • localQuartic c0 L else 0
    let W q := ExteriorAlgebra.map (splitModeGen (irDim c0 L)) (V q)
    let X := siteLogTotalOrder (Matrix.diagonal (P.shellCovariance c0 L k (z k))) W (n+1)
    (monomialBasis (irDim c0 L)).coord S X ≠ 0 →
    ∑ i ∈ S, signedSplitModeMomentum c0 L i = 0 := by
  intro V W X hX
  apply signedSplitModeMomentum_sum_eq_zero_of_invariant c0 L X S hX
  intro N a
  have hV q : taylorModeTranslate c0 L N a (V q) = V q := by
    simp only [V,map_add,taylorModeTranslate_rescaleEven,P.taylorUnprojectedModeHistory_translate]
    split_ifs <;> simp only [map_smul,taylorModeTranslate_localQuartic,map_zero]
  apply embedSplitModes_injective
  rw [← taylorModeTranslate_embedSplitModes]
  exact modeOrder_invariant_of_modeInput c0 L a _ V (n+1) hV

/-- Nonzero incoming mode coefficients satisfy the vertex conservation
constraint and have even valence. The latter follows from the odd
doubled antiperiodic label of each generator. -/
theorem taylorUnprojectedModeInput_support
    (P : GMT20Parameters) (c0 t L : ℝ) (z : ℕ → ℂ) (r : ℕ → ℕ → LocalValues) (k j : ℕ)
    (S : Finset (Fin (2*irDim c0 L))) :
    let V := rescaleEven (1+z k)⁻¹ (P.taylorUnprojectedModeHistory c0 t L z r k j) +
      if j = 0 then (t : ℂ) • localQuartic c0 L else 0
    let W := ExteriorAlgebra.map (splitModeGen (irDim c0 L)) V
    (monomialBasis (irDim c0 L)).repr W S ≠ 0 →
      (∑ i ∈ S, signedSplitModeMomentum c0 L i) = 0 ∧ Even S.card := by
  intro V W hW
  have hInv (N : ℕ) (a : Fin N × Fin N) : siteScaleBy (splitTranslationWeight c0 L a) W = W := by
    have hV : taylorModeTranslate c0 L N a V = V := by
      simp only [V,map_add,taylorModeTranslate_rescaleEven,P.taylorUnprojectedModeHistory_translate]
      split_ifs <;> simp only [map_smul,taylorModeTranslate_localQuartic,map_zero]
    apply embedSplitModes_injective
    rw [← taylorModeTranslate_embedSplitModes]
    have hproject : projectPureLocalModes Finset.univ V = embedSplitModes (irDim c0 L) W := by
      change embedSplitModes (irDim c0 L) (restrictSiteModes Finset.univ W) = _
      congr 1
      have hm : modeMask (Finset.univ : Finset (Fin (irDim c0 L))) = identityModeProbe (irDim c0 L) := by
        funext i j
        simp [modeMask,identityModeProbe]
      simp only [restrictSiteModes,hm,firstStepGaussianLinearGeneratorMap_identity,
        ExteriorAlgebra.map_id,AlgHom.id_apply]
    rw [← hproject, ← projectPureLocalModes_taylorModeTranslate,hV]
  have hm := signedSplitModeMomentum_sum_eq_zero_of_invariant c0 L W S
    (by simpa only [Module.Basis.coord_apply] using hW) hInv
  refine ⟨hm,?_⟩
  have h₁ : (∑ i ∈ S, (signedSplitModeMomentum c0 L i).1) = 0 :=
    Prod.fst_sum.symm.trans (congrArg Prod.fst hm)
  have h₂ (i : Fin (2*irDim c0 L)) : (signedSplitModeMomentum c0 L i).1 % 2 = 1 := by
    unfold signedSplitModeMomentum
    split_ifs <;> dsimp only <;> omega
  have he := Finset.sum_int_mod S 2 (fun i => (signedSplitModeMomentum c0 L i).1)
  rw [h₁] at he
  simp only [h₂,Finset.sum_const,nsmul_eq_mul,mul_one,Int.zero_emod] at he
  exact Nat.even_iff.mpr (by exact_mod_cast he.symm)

end TiltedIsing.Impl.Reference.GMT20Parameters
