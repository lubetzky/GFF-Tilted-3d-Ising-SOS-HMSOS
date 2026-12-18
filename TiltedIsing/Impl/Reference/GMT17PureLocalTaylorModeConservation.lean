-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderModeRestart
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchorAverage
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderPhysicalTail
import all TiltedIsing.Impl.Reference.GMT17PureLocalProjectedJetCoefficient
import TiltedIsing.Impl.Reference.GMT17PureLocalDerivativeExponent
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorProjectedAverage
import Mathlib.Tactic

/-! # Momentum conservation in the mode recursion

The diagonal shell covariance pairs opposite translation characters.
Consequently the fixed-order logarithm preserves the common translation
symmetry of the incoming coefficients, as does the local subtraction.
This is an internal step for the torus limit.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open scoped ExteriorAlgebra

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

private theorem taylorModeTranslate_localQuartic (c0 L : ℝ) {N : ℕ}
    (a : Fin N × Fin N) :
    taylorModeTranslate c0 L N a (localQuartic c0 L) = localQuartic c0 L := by
  simp only [localQuartic, map_smul, map_sum]
  apply congrArg (fun X : Alg (irDim c0 L) => ((L : ℂ)^6)⁻¹ • X)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, taylorModeTranslate_phiMode, smul_mul_smul_comm, signedSamplePhase,
    Bool.false_eq_true, ite_false, ite_true]
  rw [samplePhase_product]
  simp

private theorem taylorModeTranslate_localValuesPolynomial (c0 L : ℝ) {N : ℕ}
    (a : Fin N × Fin N) (r : LocalValues) :
    taylorModeTranslate c0 L N a (localValuesPolynomial c0 L r) =
      localValuesPolynomial c0 L r := by
  have hq (nu grad) : taylorModeTranslate c0 L N a (localQuadratic c0 L nu grad) =
      localQuadratic c0 L nu grad := by
    simp only [localQuadratic, map_smul, map_sum, map_mul, taylorModeTranslate_phiMode,
      smul_mul_smul_comm, signedSamplePhase, Bool.false_eq_true, ite_false, ite_true,
      mul_inv_cancel₀ (Complex.exp_ne_zero _), samplePhase, one_smul]
  simp only [localValuesPolynomial, map_add, map_smul, hq, taylorModeTranslate_localQuartic]

private noncomputable def splitTranslationWeight (c0 L : ℝ) {N : ℕ}
    (a : Fin N × Fin N) (i : Fin (2 * irDim c0 L)) : ℂ :=
  if h : i.val < irDim c0 L then
    (samplePhase N ((irEquiv c0 L).symm ⟨i.val, h⟩).1.1 a)⁻¹
  else
    samplePhase N ((irEquiv c0 L).symm ⟨i.val-irDim c0 L, by omega⟩).1.1 a

private theorem splitTranslationWeight_black (c0 L : ℝ) {N : ℕ}
    (a : Fin N × Fin N) (i : Fin (irDim c0 L)) :
    splitTranslationWeight c0 L a (siteBlackIndex i) =
      (samplePhase N ((irEquiv c0 L).symm i).1.1 a)⁻¹ := by
  simp [splitTranslationWeight, siteBlackIndex, i.isLt]

private theorem splitTranslationWeight_white (c0 L : ℝ) {N : ℕ}
    (a : Fin N × Fin N) (i : Fin (irDim c0 L)) :
    splitTranslationWeight c0 L a (siteWhiteIndex i) =
      samplePhase N ((irEquiv c0 L).symm i).1.1 a := by
  have h : ¬(siteWhiteIndex i).val < irDim c0 L := by
    change ¬irDim c0 L + i.val < irDim c0 L
    omega
  unfold splitTranslationWeight
  rw [dite_eq_right h]
  have hi : (⟨(siteWhiteIndex i).val-irDim c0 L, by omega⟩ : Fin (irDim c0 L)) = i := by
    apply Fin.ext
    simp [siteWhiteIndex]
  rw [hi]

private theorem taylorModeTranslate_phi (c0 L : ℝ) {N : ℕ}
    (a : Fin N × Fin N) (p : Bool) (i : Fin (irDim c0 L)) :
    taylorModeTranslate c0 L N a (phi p i) =
      signedSamplePhase N p ((irEquiv c0 L).symm i).1.1 a • phi p i := by
  obtain ⟨⟨⟨n, hn⟩, w⟩, rfl⟩ := (irEquiv c0 L).surjective i
  simpa only [phiMode, dite_eq_left hn, Equiv.symm_apply_apply] using
    taylorModeTranslate_phiMode c0 L N a p w n

private theorem taylorModeTranslate_embedSplitModes (c0 L : ℝ) {N : ℕ}
    (a : Fin N × Fin N) (X : Algebra (irDim c0 L)) :
    taylorModeTranslate c0 L N a (embedSplitModes (irDim c0 L) X) =
      embedSplitModes (irDim c0 L) (siteScaleBy (splitTranslationWeight c0 L a) X) := by
  have he : (taylorModeTranslate c0 L N a).comp (embedSplitModes (irDim c0 L)) =
      (embedSplitModes (irDim c0 L)).comp (siteScaleBy (splitTranslationWeight c0 L a)) := by
    apply ExteriorAlgebra.hom_ext
    refine (Pi.basisFun ℂ _).ext fun i => ?_
    let m := irDim c0 L
    let b := Pi.basisFun ℂ (Fin (2*m))
    change taylorModeTranslate c0 L N a (embedSplitModes m (ExteriorAlgebra.ι ℂ (b i))) =
      embedSplitModes m (siteScaleBy (splitTranslationWeight c0 L a) (ExteriorAlgebra.ι ℂ (b i)))
    have hs : siteScaleBy (splitTranslationWeight c0 L a) (ExteriorAlgebra.ι ℂ (b i)) =
        splitTranslationWeight c0 L a i • ExteriorAlgebra.ι ℂ (b i) := by
      rw [siteScaleBy, ExteriorAlgebra.map_apply_ι, Module.Basis.constr_basis, map_smul]
    rw [hs, map_smul]
    by_cases hi : i.val < m
    · let j : Fin m := ⟨i.val, hi⟩
      have h : i = siteBlackIndex j := Fin.ext rfl
      have hg : embedSplitModes m (ExteriorAlgebra.ι ℂ (b i)) = phi false j := by
        simp only [embedSplitModes, phiEmbed, AlgHom.comp_apply, ExteriorAlgebra.map_apply_ι, b,
          extSiteMap, Module.Basis.constr_basis, dite_eq_left hi,
          phiEmbedGen_phiGen_phiIdx, identityModeProbe, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, j, phi, gen]
      rw [hg, taylorModeTranslate_phi, h, splitTranslationWeight_black]
      rfl
    · let j : Fin m := ⟨i.val-m, by omega⟩
      have h : i = siteWhiteIndex j := by apply Fin.ext; simp [siteWhiteIndex,j]; omega
      have hg : embedSplitModes m (ExteriorAlgebra.ι ℂ (b i)) = phi true j := by
        simp only [embedSplitModes, phiEmbed, AlgHom.comp_apply, ExteriorAlgebra.map_apply_ι, b,
          extSiteMap, Module.Basis.constr_basis, dite_eq_right hi,
          phiEmbedGen_phiGen_phiIdx, identityModeProbe, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, j, phi, gen]
      rw [hg, taylorModeTranslate_phi, h, splitTranslationWeight_white]
      rfl
  exact AlgHom.congr_fun he X

private theorem modeOrder_invariant_of_input (c0 L : ℝ) {N : ℕ}
    (a : Fin N × Fin N) (g : Fin (irDim c0 L) → ℂ)
    (W : ℕ → Algebra (irDim c0 L)) (n : ℕ)
    (hW : ∀ q, siteScaleBy (splitTranslationWeight c0 L a) (W q) = W q) :
    taylorModeTranslate c0 L N a (embedSplitModes (irDim c0 L)
      (siteLogTotalOrder (Matrix.diagonal g) W n)) =
      embedSplitModes (irDim c0 L) (siteLogTotalOrder (Matrix.diagonal g) W n) := by
  rw [taylorModeTranslate_embedSplitModes]
  congr 1
  let f := splitTranslationWeight c0 L a
  have hC : (Matrix.of fun i j => f (siteBlackIndex i) * Matrix.diagonal g i j *
      f (siteWhiteIndex j)) = Matrix.diagonal g := by
    ext i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.of_apply, Matrix.diagonal_apply_eq, f, splitTranslationWeight_black,
        splitTranslationWeight_white]
      rw [mul_right_comm, inv_mul_cancel₀ (show samplePhase N _ a ≠ 0 from Complex.exp_ne_zero _), one_mul]
    · simp [Matrix.diagonal_apply_ne _ h]
  simp only [siteLogTotalOrder, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h := siteMixedLogCoefficient_siteScaleBy (Matrix.diagonal g) f (fun i => W (q.2 i))
  rw [hC] at h
  simpa only [f,hW] using h.symm

private theorem taylorModeTranslate_rescaleEven (c0 L : ℝ) {N : ℕ}
    (a : Fin N × Fin N) (c : ℂ) (X : Alg (irDim c0 L)) :
    taylorModeTranslate c0 L N a (rescaleEven c X) =
      rescaleEven c (taylorModeTranslate c0 L N a X) := by
  change ((taylorModeTranslate c0 L N a).toLinearMap.comp (rescaleEven c)) X =
    ((rescaleEven c).comp (taylorModeTranslate c0 L N a).toLinearMap) X
  apply LinearMap.congr_fun
  apply (basis (irDim c0 L)).ext
  intro S
  have hd : taylorModeTranslate c0 L N a (basis (irDim c0 L) S) ∈
      ⋀[ℂ]^S.card (Gen (irDim c0 L)) := by
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree]
    apply Submodule.subset_span
    rw [basis_eq_ιMulti_self, taylorModeTranslate, ExteriorAlgebra.map_apply_ιMulti]
    exact Set.mem_range_self _
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [rescaleEven_of_mem_exteriorPower c _ hd, rescaleEven, Module.Basis.constr_basis, map_smul]

private theorem modeOrder_invariant_of_modeInput (c0 L : ℝ) {N : ℕ}
    (a : Fin N × Fin N) (g : Fin (irDim c0 L) → ℂ)
    (V : ℕ → Alg (irDim c0 L)) (n : ℕ)
    (hV : ∀ q, taylorModeTranslate c0 L N a (V q) = V q) :
    let W q := ExteriorAlgebra.map (splitModeGen (irDim c0 L)) (V q)
    let X := embedSplitModes (irDim c0 L) (siteLogTotalOrder (Matrix.diagonal g) W n)
    taylorModeTranslate c0 L N a X = X := by
  intro W X
  apply modeOrder_invariant_of_input c0 L a g W n
  intro q
  apply embedSplitModes_injective
  rw [← taylorModeTranslate_embedSplitModes]
  have hproject : projectPureLocalModes Finset.univ (V q) = embedSplitModes (irDim c0 L) (W q) := by
    change embedSplitModes (irDim c0 L) (restrictSiteModes Finset.univ (W q)) = _
    congr 1
    have hm : modeMask (Finset.univ : Finset (Fin (irDim c0 L))) = identityModeProbe (irDim c0 L) := by
      funext i j
      simp [modeMask, identityModeProbe]
    simp only [restrictSiteModes, hm, firstStepGaussianLinearGeneratorMap_identity,
      ExteriorAlgebra.map_id, AlgHom.id_apply]
  rw [← hproject, ← projectPureLocalModes_taylorModeTranslate, hV]

private theorem taylorGridAverage_eq_of_invariant (c0 L : ℝ) {N : ℕ}
    (hN : 0 < N) (X : Alg (irDim c0 L)) (h : ∀ a, taylorModeTranslate c0 L N a X = X) :
    taylorGridAverage c0 L N X = X := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [taylorGridAverage, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
    h, Finset.sum_const, Fintype.card_prod, Fintype.card_fin, Finset.card_univ, ← pow_two,
    ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hNc),
    one_smul]

/-- All fixed-order mode remainders are translation invariant, even with
arbitrarily prescribed local subtraction coefficients. -/
theorem taylorModeHistoryOrder_translate (P : GMT20Parameters) (c0 t L : ℝ) (N : ℕ)
    (z : ℕ → ℂ) (r : ℕ → ℕ → LocalValues) (k : ℕ) (a : Fin N × Fin N) (n : ℕ) :
    taylorModeTranslate c0 L N a (P.taylorModeHistoryOrder c0 t L N z r k n) =
      P.taylorModeHistoryOrder c0 t L N z r k n := by
  induction k generalizing a n with
  | zero => simp [taylorModeHistoryOrder]
  | succ k ih =>
    let V q := rescaleEven (1+z k)⁻¹ (P.taylorModeHistoryOrder c0 t L N z r k q) +
      if q = 0 then (t : ℂ) • localQuartic c0 L else 0
    let W q := ExteriorAlgebra.map (splitModeGen (irDim c0 L)) (V q)
    let g := P.shellCovariance c0 L k (z k)
    let X := embedSplitModes (irDim c0 L) (siteLogTotalOrder (Matrix.diagonal g) W (n+1))
    have hV (a : Fin N × Fin N) (q : ℕ) : taylorModeTranslate c0 L N a (V q) = V q := by
      simp only [V, map_add, taylorModeTranslate_rescaleEven, ih]
      split_ifs <;> simp only [map_smul, taylorModeTranslate_localQuartic, map_zero]
    have hX (b : Fin N × Fin N) : taylorModeTranslate c0 L N b X = X :=
      modeOrder_invariant_of_modeInput c0 L b g V (n+1) (hV b)
    have hA : taylorModeTranslate c0 L N a (taylorGridAverage c0 L N X) =
        taylorGridAverage c0 L N X := by
      simp only [taylorGridAverage, LinearMap.smul_apply, LinearMap.sum_apply,
        AlgHom.toLinearMap_apply, hX, map_smul, map_sum]
    change taylorModeTranslate c0 L N a (projectPureLocalModes (lowShellModes c0 L (k+1))
      (taylorGridAverage c0 L N X - algebraMap ℂ _ (scalarPart (taylorGridAverage c0 L N X)) -
        localValuesPolynomial c0 L (r k n))) =
      projectPureLocalModes (lowShellModes c0 L (k+1))
        (taylorGridAverage c0 L N X - algebraMap ℂ _ (scalarPart (taylorGridAverage c0 L N X)) -
          localValuesPolynomial c0 L (r k n))
    rw [← projectPureLocalModes_taylorModeTranslate]
    simp only [map_sub, AlgHom.commutes, hA, taylorModeTranslate_localValuesPolynomial]

/-- The shell order computed from the mode history is unchanged by
grid averaging. In particular the average is unnecessary in the
mode-limit formula after the prescribed local coefficients are fixed. -/
theorem taylorModeHistoryShellOrder_gridAverage_eq
    (P : GMT20Parameters) (c0 t L : ℝ) {N : ℕ} (hN : 0 < N)
    (z : ℕ → ℂ) (r : ℕ → ℕ → LocalValues) (k n : ℕ) :
    let V q := rescaleEven (1+z k)⁻¹ (P.taylorModeHistoryOrder c0 t L N z r k q) +
      if q = 0 then (t : ℂ) • localQuartic c0 L else 0
    let W q := ExteriorAlgebra.map (splitModeGen (irDim c0 L)) (V q)
    let X := embedSplitModes (irDim c0 L)
      (siteLogTotalOrder (Matrix.diagonal (P.shellCovariance c0 L k (z k))) W n)
    taylorGridAverage c0 L N X = X := by
  intro V W X
  apply taylorGridAverage_eq_of_invariant c0 L hN X
  intro a
  apply modeOrder_invariant_of_modeInput c0 L a _ V n
  intro q
  simp only [V, map_add, taylorModeTranslate_rescaleEven, P.taylorModeHistoryOrder_translate]
  split_ifs <;> simp only [map_smul, taylorModeTranslate_localQuartic, map_zero]

/-- The mode restart can omit the grid average at each fixed order. -/
theorem taylorModeHistoryOrder_succ_unaveraged
    (P : GMT20Parameters) (c0 t L : ℝ) {N : ℕ} (hN : 0 < N)
    (z : ℕ → ℂ) (r : ℕ → ℕ → LocalValues) (k n : ℕ) :
    let W q := ExteriorAlgebra.map (splitModeGen (irDim c0 L))
      (rescaleEven (1+z k)⁻¹ (P.taylorModeHistoryOrder c0 t L N z r k q) +
        if q = 0 then (t : ℂ) • localQuartic c0 L else 0)
    let X := embedSplitModes (irDim c0 L)
      (siteLogTotalOrder (Matrix.diagonal (P.shellCovariance c0 L k (z k))) W (n+1))
    P.taylorModeHistoryOrder c0 t L N z r (k+1) n =
      projectPureLocalModes (lowShellModes c0 L (k+1))
        (X - algebraMap ℂ _ (scalarPart X) - localValuesPolynomial c0 L (r k n)) := by
  intro W X
  change projectPureLocalModes (lowShellModes c0 L (k+1))
    (taylorGridAverage c0 L N X - algebraMap ℂ _ (scalarPart (taylorGridAverage c0 L N X)) -
      localValuesPolynomial c0 L (r k n)) = _
  rw [P.taylorModeHistoryShellOrder_gridAverage_eq c0 t L hN z r k (n+1)]

/-- With identical prescribed coefficients the fixed-order recurrence
has the same value on every nonempty sampling grid. -/
theorem taylorModeHistoryOrder_gridSize_congr
    (P : GMT20Parameters) (c0 t L : ℝ) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (z : ℕ → ℂ) (r : ℕ → ℕ → LocalValues) (k n : ℕ) :
    P.taylorModeHistoryOrder c0 t L N z r k n = P.taylorModeHistoryOrder c0 t L M z r k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [P.taylorModeHistoryOrder_succ_unaveraged c0 t L hN z r k n,
      P.taylorModeHistoryOrder_succ_unaveraged c0 t L hM z r k n]
    simp only [ih]

/-- Untrimmed centered tests can be read directly from the unaveraged
mode shell. The earlier anchored subtractions are the only grid-dependent
data in the mode evaluation. -/
theorem taylorCorrectionFreeShellOrder_eq_unaveraged_modeHistoryOrder
    (P : GMT20Parameters) (c0 t : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (hsize : (2*Real.pi/c0)*(2 : ℝ)^k ≤ L)
    (hgrid : ∀ a ∈ irModes c0 L, 4*|a.1| < N ∧ 4*|a.2| < N)
    (i : LocalValuesComponent) (n : ℕ) :
    let z := P.pureLocalScalarRatio c0 t
    let f := (t : ℂ)*((L : ℂ)/N)^2
    let W j q := siteRescaleEven (1+z j)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f j q) +
      if q = 0 then f • taylorJetQuartic N else 0
    let C j := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L j (z j))
    let r j m := finiteLocalValues c0 L (taylorGridAverage c0 L N (taylorJetReadout c0 L N
      (taylorTrimLinearOrdered c0 L j taylorTrimLegLexRank true (siteLogTotalOrder (C j) (W j) (m+1)))))
    let V q := ExteriorAlgebra.map (splitModeGen (irDim c0 L))
      (rescaleEven (1+z k)⁻¹ (P.taylorModeHistoryOrder c0 t L N z r k q) +
        if q = 0 then (t : ℂ) • localQuartic c0 L else 0)
    P.taylorCorrectionFreeShellOrder c0 t L N k i n = i.get (finiteLocalValues c0 L
      (embedSplitModes (irDim c0 L)
        (siteLogTotalOrder (Matrix.diagonal (P.shellCovariance c0 L k (z k))) V (n+1)))) := by
  intro z f W C r V
  have h := P.taylorCorrectionFreeShellOrder_eq_modeHistoryOrder c0 t hc hL hN k hsize hgrid i n
  change P.taylorCorrectionFreeShellOrder c0 t L N k i n = i.get (finiteLocalValues c0 L
    (taylorGridAverage c0 L N (embedSplitModes (irDim c0 L)
      (siteLogTotalOrder (Matrix.diagonal (P.shellCovariance c0 L k (z k))) V (n+1))))) at h
  rw [P.taylorModeHistoryShellOrder_gridAverage_eq c0 t L hN z r k (n+1)] at h
  exact h

end TiltedIsing.Impl.Reference.GMT20Parameters
