-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularTopMask
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import all TiltedIsing.Impl.Reference.GMT20UVVertexComparison
import all TiltedIsing.Impl.Reference.C3AnnularFourierUnits

/-! # The two independent point labels in the canonical spatial vertices -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG TwoBlock GMT20Parameters

private theorem fourierMask_psi {n : ℕ} (keep : Fin n → Prop) [DecidablePred keep]
    (p : Bool) (i : Fin n) :
    ExteriorAlgebra.map (packet7C3FourierMask keep) (if p then psiW i else psiB i) =
      if keep i then (if p then psiW i else psiB i) else 0 := by
  let F := packet7C3FourierMask keep
  have hB : F (blackVector i) = if keep i then blackVector i else 0 := by
    unfold F packet7C3FourierMask
    rw [firstStepGaussianLinearGeneratorMap_black]
    by_cases hi : keep i <;> simp [hi, ite_smul]
  have hW : F (whiteVector i) = if keep i then whiteVector i else 0 := by
    unfold F packet7C3FourierMask
    rw [firstStepGaussianLinearGeneratorMap_white]
    by_cases hi : keep i <;> simp [hi, ite_smul]
  cases p
  · change ExteriorAlgebra.map F (ExteriorAlgebra.ι ℂ (blackVector i)) =
      if keep i then ExteriorAlgebra.ι ℂ (blackVector i) else 0
    rw [ExteriorAlgebra.map_apply_ι, hB]
    split_ifs <;> simp
  · change ExteriorAlgebra.map F (ExteriorAlgebra.ι ℂ (whiteVector i)) =
      if keep i then ExteriorAlgebra.ι ℂ (whiteVector i) else 0
    rw [ExteriorAlgebra.map_apply_ι, hW]
    split_ifs <;> simp

private theorem masked_positionProbe_eq_modeSum (T : ℝ) (hT : 0 < T)
    (top : NativeUVC3TopDilation) (M : ℕ) (w p : Bool) (y : ℝ × ℝ) :
    let R := ReferenceDensityRetainedMode T hT (M+1)
    let E := referenceDensityTorusFieldModeEquiv T hT (M+1)
    let keep i := nativeUVC3TopCutoff T top M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
    ExteriorAlgebra.map (packet7C3FourierMask keep)
        (∑ i, referenceUV_positionProbe T hT (M+1) w y i • (if p then psiW i else psiB i)) =
      ((T : ℂ)^2)⁻¹ • ∑ n : R,
        if nativeUVC3TopCutoff T top M n.val = 0 then 0 else
          Complex.exp (referenceDensityTorusRawFourierPhase T n.val y) •
            (if p then psiW (E (w,n)) else psiB (E (w,n))) := by
  classical
  intro R E keep
  simp only [map_sum, map_smul, fourierMask_psi]
  rw [← Equiv.sum_comp E, Fintype.sum_prod_type]
  simp only [referenceUV_positionProbe, referenceDensityTorusDecode, keep, E,
    Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single w]
  · rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : nativeUVC3TopCutoff T top M n.val = 0
    · simp [hn]
    · simp only [ite_eq_right hn, ite_eq_left hn, ite_true, smul_smul]
  · intro χ _ hχ
    simp only [hχ, ite_false, zero_smul, Finset.sum_const_zero]
  · simp

private theorem signed_bare_point_mode {m n : ℕ} (e : Fin m ↪ Fin n) (a : ℂ)
    (p : Bool) (i : Fin m) :
    ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e a)
      (gmt20NativeUVBareColourMap m (phi p i)) =
      (if p then a else -a) • (if p then psiW (e i) else psiB (e i)) := by
  rw [bareColourMap_phi]
  cases p
  · change ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e a) (ExteriorAlgebra.ι ℂ (blackVector i)) =
      (-a) • ExteriorAlgebra.ι ℂ (blackVector (e i))
    rw [ExteriorAlgebra.map_apply_ι, packet7C3SignedFieldEmbedding,
      firstStepGaussianLinearGeneratorMap_black]
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_smul]
  · change ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e a) (ExteriorAlgebra.ι ℂ (whiteVector i)) =
      a • ExteriorAlgebra.ι ℂ (whiteVector (e i))
    rw [ExteriorAlgebra.map_apply_ι, packet7C3SignedFieldEmbedding,
      firstStepGaussianLinearGeneratorMap_white]
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_smul]

/-- In the dilated period the actual point field is a canonical
position probe with the active-mode mask. The factor stated here follows
the individual generator colour and so can be used inside any labelled vertex. -/
theorem packet7C3_barePoint_eq_maskedProbe
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    (top : NativeUVC3TopDilation) (M : ℕ)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (p : Bool) (w : ℤˣ) (x : ℝ × ℝ) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let N : ℤ := (M : ℤ)+k+1
    let T := s*L
    let hT := mul_pos hs hL
    let b := gmt20NativeUVRadius N
    let m := irDim b L
    let y := s • P.chartTranspose x
    let E := referenceDensityTorusFieldModeEquiv T hT (M+1)
    let e := ((irEquiv b L).symm.toEmbedding.trans
      (packet7C3_uvMode_topEmbedding s L hs hL k hk M)).trans E.toEmbedding
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let keep i := nativeUVC3TopCutoff T top M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
    ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e a)
      (gmt20NativeUVBareColourMap m (packet7C3PointField G L N p w x)) =
      (((T : ℂ)^2 / (L : ℂ)^2) * (if p then a else -a)) •
        ExteriorAlgebra.map (packet7C3FourierMask keep)
          (∑ i, referenceUV_positionProbe T hT (M+1) (decide (w = 1))
            (if p then -y else y) i • (if p then psiW i else psiB i)) := by
  classical
  intro s P N T hT b m y E e a keep
  rw [masked_positionProbe_eq_modeSum T hT top M (decide (w = 1)) p (if p then -y else y)]
  let F := (ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e a)).comp (gmt20NativeUVBareColourMap m)
  let R := ReferenceDensityRetainedMode T hT (M+1)
  let f (n : R) := if nativeUVC3TopCutoff T top M n.val = 0 then 0 else
    Complex.exp (referenceDensityTorusRawFourierPhase T n.val (if p then -y else y)) •
      (if p then psiW (E (decide (w = 1), n)) else psiB (E (decide (w = 1), n)))
  let S := irModes b L
  let toR : S → R := fun n =>
    ⟨n.val, packet7C3_uvMode_mem_topCarrier s L hs hL k hk M n.val n.property⟩
  have he : Function.Injective toR := fun i j h => Subtype.ext (congrArg (fun z : R => z.val) h)
  have hsum : ∑ n : S, f (toR n) = ∑ n : R, f n := by
    have hn (n : R) (hn : n ∉ Finset.univ.image toR) : f n = 0 := by
      have htop0 : nativeUVC3TopCutoff T top M n.val = 0 := by
        by_contra h
        have hm : n.val ∈ S := packet7C3ActiveTopMode_mem_native G L hL N top M htop n.val h
        exact hn (Finset.mem_image.mpr ⟨⟨n.val, hm⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      simp only [f, htop0, ite_true]
    rw [← Finset.sum_image (f := f) (fun i _ j _ h => he h)]
    exact Finset.sum_subset (Finset.subset_univ _) (fun n _ hn' => hn n hn')
  have hfactor : ((T : ℂ)^2 / (L : ℂ)^2 * (if p then a else -a)) * ((T : ℂ)^2)⁻¹ =
      ((L : ℂ)^2)⁻¹ * (if p then a else -a) := by
    have hn : (T : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hT.ne')
    calc
      _ = ((T : ℂ)^2 * ((T : ℂ)^2)⁻¹) * (((L : ℂ)^2)⁻¹ * (if p then a else -a)) := by
        rw [div_eq_mul_inv]
        ring
      _ = _ := by rw [mul_inv_cancel₀ hn, one_mul]
  change F (packet7C3PointField G L N p w x) = _
  simp only [packet7C3PointField, map_smul, map_sum, smul_smul, hfactor]
  change _ = (((L : ℂ)^2)⁻¹ * (if p then a else -a)) • ∑ n : R, f n
  rw [← hsum, ← Finset.sum_coe_sort]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hn : n.val ∈ irModes (gmt20NativeUVRadius N) L := n.property
  have hm : (packet7C3Parameters G).uvCutoff L N n.val = nativeUVC3TopCutoff T top M n.val := htop _
  rw [packet7C3_uvCutoff_eq G L N, hm]
  by_cases hcut : nativeUVC3TopCutoff T top M n.val = 0
  · simp only [f, toR, hcut, ite_true, map_zero, smul_zero]
  · simp only [f, toR, hcut, ite_false, map_smul, phiMode, dite_eq_left hn, F, AlgHom.comp_apply]
    rw [signed_bare_point_mode, packet7C3_modePhase_dilate P s L hs hL n.val x p]
    have hh : e (irEquiv b L (⟨n.val, hn⟩, w)) = E (decide (w = 1), toR n) := by
      simp only [e, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply,
        packet7C3_uvMode_topEmbedding]
      rfl
    rw [hh]
    simp only [smul_smul]
    congr 1
    ring

private theorem positionProbe_white_mul_black {n : ℕ} (B W : Fin n → ℂ) :
    (∑ j, W j • psiW j) * (∑ i, B i • psiB i) =
      -((∑ i, B i • psiB i) * (∑ j, W j • psiW j)) := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [psiW_mul_psiB, mul_comm (W i), smul_neg]
  rfl

private theorem densityFactor (s L Δroot : ℝ) (hs : 0 < s) (hL : 0 < L) (hΔ : 0 < Δroot) :
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * Δroot) : ℂ)⁻¹
    (-(((T : ℂ)^2 / (L : ℂ)^2 * a) * ((T : ℂ)^2 / (L : ℂ)^2 * (-a)))) =
      (s : ℂ) / (Δroot : ℂ) := by
  intro T a
  have hT : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hs hL).ne'
  have h := packet7C3_density_modeFactor s L Δroot hs hL hΔ
  change -((((L : ℂ)^2)⁻¹)^2 * a * (-a)) =
    ((s : ℂ) / (Δroot : ℂ)) * (((T : ℂ)^2)⁻¹)^2 at h
  calc
    _ = ((T : ℂ)^2)^2 * (-((((L : ℂ)^2)⁻¹)^2 * a * (-a))) := by
      rw [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [h, ← mul_left_comm, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero 2 hT), one_pow, mul_one]

/-- Each point density carries the factor `s / √Δ` in the canonical
fields. The ordered product cancels the sign on the black generator. -/
theorem packet7C3_bareDensity_eq_maskedTorusDensity
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    (top : NativeUVC3TopDilation) (M : ℕ)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (w : ℤˣ) (x : ℝ × ℝ) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let N : ℤ := (M : ℤ)+k+1
    let T := s*L
    let hT := mul_pos hs hL
    let b := gmt20NativeUVRadius N
    let m := irDim b L
    let y := s • P.chartTranspose x
    let E := referenceDensityTorusFieldModeEquiv T hT (M+1)
    let e := ((irEquiv b L).symm.toEmbedding.trans
      (packet7C3_uvMode_topEmbedding s L hs hL k hk M)).trans E.toEmbedding
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let keep i := nativeUVC3TopCutoff T top M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
    ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e a) (gmt20NativeUVBareColourMap m
      (packet7C3PointField G L N true w x * packet7C3PointField G L N false w x)) =
      ((s : ℂ) / (P.sqrtDisc : ℂ)) • ExteriorAlgebra.map (packet7C3FourierMask keep)
        (referenceUV_densityOnTorus T hT (M+1) (decide (w = 1)) (referenceUV_toSquareTorus T y)) := by
  intro s P N T hT b m y E e a keep
  have hW := packet7C3_barePoint_eq_maskedProbe G L hL k hs hk top M htop true w x
  have hB := packet7C3_barePoint_eq_maskedProbe G L hL k hs hk top M htop false w x
  dsimp only at hW hB
  simp only [Bool.false_eq_true, ite_true, ite_false] at hW hB
  simp only [map_mul]
  rw [hW, hB, smul_mul_smul_comm, ← map_mul, positionProbe_white_mul_black,
    map_neg, smul_neg, ← neg_smul, densityFactor s L P.sqrtDisc hs hL P.sqrtDisc_pos,
    referenceUV_densityOnTorus_lift_eq_positionProbes]

end TiltedIsing.Impl.Reference
