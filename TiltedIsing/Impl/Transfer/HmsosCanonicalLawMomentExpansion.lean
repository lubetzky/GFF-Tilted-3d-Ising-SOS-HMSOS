-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawBulkResponse
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic

/-! # Mixed blocks in the canonical cylinder moment expansion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge MeasureTheory Filter Topology

noncomputable section

/-- The moments of the cofinal law are sums of products of the actual bulk
responses, one factor for each block of labelled occurrences (§5.5.1 [`sec:bulk-sources`]). -/
theorem hmsosEdgeMoment_eq_bulkPartitionSum
    (ν : Measure PlaneHoneycombMatching) [IsProbabilityMeasure ν]
    (B : HmsosCanonicalAnalyticBulkResponse)
    (hmgf : ∀ E, hmsosPlaneSourceMgf ν E =ᶠ[𝓝 0]
      fun A => Complex.exp ((B.sourceFunctional E).limit A))
    {n : ℕ} (e : Fin n → CoefficientRgEdge) :
    (ν.real (hmsosEdgeBlockEvent e Finset.univ) : ℂ) =
      ∑ p : OrderedFinpartition n,
        ∏ j : Fin p.length, B.coefficient (p.partSize j) (e ∘ p.emb j) := by
  classical
  let E := Finset.univ.image e
  have he (i : Fin n) : e i ∈ E := Finset.mem_image_of_mem e (Finset.mem_univ i)
  let S := (B.sourceFunctional E).limit
  have hzero : S 0 = 0 := (B.sourceFunctional E).vanishes_at_zero
  have hS : ContDiffAt ℂ n S 0 :=
    ((B.sourceFunctional E).analytic 0
      (by simpa using (B.sourceFunctional E).radius_pos)).contDiffAt
  rw [← hmsosPlaneSourceMgf_iteratedFDeriv ν E e he,
    ((hmgf E).iteratedFDeriv ℂ n).eq_of_nhds]
  change iteratedFDeriv ℂ n (Complex.exp ∘ S) 0
    (fun i => Pi.single ⟨e i, he i⟩ (1 : ℂ)) = _
  rw [hmsosPartition_iteratedFDeriv_comp Complex.contDiff_exp.contDiffAt hS]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hexp : iteratedDeriv p.length Complex.exp (0 : ℂ) = 1 := by
    simpa only [one_mul, one_pow, Complex.exp_zero] using
      congrFun (iteratedDeriv_cexp_const_mul p.length 1) 0
  rw [hzero, hexp, one_mul]
  apply Finset.prod_congr rfl
  intro j _
  exact (B.coefficient_is_source_derivative E (p.partSize j) (p.partSize_pos j)
    (e ∘ p.emb j) (fun i => he (p.emb j i))).symm

/-- Append the first edge tuple to the spatial translate of the second. -/
@[expose] def hmsosTranslatedPairTuple {l r : ℕ} (e : Fin l → CoefficientRgEdge)
    (f : Fin r → CoefficientRgEdge) (z : HexCoord) : Fin (l + r) → CoefficientRgEdge :=
  Fin.append e (fun i => ((f i).1 + z, (f i).2))

private theorem latticeDistance_tendsto_cofinite :
    Tendsto (fun z : HexCoord => Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2))
      cofinite atTop := by
  have hclosed : IsClosedEmbedding (fun z : ℤ × ℤ => ((z.1 : ℝ), (z.2 : ℝ))) :=
    Int.isClosedEmbedding_coe_real.prodMap Int.isClosedEmbedding_coe_real
  apply tendsto_atTop_mono (fun z => ?_) (tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding hclosed)
  change max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤ Real.sqrt _
  exact max_le (Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg (z.2 : ℝ)]))
    (Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg (z.1 : ℝ)]))

private theorem diameter_ge_distance {m : ℕ} (e : Fin m → CoefficientRgEdge) (i j : Fin m) :
    Real.sqrt ((((e i).1.1 - (e j).1.1 : ℤ) : ℝ) ^ 2 +
      (((e i).1.2 - (e j).1.2 : ℤ) : ℝ) ^ 2) ≤ coefficientRgEdgeTupleDiameter e := by
  have hm : m ≠ 0 := Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt)
  rw [coefficientRgEdgeTupleDiameter, dite_eq_right hm]
  exact Finset.le_sup' (f := fun ij : Fin m × Fin m =>
    Real.sqrt ((((e ij.1).1.1 - (e ij.2).1.1 : ℤ) : ℝ) ^ 2 +
      (((e ij.1).1.2 - (e ij.2).1.2 : ℤ) : ℝ) ^ 2)) (Finset.mem_univ (i, j))

/-- A block containing observations from both windows tends to zero
under translation of the second window (§5.5.1 [`sec:bulk-sources`]). Its diameter
dominates the distance of one cross-window pair. -/
theorem hmsosBulkMixedBlock_tendsto_zero (B : HmsosCanonicalAnalyticBulkResponse)
    {l r m : ℕ} (e : Fin l → CoefficientRgEdge) (f : Fin r → CoefficientRgEdge)
    (u : Fin m → Fin (l + r)) (i j : Fin m)
    (hi : (u i).val < l) (hj : l ≤ (u j).val) :
    Tendsto (fun z : HexCoord => B.coefficient m (hmsosTranslatedPairTuple e f z ∘ u))
      cofinite (𝓝 0) := by
  let a : Fin l := ⟨(u i).val, hi⟩
  let b : Fin r := ⟨(u j).val - l, by have := (u j).isLt; omega⟩
  have hai : u i = Fin.castAdd r a := Fin.ext rfl
  have hbj : u j = Fin.natAdd l b := Fin.ext (by dsimp [b]; omega)
  have hij : i ≠ j := fun h => by
    rw [h] at hi
    omega
  have hm : 2 ≤ m := by
    have := i.isLt
    have := j.isLt
    have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
    omega
  let d (z : HexCoord) := (e a).1 - ((f b).1 + z)
  have hd : Function.Injective d := by
    intro x y h
    exact add_left_cancel (sub_right_injective h)
  have htD : Tendsto (fun z => coefficientRgEdgeTupleDiameter (hmsosTranslatedPairTuple e f z ∘ u))
      cofinite atTop := by
    apply tendsto_atTop_mono (fun z => ?_) (latticeDistance_tendsto_cofinite.comp hd.tendsto_cofinite)
    change Real.sqrt ((((e a).1.1 - ((f b).1 + z).1 : ℤ) : ℝ) ^ 2 +
      (((e a).1.2 - ((f b).1 + z).2 : ℤ) : ℝ) ^ 2) ≤ _
    simpa only [Function.comp_apply, hai, hbj, hmsosTranslatedPairTuple, Fin.append_left,
      Fin.append_right] using
      diameter_ge_distance (hmsosTranslatedPairTuple e f z ∘ u) i j
  have htD' : Tendsto (fun z => 1 + B.s₀ *
      coefficientRgEdgeTupleDiameter (hmsosTranslatedPairTuple e f z ∘ u)) cofinite atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_const_mul_atTop_of_pos B.s₀_pos).mpr htD)
  have hrate := (tendsto_rpow_neg_atTop (by norm_num : 0 < (3 / 4 : ℝ))).comp htD'
  have hu := hrate.const_mul ((Nat.factorial m : ℝ) * B.C ^ m)
  rw [mul_zero] at hu
  apply tendsto_zero_iff_norm_tendsto_zero.2
  exact squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _)
    (Eventually.of_forall fun z => B.response_decay m hm _) hu

end
end TiltedIsing.Impl.Transfer

end
