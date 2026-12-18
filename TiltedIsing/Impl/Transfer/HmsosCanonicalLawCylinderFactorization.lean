-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawMomentExpansion
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic

/-! # Factorization of the two separated canonical cylinders -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge MeasureTheory Filter Topology
open scoped Classical

noncomputable section

private theorem mixed_exp_sum_derivative {I : Type*} [Fintype I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : I → ℂ) (L : I → E →L[ℂ] ℂ)
    (m : ℕ) (v : Fin m → E) :
    iteratedFDeriv ℂ m (fun x => ∑ i, c i * Complex.exp (L i x)) 0 v =
      ∑ i, c i * ∏ j : Fin m, L i (v j) := by
  have hExp (i : I) : ContDiffAt ℂ m (fun x => Complex.exp (L i x)) 0 :=
    (((L i).analyticAt 0).cexp').contDiffAt
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => contDiffAt_const.mul (hExp i)), sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change iteratedFDeriv ℂ m (c i • (fun x => Complex.exp (L i x))) 0 v = _
  rw [iteratedFDeriv_const_smul_apply (hExp i), smul_apply,
    hmsosIteratedFDeriv_exp_linear, smul_eq_mul]

private def atomSourceLinear (E : Finset CoefficientRgEdge) (B : Finset E) :
    CoefficientRgFiniteSource E →L[ℂ] ℂ :=
  ∑ e ∈ B, ContinuousLinearMap.proj e

private theorem derivative_product_mgf (ν : Measure PlaneHoneycombMatching)
    (E G : Finset CoefficientRgEdge) {l r : ℕ}
    (a : Fin l → CoefficientRgFiniteSource E) (b : Fin r → CoefficientRgFiniteSource G) :
    iteratedFDeriv ℂ (l + r)
        (fun x : CoefficientRgFiniteSource E × CoefficientRgFiniteSource G =>
          hmsosPlaneSourceMgf ν E x.1 * hmsosPlaneSourceMgf ν G x.2) 0
        (Fin.append (fun i => (a i, 0)) (fun j => (0, b j))) =
      (iteratedFDeriv ℂ l (hmsosPlaneSourceMgf ν E) 0 a) *
        (iteratedFDeriv ℂ r (hmsosPlaneSourceMgf ν G) 0 b) := by
  let c (B : Finset E) : ℂ := ν.real (hmsosSourceAtom E B)
  let d (B : Finset G) : ℂ := ν.real (hmsosSourceAtom G B)
  let L := atomSourceLinear E
  let R := atomSourceLinear G
  suffices ∀ S, hmsosPlaneSourceMgf ν S =
      fun A => ∑ P : Finset S, (ν.real (hmsosSourceAtom S P) : ℂ) *
        Complex.exp (atomSourceLinear S P A) by
    rw [this E, this G, mixed_exp_sum_derivative, mixed_exp_sum_derivative]
    let U := CoefficientRgFiniteSource E × CoefficientRgFiniteSource G
    let ℓ (P : Finset E × Finset G) : U →L[ℂ] ℂ :=
      (L P.1).comp (ContinuousLinearMap.fst ℂ _ _) +
        (R P.2).comp (ContinuousLinearMap.snd ℂ _ _)
    have he :
        (fun x : U =>
          (∑ P : Finset E, c P * Complex.exp (L P x.1)) *
            (∑ P : Finset G, d P * Complex.exp (R P x.2))) =
        fun x : U => ∑ P : Finset E × Finset G, (c P.1 * d P.2) * Complex.exp (ℓ P x) := by
      funext x
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
      change c P * Complex.exp (L P x.1) * (d Q * Complex.exp (R Q x.2)) =
        (c P * d Q) * Complex.exp (L P x.1 + R Q x.2)
      rw [Complex.exp_add]
      ring
    change iteratedFDeriv ℂ (l + r) _ 0
      (Fin.append (fun i => (a i, 0)) (fun j => (0, b j))) =
        (∑ P, c P * ∏ i, L P (a i)) * (∑ Q, d Q * ∏ j, R Q (b j))
    rw [he, mixed_exp_sum_derivative, Fintype.sum_prod_type, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, ℓ, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      map_zero, add_zero, zero_add]
    ring
  intro S
  funext A
  simp only [hmsosPlaneSourceMgf_apply, atomSourceLinear, sum_apply, ContinuousLinearMap.proj_apply]

private theorem derivative_bulk_precomp
    {E : Finset CoefficientRgEdge} (S : CoefficientRgFiniteSourceFunctional E) {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    (g : U →L[ℂ] CoefficientRgFiniteSource E) (n : ℕ) (v : Fin n → U) :
    iteratedFDeriv ℂ n (S.limit ∘ g) 0 v =
      iteratedFDeriv ℂ n S.limit 0 (fun i => g (v i)) := by
  let D := Metric.ball (0 : CoefficientRgFiniteSource E) S.radius
  have hD : IsOpen D := Metric.isOpen_ball
  have h0 : (0 : CoefficientRgFiniteSource E) ∈ D := Metric.mem_ball_self S.radius_pos
  have hf : ContDiffOn ℂ n S.limit D := by
    intro x hx
    exact (S.analytic x (by simpa [D, Metric.mem_ball, dist_zero_right] using hx)).contDiffAt.contDiffWithinAt
  have hpre := hD.preimage g.continuous
  have hx : g 0 ∈ D := by rw [map_zero]; exact h0
  have h := g.iteratedFDerivWithin_comp_right hf hD.uniqueDiffOn hpre.uniqueDiffOn
    hx (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hpre hx, iteratedFDerivWithin_of_isOpen _ hD hx, map_zero] at h
  exact congrFun (congrArg DFunLike.coe h) v

private def separatedCoefficient (B : HmsosCanonicalAnalyticBulkResponse)
    {l r m : ℕ} (e : Fin l → CoefficientRgEdge) (f : Fin r → CoefficientRgEdge)
    (u : Fin m → Fin (l + r)) : ℂ :=
  if (∃ i, (u i).val < l) ∧ (∃ j, l ≤ (u j).val) then 0
  else B.coefficient m (Fin.append e f ∘ u)

private theorem coefficient_tendsto_separated (B : HmsosCanonicalAnalyticBulkResponse)
    {l r m : ℕ} (e : Fin l → CoefficientRgEdge) (f : Fin r → CoefficientRgEdge)
    (u : Fin m → Fin (l + r)) :
    Tendsto (fun z : HexCoord => B.coefficient m (hmsosTranslatedPairTuple e f z ∘ u))
      cofinite (𝓝 (separatedCoefficient B e f u)) := by
  by_cases hL : ∃ i, (u i).val < l
  · by_cases hR : ∃ j, l ≤ (u j).val
    · rw [separatedCoefficient, ite_eq_left (And.intro hL hR)]
      obtain ⟨i, hi⟩ := hL
      obtain ⟨j, hj⟩ := hR
      exact hmsosBulkMixedBlock_tendsto_zero B e f u i j hi hj
    · have hEq (z : HexCoord) : hmsosTranslatedPairTuple e f z ∘ u = Fin.append e f ∘ u := by
        funext i
        have hi : (u i).val < l := lt_of_not_ge fun h => hR ⟨i, h⟩
        let k : Fin l := ⟨(u i).val, hi⟩
        have he : u i = Fin.castAdd r k := Fin.ext rfl
        change hmsosTranslatedPairTuple e f z (u i) = Fin.append e f (u i)
        rw [he, hmsosTranslatedPairTuple, Fin.append_left, Fin.append_left]
      simp only [separatedCoefficient, hR, and_false, ite_false, hEq]
      exact tendsto_const_nhds
  · have hEq (z : HexCoord) :
        hmsosTranslatedPairTuple e f z ∘ u =
          fun i => (((Fin.append e f ∘ u) i).1 + z, ((Fin.append e f ∘ u) i).2) := by
      funext i
      have hi : l ≤ (u i).val := le_of_not_gt fun h => hL ⟨i, h⟩
      let j : Fin r := ⟨(u i).val - l, by have := (u i).isLt; omega⟩
      have he : u i = Fin.natAdd l j := Fin.ext (by dsimp [j]; omega)
      simp only [Function.comp_apply, he, hmsosTranslatedPairTuple, Fin.append_right]
    simp only [separatedCoefficient, hL, false_and, ite_false, hEq, B.translation_covariant]
    exact tendsto_const_nhds

private theorem separated_partition_sum (ν : Measure PlaneHoneycombMatching) [IsProbabilityMeasure ν]
    (B : HmsosCanonicalAnalyticBulkResponse)
    (hmgf : ∀ E, hmsosPlaneSourceMgf ν E =ᶠ[𝓝 0]
      fun A => Complex.exp ((B.sourceFunctional E).limit A))
    {l r : ℕ} (e : Fin l → CoefficientRgEdge) (f : Fin r → CoefficientRgEdge) :
    (∑ p : OrderedFinpartition (l + r), ∏ j, separatedCoefficient B e f (p.emb j)) =
      (ν.real (hmsosEdgeBlockEvent e Finset.univ) : ℂ) *
        (ν.real (hmsosEdgeBlockEvent f Finset.univ) : ℂ) := by
  let E := Finset.univ.image e
  let G := Finset.univ.image f
  have he (i : Fin l) : e i ∈ E := Finset.mem_image_of_mem e (Finset.mem_univ i)
  have hf (i : Fin r) : f i ∈ G := Finset.mem_image_of_mem f (Finset.mem_univ i)
  let U := CoefficientRgFiniteSource E × CoefficientRgFiniteSource G
  let a (i : Fin l) : CoefficientRgFiniteSource E := Pi.single ⟨e i, he i⟩ 1
  let b (i : Fin r) : CoefficientRgFiniteSource G := Pi.single ⟨f i, hf i⟩ 1
  let v : Fin (l + r) → U := Fin.append (fun i => (a i, 0)) (fun j => (0, b j))
  let Sl := (B.sourceFunctional E).limit
  let Sr := (B.sourceFunctional G).limit
  let L : U →L[ℂ] CoefficientRgFiniteSource E := ContinuousLinearMap.fst ℂ _ _
  let R : U →L[ℂ] CoefficientRgFiniteSource G := ContinuousLinearMap.snd ℂ _ _
  let S : U → ℂ := Sl ∘ L + Sr ∘ R
  have hSl : AnalyticAt ℂ Sl 0 := (B.sourceFunctional E).analytic 0
    (by simpa using (B.sourceFunctional E).radius_pos)
  have hSr : AnalyticAt ℂ Sr 0 := (B.sourceFunctional G).analytic 0
    (by simpa using (B.sourceFunctional G).radius_pos)
  have hLeft : AnalyticAt ℂ (Sl ∘ L) 0 :=
    (show AnalyticAt ℂ Sl (L 0) by rw [map_zero]; exact hSl).comp (L.analyticAt 0)
  have hRight : AnalyticAt ℂ (Sr ∘ R) 0 :=
    (show AnalyticAt ℂ Sr (R 0) by rw [map_zero]; exact hSr).comp (R.analyticAt 0)
  have hS : AnalyticAt ℂ S 0 := hLeft.add hRight
  have hzero : S 0 = 0 := by
    simp [S, L, R, Sl, Sr, (B.sourceFunctional E).vanishes_at_zero,
      (B.sourceFunctional G).vanishes_at_zero]
  have hg : (fun x : U => hmsosPlaneSourceMgf ν E x.1 * hmsosPlaneSourceMgf ν G x.2) =ᶠ[𝓝 0]
      Complex.exp ∘ S := by
    have hL := (hmgf E).comp_tendsto ((L.continuous.tendsto 0).trans (by rw [map_zero]))
    have hR := (hmgf G).comp_tendsto ((R.continuous.tendsto 0).trans (by rw [map_zero]))
    filter_upwards [hL, hR] with x hx hy
    change hmsosPlaneSourceMgf ν E (L x) * hmsosPlaneSourceMgf ν G (R x) =
      Complex.exp (Sl (L x) + Sr (R x))
    simpa only [Function.comp_apply, Sl, Sr, Complex.exp_add] using congrArg₂ (· * ·) hx hy
  rw [← hmsosPlaneSourceMgf_iteratedFDeriv ν E e he, ← hmsosPlaneSourceMgf_iteratedFDeriv ν G f hf]
  change _ = iteratedFDeriv ℂ l (hmsosPlaneSourceMgf ν E) 0 a *
    iteratedFDeriv ℂ r (hmsosPlaneSourceMgf ν G) 0 b
  rw [← derivative_product_mgf, (hg.iteratedFDeriv ℂ (l + r)).eq_of_nhds,
    hmsosPartition_iteratedFDeriv_comp Complex.contDiff_exp.contDiffAt hS.contDiffAt]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hexp : iteratedDeriv p.length Complex.exp (S 0) = 1 := by
    rw [hzero]
    simpa only [one_mul, one_pow, Complex.exp_zero] using
      congrFun (iteratedDeriv_cexp_const_mul p.length 1) 0
  rw [hexp, one_mul]
  refine Finset.prod_congr rfl fun j _ => ?_
  let u := p.emb j
  let m := p.partSize j
  change separatedCoefficient B e f u = iteratedFDeriv ℂ m S 0 (v ∘ u)
  rw [show S = (Sl ∘ L) + (Sr ∘ R) from rfl,
    iteratedFDeriv_add_apply hLeft.contDiffAt hRight.contDiffAt, add_apply]
  rw [derivative_bulk_precomp (B.sourceFunctional E) L,
    derivative_bulk_precomp (B.sourceFunctional G) R]
  have hLmark (i : Fin m) (hi : (u i).val < l) :
      L (v (u i)) = a ⟨(u i).val, hi⟩ ∧ R (v (u i)) = 0 ∧
      (Fin.append e f ∘ u) i = e ⟨(u i).val, hi⟩ := by
    let k : Fin l := ⟨(u i).val, hi⟩
    have heq : u i = Fin.castAdd r k := Fin.ext rfl
    change L (v (u i)) = a k ∧ R (v (u i)) = 0 ∧ Fin.append e f (u i) = e k
    rw [heq]
    simp only [v, Fin.append_left]
    exact ⟨rfl, rfl, trivial⟩
  have hRmark (i : Fin m) (hi : l ≤ (u i).val) :
      let k : Fin r := ⟨(u i).val - l, by have := (u i).isLt; omega⟩
      L (v (u i)) = 0 ∧ R (v (u i)) = b k ∧ (Fin.append e f ∘ u) i = f k := by
    intro k
    have heq : u i = Fin.natAdd l k := Fin.ext (by dsimp [k]; omega)
    change L (v (u i)) = 0 ∧ R (v (u i)) = b k ∧ Fin.append e f (u i) = f k
    rw [heq]
    simp only [v, Fin.append_right]
    exact ⟨rfl, rfl, trivial⟩
  let i₀ : Fin m := ⟨0, p.partSize_pos j⟩
  by_cases hl : ∃ i, (u i).val < l
  · by_cases hr : ∃ i, l ≤ (u i).val
    · obtain ⟨i, hi⟩ := hl
      obtain ⟨k, hk⟩ := hr
      rw [separatedCoefficient, ite_eq_left (show (∃ i, (u i).val < l) ∧ (∃ j, l ≤ (u j).val) from
        ⟨⟨i, hi⟩, ⟨k, hk⟩⟩)]
      rw [(iteratedFDeriv ℂ m Sl 0).map_coord_zero k (hRmark k hk).1,
        (iteratedFDeriv ℂ m Sr 0).map_coord_zero i (hLmark i hi).2.1, add_zero]
    · have hall (i : Fin m) : (u i).val < l := lt_of_not_ge fun h => hr ⟨i, h⟩
      have hmem (i : Fin m) : (Fin.append e f ∘ u) i ∈ E :=
        (hLmark i (hall i)).2.2.symm ▸ he ⟨(u i).val, hall i⟩
      simp only [separatedCoefficient, hr, and_false, ite_false]
      rw [(iteratedFDeriv ℂ m Sr 0).map_coord_zero i₀ (hLmark i₀ (hall i₀)).2.1, add_zero,
        B.coefficient_is_source_derivative E m (p.partSize_pos j) _ hmem]
      congr 1
      funext i
      change Pi.single (⟨(Fin.append e f ∘ u) i, hmem i⟩ : E) (1 : ℂ) = L (v (u i))
      rw [(hLmark i (hall i)).1]
      exact congrArg (fun d : E => Pi.single d (1 : ℂ))
        (Subtype.ext (hLmark i (hall i)).2.2)
  · have hall (i : Fin m) : l ≤ (u i).val := le_of_not_gt fun h => hl ⟨i, h⟩
    let k (i : Fin m) : Fin r := ⟨(u i).val - l, by
      have := (u i).isLt
      have := hall i
      omega⟩
    have hmem (i : Fin m) : (Fin.append e f ∘ u) i ∈ G :=
      (hRmark i (hall i)).2.2.symm ▸ hf (k i)
    simp only [separatedCoefficient, hl, false_and, ite_false]
    rw [(iteratedFDeriv ℂ m Sl 0).map_coord_zero i₀ (hRmark i₀ (hall i₀)).1, zero_add,
      B.coefficient_is_source_derivative G m (p.partSize_pos j) _ hmem]
    congr 1
    funext i
    change Pi.single (⟨(Fin.append e f ∘ u) i, hmem i⟩ : G) (1 : ℂ) = R (v (u i))
    rw [(hRmark i (hall i)).2.1]
    exact congrArg (fun d : G => Pi.single d (1 : ℂ))
      (Subtype.ext (hRmark i (hall i)).2.2)

/-- Mixed bulk coefficients decay across two separated orientation
cylinders. The remaining partition terms are the mixed derivative of
the product of the two marginal generating functions (§5.5.1 [`sec:bulk-sources`]). -/
theorem hmsosCanonicalEdgeEvents_mixing
    (ν : Measure PlaneHoneycombMatching) [IsProbabilityMeasure ν]
    (B : HmsosCanonicalAnalyticBulkResponse)
    (hmgf : ∀ E, hmsosPlaneSourceMgf ν E =ᶠ[𝓝 0]
      fun A => Complex.exp ((B.sourceFunctional E).limit A))
    {l r : ℕ} (e : Fin l → CoefficientRgEdge) (f : Fin r → CoefficientRgEdge) :
    Tendsto (fun z : HexCoord => ν.real (hmsosEdgeBlockEvent (hmsosTranslatedPairTuple e f z) Finset.univ))
      cofinite (𝓝 (ν.real (hmsosEdgeBlockEvent e Finset.univ) *
        ν.real (hmsosEdgeBlockEvent f Finset.univ))) := by
  have ht : Tendsto (fun z : HexCoord => ∑ p : OrderedFinpartition (l + r), ∏ j,
      B.coefficient (p.partSize j) (hmsosTranslatedPairTuple e f z ∘ p.emb j)) cofinite
      (𝓝 (∑ p : OrderedFinpartition (l + r), ∏ j, separatedCoefficient B e f (p.emb j))) :=
    tendsto_finsetSum _ fun p _ => tendsto_finsetProd _ fun j _ =>
      coefficient_tendsto_separated B e f (p.emb j)
  simp_rw [← hmsosEdgeMoment_eq_bulkPartitionSum ν B hmgf] at ht
  rw [separated_partition_sum ν B hmgf] at ht
  simpa only [Function.comp_def, Complex.ofReal_re, ← Complex.ofReal_mul] using
    (Complex.continuous_re.tendsto _).comp ht

end
end TiltedIsing.Impl.Transfer

end
