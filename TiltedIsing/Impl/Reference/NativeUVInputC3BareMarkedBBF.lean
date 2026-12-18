-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BareMarkedVariation
public import TiltedIsing.Impl.Reference.NativeUVInputC3PartialTopBBF
import all TiltedIsing.Impl.Reference.NativeUVInputC3RestoredCoefficient
import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea
import Mathlib.Tactic

/-! # BBF line and Gram bound on the bare partial-top history -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem topHistoryIntegral_le {b m : ℕ} [Nonempty (Fin b)]
    {I : Fin b → Type*} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {J : Type*} [Fintype J]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (M : ℕ)
    (κ : ℝ) (hκ : 0 ≤ κ) (root : Fin b)
    (S : Finset (ForestPair (Fin b))) (hS : S ∈ wickSpanningTrees)
    (B W : Fin m → Σ i, I i) (χ ψ : Fin m → Bool)
    (H : JetKernelOneStepCompatibleHistories S.toList (fun j => (B j).1) (fun j => (W j).1))
    (keep : J → Σ i, I i)
    (μ : ∀ i, Measure (I i → ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)] (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TopShellEdgeMass L hL top M ω κ z ∂volume) ≤ η) :
    let G := ReferenceUVSquareTorus L
    let R (p : (Fin b → G) × (∀ i, I i → ℝ × ℝ)) i :=
      referenceUV_restoreLift L (p.1 i,p.2 i)
    let C p := nativeUVC3TopOccurrenceCovariance L hL top M M χ ψ
      (fun k => R p (B k).1 (B k).2) (fun k => R p (W k).1 (W k).2)
    (∫⁻ p, referenceUV_torusSteinerWeight L κ (fun j => R p (keep j).1 (keep j).2) *
        ‖contractionCovarianceProduct (C p) H.val‖ₑ
      ∂(Measure.pi fun _ : Fin b => (volume : Measure G)).prod (Measure.pi μ)) ≤
      (∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i) *
        ((volume : Measure G) Set.univ * η^(b-1)) := by
  obtain ⟨n,rfl⟩ : ∃ n, b = n+1 := ⟨b-1, by have := (Nonempty.some inferInstance : Fin b).isLt; omega⟩
  have hcard : S.toList.length = n := by simpa using wickSpanningTrees_card hS
  apply (nativeUVC3TopShellHistory_integral_le L hL top M κ hκ root S hS B W χ ψ H keep μ).trans
  refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
  refine (Finset.prod_le_prod fun _ _ => hη _).trans_eq ?_
  simp [hcard]

private theorem bareWeightedHaar_finite {r q : ℕ} (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (i : Fin (r+q)) (a : ReferenceUVBareFinVertexSites r q i) :
    IsFiniteMeasure ((nativeUVC3BareVertexPinnedHaar L i a).withDensity
      (fun x => ‖referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1)
        ((finSumFinEquiv (m := r) (n := q)).symm i) x‖ₑ)) := by
  classical
  let pin := nativeUVC3BareVertexPinnedHaar L i a
  have hp : IsFiniteMeasure pin := by
    unfold pin nativeUVC3BareVertexPinnedHaar
    have finiteSite (k : ReferenceUVBareFinVertexSites r q i) :
        IsFiniteMeasure (if k = a then Measure.dirac (0 : ℝ × ℝ)
          else volume.restrict (Metric.closedBall 0 (L/2))) := by
      split_ifs
      · infer_instance
      · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
    infer_instance
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hb (k : Fin r ⊕ Fin q) (x : referenceUV_bareVertexSites k → ℝ × ℝ) :
      ‖referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1) k x‖ ≤ max B 1 := by
    cases k with
    | inl k => exact (hB _ (Set.mem_univ _)).trans (le_max_left _ _)
    | inr k => simp [referenceUV_bareSpatialVertexWeight, le_max_right B (1 : ℝ)]
  apply isFiniteMeasure_withDensity
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (max B 1) * pin Set.univ)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ?_
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (max B 1)) fun x => ?_).trans_eq
    (lintegral_const _)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hb _ x)

private theorem bareMarkedDensity_enorm_le
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (top : NativeUVC3TopDilation) (M : ℕ)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) (x : ReferenceUVBarePositions r q) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    let C := nativeUVC3TopOccurrenceCovariance L hL top M M A.blackChirality A.whiteChirality
      (A.blackPosition x) (A.whitePosition x)
    ‖nativeUVC3TopBareMarkedDensity L hL v χ s j top M M S H x‖ₑ ≤
      ‖contractionCovarianceProduct C H‖ₑ *
        ENNReal.ofReal ((1700 * (2 : ℝ)^M)^(A.contractedPairs-S.toList.length)) := by
  intro A C
  have hW : (monomialBasis A.probeSize).coord A.monomial
      (ExteriorAlgebra.ιMulti ℂ A.retainedSlots (A.retainedProbes x)) = 1 :=
    coord_selectedBlackWedge L v χ s j x
  have hwick : ‖A.occurrences.wickSign‖ = 1 := by
    obtain ⟨ε,hε⟩ := A.occurrences.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  have hH := firstTree_unitSign_norm (contractionHistorySign H)
  have hC : C = Matrix.of (fun i k => if A.blackChirality i = A.whiteChirality k then
      -nativeUVC3TopShellKernel L hL top M (A.blackChirality i)
        (A.blackPosition x i - A.whitePosition x k) else 0) := by
    ext i k
    simp only [C, nativeUVC3TopOccurrenceCovariance, Matrix.of_apply,
      nativeUVC3TopSpatialBand_top_eq_shell]
  have hres := nativeUVC3TopShellResidualIntegral_le L hL hL₁ top M
    A.blackChirality A.whiteChirality (A.blackPosition x) (A.whitePosition x)
    S A.occurrences.blackVertex A.occurrences.whiteVertex H
  rw [← hC] at hres
  change ‖referenceUV_markedDensity A.occurrences id id (A.retainedProbes x) C A.monomial S H‖ₑ ≤ _
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul,
    hW, mul_one, ← ofReal_norm, norm_mul, hwick, hH, one_mul]
  rw [ENNReal.ofReal_mul (norm_nonneg _)]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hres)

private theorem weightedIntegral_le_of_area
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (weight mark line : X → ℝ≥0∞) (area W η Γ result : ℝ≥0∞)
    (ha : area ≠ 0) (ha' : area ≠ ⊤)
    (hmark : area * result ≤ ∫⁻ x, weight x * mark x ∂μ)
    (hline : (∫⁻ x, weight x * line x ∂μ) ≤ W * (area * η))
    (hm : Measurable (fun x => weight x * line x))
    (hdom : ∀ x, mark x ≤ line x * Γ) :
    result ≤ W * η * Γ := by
  have hd : (∫⁻ x, weight x * mark x ∂μ) ≤ (∫⁻ x, weight x * line x ∂μ) * Γ := by
    rw [← lintegral_mul_const _ hm]
    exact lintegral_mono fun x => (mul_le_mul' le_rfl (hdom x)).trans_eq (mul_assoc _ _ _).symm
  have h := mul_le_mul' (le_refl area⁻¹) (hmark.trans (hd.trans (mul_le_mul' hline le_rfl)))
  rwa [← mul_assoc area⁻¹ area, ENNReal.inv_mul_cancel ha ha', one_mul,
    show area⁻¹ * (W * (area * η) * Γ) = (area⁻¹ * area) * (W * η * Γ) by ac_rfl,
    ENNReal.inv_mul_cancel ha ha', one_mul] at h

private theorem topHistoryNorm_measurable {X V : Type*} [MeasurableSpace X] [Fintype V]
    [LinearOrder V] {m : ℕ} (L : ℝ) (hL : 0 < L) (top : NativeUVC3TopDilation) (M : ℕ)
    (χ ψ : Fin m → Bool) (B W : X → Fin m → ℝ × ℝ)
    (hB : ∀ i, Measurable (fun x => B x i)) (hW : ∀ i, Measurable (fun x => W x i))
    (S : Finset (ForestPair V)) (H : ContractionHistory m S.toList.length) :
    Measurable (fun x => ‖contractionCovarianceProduct
      (nativeUVC3TopOccurrenceCovariance L hL top M M χ ψ (B x) (W x)) H‖ₑ) := by
  have hC (i l : Fin m) : Measurable (fun x =>
      nativeUVC3TopOccurrenceCovariance L hL top M M χ ψ (B x) (W x) i l) := by
    simp only [nativeUVC3TopOccurrenceCovariance, Matrix.of_apply]
    split
    · exact ((nativeUVC3TopSpatialBand_continuous L hL top M M (χ i)).measurable.comp
        ((hB i).sub (hW l))).neg
    · exact measurable_const
  simp_rw [jetKernelOneStep_history_covariance_prod]
  exact (Finset.measurable_prod _ (fun _ _ => hC _ _)).enorm

/-- The pinned signed contribution of one original partial-top BBF
history pays a Haar line per selected tree edge and one Gram factor per
residual pair. The input integrals are over the original bare vertices,
with two internal density sites for a quartic and one for a source. -/
theorem nativeUVC3TopBareMarked_variation_le
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (top : NativeUVC3TopDilation) (M : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (hH : H ∈ compatibleContractionHistories S.toList
      (referenceUV_bareSelectedCoefficient L v χ s j).occurrences.blackVertex
      (referenceUV_bareSelectedCoefficient L v χ s j).occurrences.whiteVertex)
    (a : ∀ i : Fin (r+q), ReferenceUVBareFinVertexSites r q i) (κ : ℝ) (hκ : 0 ≤ κ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TopShellEdgeMass L hL top M ω κ z ∂volume) ≤ η) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    let D := nativeUVC3TopBareMarkedDensity L hL v χ s j top M M S H
    let ν := (A.measure.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
      (referenceUV_reanchor j ∘ A.positions)
    let μ (i : Fin (r+q)) := (nativeUVC3BareVertexPinnedHaar L i (a i)).withDensity
      (fun x => ‖referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1)
        ((finSumFinEquiv (m := r) (n := q)).symm i) x‖ₑ)
    (∫⁻ y, referenceUV_torusSteinerWeight L κ y ∂ν.variation) ≤
      (∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i) *
        η^(r+q-1) * ENNReal.ofReal ((1700 * (2 : ℝ)^M)^(A.contractedPairs-S.toList.length)) := by
  classical
  intro A D ν μ
  let I := ReferenceUVBareFinVertexSites r q
  let G := ReferenceUVSquareTorus L
  let area := (volume : Measure G) Set.univ
  let e := nativeUVC3BareFinVertexSiteEquiv r q
  let X := (Fin (r+q) → G) × (∀ i, I i → ℝ × ℝ)
  let R (p : X) i :=
    referenceUV_restoreLift L (p.1 i,p.2 i)
  let x (p : X) k := R p (e.symm k).1 (e.symm k).2
  let u := referenceUV_bareOutputSites s
  let keep := e.symm ∘ u
  let role := referenceUV_bareRole s.val
  let k := firstTreeRoleCount role .fastBlack
  let E := firstTreeBalancedRoleEnum role (Finset.mem_filter.mp s.property).2.1
  let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm ∘ E
  let b := fun l : Fin k => slot (Fin.castAdd _ (Fin.castAdd k l))
  let w := fun l : Fin k => slot (Fin.castAdd _ (Fin.natAdd k l))
  let B := e.symm ∘ referenceUV_bareSite ∘ b
  let W := e.symm ∘ referenceUV_bareSite ∘ w
  have hB : A.occurrences.blackVertex = fun l => (B l).1 := by
    funext l
    exact (nativeUVC3BareFinVertexSiteEquiv_symm_bareSite_vertex (b l)).symm
  have hW : A.occurrences.whiteVertex = fun l => (W l).1 := by
    funext l
    exact (nativeUVC3BareFinVertexSiteEquiv_symm_bareSite_vertex (w l)).symm
  have hH' : H ∈ compatibleContractionHistories S.toList (fun l => (B l).1) (fun l => (W l).1) := by
    rwa [← hB, ← hW]
  let H' : JetKernelOneStepCompatibleHistories S.toList (fun l => (B l).1) (fun l => (W l).1) :=
    ⟨H,hH'⟩
  let vertexNonempty (i : Fin (r+q)) : Nonempty (I i) := ⟨a i⟩
  let vertexFinite (i : Fin (r+q)) : IsFiniteMeasure (μ i) := bareWeightedHaar_finite L v hv i (a i)
  let m := (Measure.pi fun _ : Fin (r+q) => (volume : Measure G)).prod (Measure.pi μ)
  let T := referenceUV_torusSteinerWeight (I := Fin f ⊕ Fin q) L κ
  let Γ := ENNReal.ofReal ((1700 * (2 : ℝ)^M)^(A.contractedPairs-S.toList.length))
  let C y := nativeUVC3TopOccurrenceCovariance L hL top M M A.blackChirality A.whiteChirality
    (A.blackPosition y) (A.whitePosition y)
  have hkeep (p : X) : (fun l => R p (keep l).1 (keep l).2) = x p ∘ u := rfl
  have hcov (p : X) : nativeUVC3TopOccurrenceCovariance L hL top M M
      A.blackChirality A.whiteChirality (fun l => R p (B l).1 (B l).2)
        (fun l => R p (W l).1 (W l).2) = C (x p) := rfl
  have hline : (∫⁻ p, T (x p ∘ u) * ‖contractionCovarianceProduct (C (x p)) H‖ₑ ∂m) ≤
      (∏ i, ∫⁻ y, referenceUV_torusSteinerWeight L κ y ∂μ i) * (area * η^(r+q-1)) := by
    refine le_trans ?_ (topHistoryIntegral_le L hL top M κ hκ (keep j).1 S hS B W
      A.blackChirality A.whiteChirality H' keep μ η hη)
    refine (lintegral_congr fun p => ?_).le
    exact congrArg₂ (· * ·) (congrArg T (hkeep p).symm)
      (congrArg (fun cov => ‖contractionCovarianceProduct cov H‖ₑ) (hcov p).symm)
  have hp (i : Fin (r+q)) : Measurable (fun p : (Fin (r+q) → G) × (∀ i, I i → ℝ × ℝ) => R p i) :=
    (referenceUV_restoreLift_measurable L).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hx : Measurable x := Measurable.of_eval fun l =>
    (measurable_pi_apply (e.symm l).2).comp (hp (e.symm l).1)
  let retainedNonempty : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  have hT : Measurable (fun p => T (x p ∘ u)) :=
    (referenceUV_torusSteinerWeight_measurable L κ).comp
      (Measurable.of_eval fun l => (measurable_pi_apply (u l)).comp hx)
  have hbpos (i : Fin A.contractedPairs) :
      Measurable (fun y : ReferenceUVBarePositions r q => A.blackPosition y i) :=
    measurable_pi_apply (referenceUV_bareSite (b i))
  have hwpos (i : Fin A.contractedPairs) :
      Measurable (fun y : ReferenceUVBarePositions r q => A.whitePosition y i) :=
    measurable_pi_apply (referenceUV_bareSite (w i))
  have hprod : Measurable (fun p => T (x p ∘ u) *
      ‖contractionCovarianceProduct (C (x p)) H‖ₑ) :=
    hT.mul ((topHistoryNorm_measurable L hL top M A.blackChirality A.whiteChirality
      A.blackPosition A.whitePosition hbpos hwpos S H).comp hx)
  have hb := nativeUVC3TopBareMarked_haarArea_mul_variation_le L hL v hv χ s j top M S hS H a κ
  change area * (∫⁻ y, T y ∂ν.variation) ≤ ∫⁻ p, T (x p ∘ u) * ‖D (x p)‖ₑ ∂m at hb
  have harea : area = ENNReal.ofReal (L^2) := referenceUV_squareTorus_haarArea L hL
  have hne : area ≠ 0 := by rw [harea]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hfin : area ≠ ⊤ := harea ▸ ENNReal.ofReal_ne_top
  exact weightedIntegral_le_of_area m _ _ _ area _ _ Γ _ hne hfin hb hline hprod
    (fun p => bareMarkedDensity_enorm_le L hL hL₁ v χ s j top M S H (x p))

end TiltedIsing.Impl.Reference
