-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePlacedHistoryDilation
import TiltedIsing.Impl.Reference.LabelledPretrim
import TiltedIsing.Impl.Reference.PlaneWickTerm
import Mathlib.Tactic

/-! # Dyadic alignment of a signed plane history in engineering units -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- In engineering units the two adjacent plane shells give the same
signed pretrim history at a common ratio. The outgoing factor cancels
the displacement Jacobian and covariance dilation against the factors
of the incoming words. -/
theorem nativePositionPlacedHistoryRow_half_engineering_atRatio
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (hsrc : ∑ i, src i = m)
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (hz : ‖z‖ < 1) :
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let X := Fin H.1.val.toList.length → ℝ × ℝ
    let E : Y ≃ᵐ Y := MeasurableEquiv.piCongrRight fun _ =>
      (Homeomorph.smulOfNeZero (1/2 : ℝ) (by norm_num)).toMeasurableEquiv
    let G (k : ℕ) : NativePositionShellGeometry := {
      covariance := nativeSquarePlanarPlacementCovarianceAtRatio D z k
      translations := fun _ => volume
      reanchor := referenceUV_reanchor
      phase := fun _ _ => 1 }
    let placed (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
    let pos (p : Y × X) (l : Σ i, Fin (f i)) := placed p l.1 (.inl l.2)
    let d (i : Fin q) := dirs (pick (.inl i)).1 (pick (.inl i)).2
    let e (i : Fin q) := dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2
    let density (k : ℕ) (p : Y × X) := nativePositionHistoryDensity A
      ((G k).covariance χ ψ (fun i => pos p (pick (.inl i)))
        (fun i => pos p (pick (.inr (.inl i)))) d e) H.1.val H.2.val
    let c := (1/2 : ℂ)^(q + (∑ i, ((d i).count 0 + (d i).count 1)) +
      ∑ i, ((e i).count 0 + (e i).count 1))
    let μ := referenceUV_coefficientProduct U
    let weight (n k : ℕ) : ℝ := (Real.sqrt (1/2))^n * (1/2 : ℝ)^k / (1/2 : ℝ)^2
    let W (i : Fin (r+1)) := weight (f i) (ordinaryJetOrder (dirs i) + src i)
    let outWeight := weight t (ordinaryJetOrder (fun (i : Fin t) =>
      dirs (pick (Sum.inr (Sum.inr i))).1 (pick (Sum.inr (Sum.inr i))).2) + m)
    Measurable (density (j+1)) → Measurable (density j) →
    Integrable (fun p => factor * density (j+1) p) (μ.variation.prod volume) →
    Integrable (fun p => (factor*c) * density j p) ((μ.map E).variation.prod volume) →
    outWeight • (nativePositionPlacedHistoryRow (G (j+1)) A pick H root χ ψ dirs
      keepSource anchor U factor).map (fun x => (1/2 : ℝ) • x) =
      nativePositionPlacedHistoryRow (G j) A pick H root χ ψ dirs keepSource anchor
        (fun i => W i • (U i).map (fun x => (1/2 : ℝ) • x)) factor := by
  intro Y X E G placed pos d e density c μ weight W outWeight hDN hDO hIN hIO
  let U' (i : Fin (r+1)) := (U i).map (fun x => (1/2 : ℝ) • x)
  let row (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
      (a : ℂ) := nativePositionPlacedHistoryRow (G j) A pick H root χ ψ dirs keepSource anchor V a
  have h := nativePositionPlacedHistoryRow_half_atRatio A pick H root χ ψ dirs keepSource anchor
    U factor D z j hz hDN hDO hIN hIO
  change (nativePositionPlacedHistoryRow (G (j+1)) A pick H root χ ψ dirs
    keepSource anchor U factor).map (fun x => (1/2 : ℝ) • x) = _ at h
  rw [h]
  let b : ℝ := (1/2 : ℝ) ^ (q + ordinaryJetOrder d + ordinaryJetOrder e)
  have hc : c = (b : ℂ) := by
    simp only [b, c, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one,
      ordinaryJetOrder]
    simp only [list_count_fin_two]
    norm_num
  have hb : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hProd : referenceUV_coefficientProduct U' = μ.map E := by
    change _ = (referenceUV_coefficientProduct U).map (fun (x : Y) i => (1/2 : ℝ) • x i)
    simpa only [U', one_smul, Finset.prod_const_one] using referenceUV_coefficientProduct_scaled_maps U
      (fun _ x => (1/2 : ℝ) • x) (fun _ => by fun_prop) (fun _ => 1)
  let (i : Fin (r+1)) : IsFiniteMeasure (U' i).variation := by
    let e := (Homeomorph.smulOfNeZero (1/2 : ℝ) (by norm_num : (1/2 : ℝ) ≠ 0) :
      ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ≃ₜ _).toMeasurableEquiv
    change IsFiniteMeasure ((U i).map e).variation
    rw [e.measurableEmbedding.variation_map]
    infer_instance
  have hInt : Integrable (fun p => factor * density j p)
      ((referenceUV_coefficientProduct U').variation.prod volume) := by
    rw [hProd]
    convert hIO.const_mul c⁻¹ using 1
    ext p
    rw [hc]
    field_simp
  let retained (p : Y × X) : (Fin t ⊕ Fin m) → ℝ × ℝ :=
    Sum.elim (fun i => pos p (pick (.inr (.inr i))))
      (fun i => placed p (keepSource i).1 (.inr (keepSource i).2))
  have hKeep : Measurable (fun p => referenceUV_reanchor anchor (retained p)) := by
    apply (referenceUV_reanchor_measurable anchor).comp
    apply Measurable.of_eval
    intro i
    have hp : Measurable placed := nativePositionHistoryPlacement_measurable A pick H root
    cases i with
    | inl i =>
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hp)
    | inr i =>
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hp)
  have hScaled : row (fun i => W i • U' i) factor = (∏ i, W i) • row U' factor := by
    simpa only [row, nativePositionPlacedHistoryRow, nativePositionConnectedHistoryRow, G,
      one_mul] using pinnedHistoryPushforward_real_smul_blocks U' volume
      (fun p => factor * density j p) (measurable_const.mul hDO) hInt
      (fun p => referenceUV_reanchor anchor (retained p)) hKeep W
  have hLen : H.1.val.toList.length = r := by
    have ht := wickSpanningTrees_card H.1.property
    simp only [Fintype.card_fin] at ht
    simpa using Nat.add_right_cancel ht
  have hFields : ∑ i, f i = t + 2*q := by
    have ht := Fintype.card_congr pick
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma] at ht
    omega
  have hOrd :
      ∑ i, (ordinaryJetOrder (dirs i) + src i) =
        (ordinaryJetOrder (fun i : Fin t => dirs (pick (Sum.inr (Sum.inr i))).1
          (pick (Sum.inr (Sum.inr i))).2) + m) + (ordinaryJetOrder d + ordinaryJetOrder e) := by
    rw [Finset.sum_add_distrib, hsrc, ordinaryJetOrder_eq_retained_add_contracted pick dirs]
    change ordinaryJetOrder d + (ordinaryJetOrder e + _) + m = _
    omega
  have hWeight : outWeight * (4 : ℝ)^r * b = ∏ i, W i := by
    unfold W weight
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hFields, hOrd]
    dsimp only [outWeight, weight, b]
    rw [pow_add (Real.sqrt _), pow_mul (Real.sqrt _), Real.sq_sqrt (by norm_num),
      pow_succ ((1/2 : ℝ)^2)]
    simp only [pow_add]
    rw [show ((1/2 : ℝ)^2)^r = ((4 : ℝ)^r)⁻¹ by
      rw [← inv_pow]; norm_num]
    field_simp <;> ring
  change outWeight • ((4 : ℝ)^H.1.val.toList.length • row U' (factor*c)) =
    row (fun i => W i • U' i) factor
  rw [hScaled]
  have hRow : row U' (factor*c) = b • row U' factor := by
    unfold row
    rw [nativePositionPlacedHistoryRow_factor (G j) A pick H root χ ψ dirs keepSource anchor U' (factor*c),
      nativePositionPlacedHistoryRow_factor (G j) A pick H root χ ψ dirs keepSource anchor U' factor,
      hc, mul_comm factor, mul_smul]
    exact algebraMap_smul ℂ b _
  rw [hRow, hLen, smul_smul, smul_smul, ← hWeight]

end TiltedIsing.Impl.Reference.Packet7R1
