-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedIntegratedRow
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Uniform pinned integral bound with one incoming position moment -/

public section

open Filter MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters

private theorem central_integral_norm_le
    {I : Type*} [Fintype I] (D : (I → ℝ × ℝ) → (I → ℝ × ℝ))
    (ν : Measure (I → ℝ × ℝ))
    (hD : MeasurePreserving D ν (Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))))
    (Q : Set (I → ℝ × ℝ)) (hQ : MeasurableSet Q) (F : (I → ℝ × ℝ) → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ y ∈ Q, ‖F y‖ ≤ B * ∏ i, ((1 + ‖D y i‖)^3)⁻¹) :
    ‖∫ y in Q, F y ∂ν‖ ≤ B * ∏ _ : I, ∫ y : ℝ × ℝ, ((1 + ‖y‖)^3 : ℝ)⁻¹ := by
  let weight (x : ℝ × ℝ) := ((1 + ‖x‖)^3 : ℝ)⁻¹
  let W (y : I → ℝ × ℝ) := ∏ i, weight (y i)
  let μ := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
  have hWeight : Integrable weight := by
    have hi := integrable_one_add_norm (μ := (volume : Measure (ℝ × ℝ))) (r := 3)
      (by norm_num : (Module.finrank ℝ (ℝ × ℝ) : ℝ) < 3)
    refine hi.congr (Eventually.of_forall fun x => ?_)
    change (1 + ‖x‖) ^ (-(3 : ℝ)) = ((1 + ‖x‖)^3)⁻¹
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
  have hW : Integrable W μ := Integrable.fintype_prod (f := fun _ : I => weight) (fun _ => hWeight)
  have hM : Integrable (fun y => B * W (D y)) ν :=
    (hD.integrable_comp_of_integrable hW).const_mul B
  have hPos (y : I → ℝ × ℝ) : 0 ≤ B * W (D y) :=
    mul_nonneg hB (Finset.prod_nonneg fun _ _ => by dsimp only [weight]; positivity)
  have hWmap : Integrable W (ν.map D) := hD.map_eq.symm ▸ hW
  have hChange := integral_map hD.measurable.aemeasurable hWmap.aestronglyMeasurable
  rw [hD.map_eq] at hChange
  calc
    _ ≤ ∫ y in Q, ‖F y‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ y in Q, B * W (D y) ∂ν :=
      integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg (F y)) hM.restrict
        ((ae_restrict_iff' hQ).mpr (ae_of_all _ hF))
    _ ≤ ∫ y, B * W (D y) ∂ν := setIntegral_le_integral hM (ae_of_all _ hPos)
    _ = _ := by
      rw [integral_const_mul, ← hChange]
      exact congrArg (B * ·) (integral_fintype_prod_eq_prod (fun _ : I => weight))

private theorem integralBound_polynomial_product {I : Type*} [Fintype I]
    (a : I → ℝ) (ha : ∀ i, 0 < a i) (K : ℝ) :
    (∏ i, K/(a i)^4) * (∏ i, a i) = (∏ _ : I, K) * (∏ i, ((a i)^3)⁻¹) := by
  classical
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hi := (ha i).ne'
  field_simp

/-- The norm of the central-chart integral has one common line mass per
selected edge and one Gram factor per residual pair. The line mass is
chosen before the arity, occupied degrees, history and period. -/
theorem packet7C3OccupiedRow_integral_norm_le_of_geometricLineMass
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s)
    (j : ℕ) :
    let P := packet7C3Parameters G
    let Γ := P.sqrtDisc * (2 * (192*2/(Real.pi^2*P.sqrtDisc)/2^j))
    ∃ B ≥ 0, ∀ (z : ℂ), ‖z‖ ≤ 1/2 →
    ∀ {r m t : ℕ} (A : GaussianOccurrenceFamily (Fin (r+1)) (m+m+t))
      (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
      (root : Fin (r+1)) (χ ψ : Fin m → Bool),
    let S := H.1.val
    let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent J (wickSpanningTrees_isTree H.1.property).connected root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let ib := jetKernelOneStepHistoryBlackEmbedding H.2.val
    let iw := jetKernelOneStepHistoryWhiteEmbedding H.2.val
    let b (i : Fin m) := Fin.castAdd t (Fin.castAdd m i)
    let w (i : Fin m) := Fin.castAdd t (Fin.natAdd m i)
    ∀ v : Fin (m+m+t) → ℝ × ℝ,
    let offset (i : I) := v (b (ib (k i))) - v (w (iw (k i)))
    let fwd (i : I) : Bool := decide (A.blackVertex (ib (k i)) = i.val)
    let extend (a : I → ℝ × ℝ) (i : Fin (r+1)) := if hi : i ≠ root then a ⟨i, hi⟩ else 0
    let D (a : I → ℝ × ℝ) (i : I) := if fwd i then a i + (offset i - extend a (p i))
      else extend a (p i) + (offset i - a i)
    let Q (L : ℝ) := D ⁻¹' Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (s*L/2))
    let ν := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
    let x (a : I → ℝ × ℝ) (i : Fin m) := v (b i) + extend a (A.blackVertex i)
    let y (a : I → ℝ × ℝ) (i : Fin m) := v (w i) + extend a (A.whiteVertex i)
    let C (L : ℝ) a := packet7C3OccupiedProbeMatrix P s L j z χ ψ (x a) (y a)
    let F (M : Matrix (Fin m) (Fin m) ℂ) :=
      (A.wickSign * (contractionHistorySign H.2.val : ℂ)) *
        contractionCovarianceProduct M H.2.val *
        ∫ u in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S A.blackVertex A.whiteVertex M u H.2.val).det
    ∀ (L : ℝ), 0 < L → 2 ≤ s*L →
      ∀ (E : (I → ℝ × ℝ) → ℂ) (K : ℝ), 0 ≤ K →
        (∀ a ∈ Q L, ‖E a‖ ≤ K * ∏ i, (1 + ‖D a i‖)) →
        ‖∫ a in Q L, F (C L a) * E a ∂ν‖ ≤ Γ^(m-S.toList.length) * K * B^r := by
  classical
  intro P Γ
  obtain ⟨M,hM,hLines⟩ := packet7C3OccupiedTreeLines_norm_le_on_center G j 4
  let mass := ∫ y : ℝ × ℝ, ((1 + ‖y‖)^3 : ℝ)⁻¹
  have hMass : 0 ≤ mass := integral_nonneg fun _ => by positivity
  refine ⟨M*mass,mul_nonneg hM hMass,?_⟩
  intro z hz r m t A H root χ ψ S J I p k ib iw b w
  have hJ : J.Connected := (wickSpanningTrees_isTree H.1.property).connected
  have hRoot (i : Fin (r+1)) (hi : i ≠ root) : J.dist root root < J.dist i root := by
    rw [SimpleGraph.dist_self]
    exact hJ.pos_dist_of_ne hi
  have hΓ : 0 ≤ Γ := by
    have hp := P.sqrtDisc_pos
    dsimp only [Γ]
    positivity
  intro v offset fwd extend D Q ν x y C F L hL hTL E K hK hE
  let hNeg : (volume : Measure (ℝ × ℝ)).IsNegInvariant :=
    ⟨((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))).map_eq⟩
  have hDChart : MeasurePreserving D ν ν :=
    referencePlanar_measurePreserving_orientedTreeCoordinates
      (volume : Measure (ℝ × ℝ)) root 0 (fun i => J.dist i root) hRoot p
      (renormalizedAnchorParent_decreases J hJ root) offset fwd
  have hQ : MeasurableSet (Q L) :=
    (MeasurableSet.univ_pi fun _ => measurableSet_closedBall).preimage hDChart.measurable
  have hSign : ‖A.wickSign * (contractionHistorySign H.2.val : ℂ)‖ = 1 := by
    obtain ⟨ε, hε⟩ := A.wickSign_is_unit_sign
    rw [norm_mul, hε, firstTree_unitSign_norm, firstTree_unitSign_norm, mul_one]
  have hBound (a : I → ℝ × ℝ) (ha : a ∈ Q L) :
      ‖F (C L a) * E a‖ ≤ (Γ^(m-S.toList.length) * K * ∏ _ : I, M) *
        ∏ i, ((1 + ‖D a i‖)^3)⁻¹ := by
    have hCenter (i : I) : ‖D a i‖ ≤ s*L/2 := by
      have h := ha i (Set.mem_univ i)
      simpa only [Metric.mem_closedBall, dist_zero_right] using h
    have hExt (i : I) : extend a i.val = a i := dif_pos i.property
    have hD (i : I) :
        (if A.blackVertex (ib (k i)) = i.val then extend a i.val + (offset i - extend a (p i))
          else extend a (p i) + (offset i - extend a i.val)) = D a i := by
      simp only [D, fwd, decide_eq_true_eq, hExt]
    have hLine : ‖contractionCovarianceProduct (C L a) H.2.val‖ ≤
        ∏ i : I, M/(1+‖D a i‖)^4 := by
      have h := hLines s L hs hL hTL z hz A H root v χ ψ (extend a)
        (fun i => (congrArg norm (hD i)).le.trans (hCenter i))
      refine h.trans_eq ?_
      apply Finset.prod_congr rfl
      intro i _
      rw [← hD i]
    have hGram := packet7C3OccupiedResidualIntegral_le P s L hs hL j z hz χ ψ (x a) (y a)
      S A.blackVertex A.whiteVertex H.2.val
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, hSign, one_mul]
    calc
      _ ≤ ((∏ i : I, M/(1+‖D a i‖)^4) * Γ^(m-S.toList.length)) *
          (K * ∏ i, (1+‖D a i‖)) :=
        mul_le_mul (mul_le_mul hLine hGram (norm_nonneg _) (by positivity))
          (hE a ha) (norm_nonneg _) (by positivity)
      _ = (Γ^(m-S.toList.length) * K) *
          ((∏ i : I, M/(1+‖D a i‖)^4) * ∏ i, (1+‖D a i‖)) := by ring
      _ = _ := by
        rw [integralBound_polynomial_product (fun i => 1+‖D a i‖) (fun _ => by positivity) M]
        rw [← mul_assoc]
  have hBoundNonneg : 0 ≤ Γ^(m-S.toList.length) * K * ∏ _ : I, M :=
    mul_nonneg (mul_nonneg (pow_nonneg hΓ _) hK) (Finset.prod_nonneg fun _ _ => hM)
  refine (central_integral_norm_le D ν hDChart (Q L) hQ _ _ hBoundNonneg hBound).trans_eq ?_
  have hCard : Fintype.card I = r := by
    simp only [I, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq,
      Nat.add_sub_cancel]
  rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, hCard, mul_pow]
  ring

/-- At a fixed shell and history, the central integral has a bound linear
in the size of the slow test. The multiplier for that size is chosen before
the incoming positions, so it can be used when their measures vary. -/
theorem packet7C3OccupiedRow_integral_norm_le_of_slowFactor
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s)
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    {r m t : ℕ} (A : GaussianOccurrenceFamily (Fin (r+1)) (m+m+t))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin m → Bool) :
    let P := packet7C3Parameters G
    let S := H.1.val
    let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent J (wickSpanningTrees_isTree H.1.property).connected root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let ib := jetKernelOneStepHistoryBlackEmbedding H.2.val
    let iw := jetKernelOneStepHistoryWhiteEmbedding H.2.val
    let b (i : Fin m) := Fin.castAdd t (Fin.castAdd m i)
    let w (i : Fin m) := Fin.castAdd t (Fin.natAdd m i)
    ∃ B ≥ 0, ∀ v : Fin (m+m+t) → ℝ × ℝ,
    let offset (i : I) := v (b (ib (k i))) - v (w (iw (k i)))
    let fwd (i : I) : Bool := decide (A.blackVertex (ib (k i)) = i.val)
    let extend (a : I → ℝ × ℝ) (i : Fin (r+1)) := if hi : i ≠ root then a ⟨i, hi⟩ else 0
    let D (a : I → ℝ × ℝ) (i : I) := if fwd i then a i + (offset i - extend a (p i))
      else extend a (p i) + (offset i - a i)
    let Q (L : ℝ) := D ⁻¹' Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (s*L/2))
    let ν := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
    let x (a : I → ℝ × ℝ) (i : Fin m) := v (b i) + extend a (A.blackVertex i)
    let y (a : I → ℝ × ℝ) (i : Fin m) := v (w i) + extend a (A.whiteVertex i)
    let C (L : ℝ) a := packet7C3OccupiedProbeMatrix P s L j z χ ψ (x a) (y a)
    let F (M : Matrix (Fin m) (Fin m) ℂ) :=
      (A.wickSign * (contractionHistorySign H.2.val : ℂ)) *
        contractionCovarianceProduct M H.2.val *
        ∫ u in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S A.blackVertex A.whiteVertex M u H.2.val).det
    ∀ (L : ℝ), 0 < L → 2 ≤ s*L →
      ∀ (E : (I → ℝ × ℝ) → ℂ) (K : ℝ), 0 ≤ K →
        (∀ a ∈ Q L, ‖E a‖ ≤ K * ∏ i, (1 + ‖D a i‖)) →
        ‖∫ a in Q L, F (C L a) * E a ∂ν‖ ≤ B*K := by
  intro P S J I p k ib iw b w
  obtain ⟨B,hB,hRows⟩ := packet7C3OccupiedRow_integral_norm_le_of_geometricLineMass G s hs j
  let Γ := P.sqrtDisc * (2 * (192*2/(Real.pi^2*P.sqrtDisc)/2^j))
  have hΓ : 0 ≤ Γ := by
    have hp := P.sqrtDisc_pos
    dsimp only [Γ]
    positivity
  refine ⟨Γ^(m-S.toList.length)*B^r, by positivity, ?_⟩
  intro v offset fwd extend D Q ν x y C F L hL hSide E K hK hE
  exact (hRows z hz A H root χ ψ v L hL hSide E K hK hE).trans_eq (by ring)

end TiltedIsing.Impl.Reference
