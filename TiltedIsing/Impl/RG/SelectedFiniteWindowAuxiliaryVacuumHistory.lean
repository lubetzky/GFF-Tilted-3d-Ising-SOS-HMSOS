-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredOccupied
import all TiltedIsing.Impl.Reference.SelectedCenteredOccupied
import all TiltedIsing.Impl.Reference.SelectedCenteredRestoredHaar
import all TiltedIsing.Impl.RG.SelectedMovingRatioWickEntry
import TiltedIsing.Impl.RG.SelectedMovingRatioResidual
import TiltedIsing.Impl.RG.SelectedMovingRatioTorusLine
import Mathlib.Tactic

/-! # Haar bounds for auxiliary vacuum histories -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A fully contracted auxiliary word pays the area once. Its tree and
residual factors are bounded at the same prescribed incoming ratio. -/
theorem selectedAuxiliaryVacuumHistory_integral_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ)
        {L : ℝ}, 0 < L → ∀ (j : ℕ),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let t := c/2
        let T := t*L
        let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        let r := ((2 : ℝ)^j)⁻¹
        ‖z‖ ≤ 1/2 → 1 ≤ r * L →
        ∀ [Fact (0 < T)] {n m : ℕ} {f : Fin (n+1) → ℕ}
          (root : Fin (n+1)) (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
          (u v : Fin m → Σ i, Fin (f i)) (χ ψ : Fin m → Bool)
          (H : JetKernelOneStepCompatibleHistories S.toList (fun k => (u k).1) (fun k => (v k).1))
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
        let C (y : X) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun h k => ∑ l,
          packet7C3RetainedPositionProbe c L T a (χ h,true) (y (u h).1 (.inl (u h).2))
            (phiIdx l false) *
          Q.shellCovariance c L j z l *
          packet7C3RetainedPositionProbe c L T a (ψ k,false) (y (v k).1 (.inl (v k).2))
            (phiIdx l true)
        let σ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
        ∀ (F : X → ℂ) (A : ℝ≥0∞), (∀ y, ‖F y‖ₑ ≤ A) →
          ‖∫ᵛ y, F y * ((∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix S (fun k => (u k).1) (fun k => (v k).1) (C y) p H.val).det) *
              contractionCovarianceProduct (C y) H.val)
            ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ₑ ≤
            (A * ENNReal.ofReal (((384/Real.pi^2)*r)^(m-n)) * ∏ k, (U k).variation Set.univ) *
              ((volume : Measure (ReferenceUVSquareTorus T)) Set.univ * ENNReal.ofReal ((B/r)^n)) := by
  classical
  obtain ⟨B, κ, hB, hκ, Hline⟩ := selectedOrdinaryLabelledPlacement_torusDomination_atRatio P
  refine ⟨B, hB, ?_⟩
  intro i z L hL j D Q c t T a r hz hLarge _ n m f root S hS u v χ ψ H U _ X C σ F A hF
  have ht : 0 < t := by dsimp only [t]; exact half_pos (packet7Radius_pos D)
  have hr : 0 < r := by dsimp only [r]; positivity
  let V := {k : Fin (n+1) // k ≠ root}
  let tree := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) S
  let htree : tree.Connected := (wickSpanningTrees_isTree hS).connected
  let p := renormalizedAnchorParent tree htree root
  let e := jetKernelOneStepParentLineIndex S hS root
  let left (k : V) := jetKernelOneStepHistoryBlackEmbedding H.val (e k)
  let right (k : V) := jetKernelOneStepHistoryWhiteEmbedding H.val (e k)
  let ch (β : Bool) : ℤˣ := if β then 1 else -1
  let M (β : Bool) := Q.shellMultiplier c j z (ch β)
  let K (β : Bool) (y : ℝ × ℝ) :=
    -(Q.sqrtDisc : ℂ) / (t : ℂ) * torusProbeKernel c L (M β) (t⁻¹ • y)
  have hK (β : Bool) : Continuous (K β) :=
    continuous_const.mul ((continuous_torusProbeKernel c L (M β)).comp (continuous_const_smul _))
  have hCell (β : Bool) (y : ℝ × ℝ) :
      ‖K β (referenceUV_squareCellLift T (referenceUV_toSquareTorus T y))‖ = ‖K β y‖ := by
    simp only [K, norm_mul]
    have hc : 2*t = c := by dsimp only [t]; ring
    exact congrArg (‖-(Q.sqrtDisc : ℂ) / (t : ℂ)‖ * ·) (by
      simpa only [hc] using nativeCenteredRestoredSample_norm_cellLift ht hL (M β) y)
  have hMass (β : Bool) :
      (∫⁻ y : ReferenceUVSquareTorus T, ‖K β (referenceUV_squareCellLift T y)‖ₑ) ≤
        ENNReal.ofReal (B/r) := by
    obtain ⟨G, hG, _, hMass, hDom⟩ := Hline i j 0 (by omega)
    rw [(referenceUV_squareCellLift_preserving T).lintegral_comp (hK β).measurable.enorm]
    have hMass₀ := hMass 0 le_rfl hκ.le
    simp only [pow_zero, mul_one] at hMass₀
    refine le_trans ?_ hMass₀
    refine (setLIntegral_mono' measurableSet_closedBall fun y hy => ?_).trans
      (lintegral_mono' Measure.restrict_le_self le_rfl)
    have hDom' := hDom hLarge z hz (fun _ : Fin 1 => β) (fun _ => β)
      (fun _ => 0) (fun _ => y) (fun _ => []) (fun _ => []) 0 0 (by simp)
      (by simpa only [sub_zero] using hy)
    have hEntry := nativeOrdinaryOccurrenceJet_contract_atRatio D z hL j β β 0 y [] []
    simp only [List.length_nil, List.map_nil, nativeOrdinaryOccurrenceJet_nil, sub_zero] at hEntry hDom'
    simp only [nativeOrdinaryJetMultiplier, List.prod_nil, List.map_nil, one_mul, mul_one,
      ite_true] at hEntry
    have hle : ‖K β y‖ ≤ G y :=
      (congrArg norm hEntry).ge.trans hDom'
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal hle).trans
      (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr (by
        simp only [referenceUV_steinerEdgeWeight, mul_zero, zero_mul, Real.exp_zero, mul_one]
        exact one_le_pow₀ (by linarith [show 0 ≤ dist (r • y) 0 from dist_nonneg]))))
  have hNeg (β : Bool) :
      (∫⁻ y : ReferenceUVSquareTorus T, ‖K β (-referenceUV_squareCellLift T y)‖ₑ) ≤
        ENNReal.ofReal (B/r) := by
    have he (y : ReferenceUVSquareTorus T) :
        ‖K β (-referenceUV_squareCellLift T y)‖ₑ =
          ‖K β (referenceUV_squareCellLift T (-y))‖ₑ := by
      have hq (z : ℝ × ℝ) : referenceUV_toSquareTorus T (-z) = -referenceUV_toSquareTorus T z :=
        Prod.ext (AddCircle.coe_neg T) (AddCircle.coe_neg T)
      rw [← ofReal_norm, ← ofReal_norm, ← hCell β (-referenceUV_squareCellLift T y),
        hq, referenceUV_squareCellLift_quotient]
    simp_rw [he]
    have hinv : MeasurePreserving Neg.neg (volume : Measure (ReferenceUVSquareTorus T)) volume :=
      (Measure.measurePreserving_neg (volume : Measure (AddCircle T))).prod
        (Measure.measurePreserving_neg (volume : Measure (AddCircle T)))
    have hm : Measurable (fun y : ReferenceUVSquareTorus T =>
        ‖K β (referenceUV_squareCellLift T y)‖ₑ) :=
      (hK β).measurable.enorm.comp (referenceUV_squareCellLift_measurable T)
    exact (hinv.lintegral_comp hm).le.trans (hMass β)
  let R (y : X) := ∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    (wickResidualMatrix S (fun k => (u k).1) (fun k => (v k).1) (C y) p H.val).det
  have hlength : S.toList.length = n := by
    have h := wickSpanningTrees_card hS
    simp only [Fintype.card_fin] at h
    simpa only [Finset.length_toList] using (show S.card = n by omega)
  have hR (y : X) : ‖R y‖ₑ ≤ ENNReal.ofReal (((384/Real.pi^2)*r)^(m-n)) := by
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have hBound (p : S → ℝ) :
        ‖(wickResidualMatrix S (fun k => (u k).1) (fun k => (v k).1) (C y) p H.val).det‖ ≤
          ((384/Real.pi^2)*r)^(m-n) := by
      simpa only [C, List.map_nil, nativeOrdinaryOccurrenceJet_nil, List.length_nil,
        Finset.sum_const_zero, add_zero, pow_zero, mul_one, hlength] using
        norm_selectedTorusWickResidualDet_le_atRatio D z j hL hz χ ψ
          (fun k => y (u k).1 (.inl (u k).2)) (fun k => y (v k).1 (.inl (v k).2))
          (fun _ => []) (fun _ => []) S (fun k => (u k).1) (fun k => (v k).1) p H.val
    let I := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I, Real.volume_Icc_pi]⟩
    simpa [R, I, Real.volume_Icc_pi, Measure.real] using
      (norm_integral_le_of_norm_le_const (μ := volume.restrict I) (Filter.Eventually.of_forall hBound))
  let ul (y : X) (k : Fin m) := y (u k).1 (.inl (u k).2)
  let vl (y : X) (k : Fin m) := y (v k).1 (.inl (v k).2)
  have hentry (y : X) (h k : Fin m) :
      C y h k = if χ h = ψ k then K (χ h) (vl y k-ul y h) else 0 :=
    by
      have he := nativeOrdinaryOccurrenceJet_contract_atRatio D z hL j (χ h) (ψ k)
        (ul y h) (vl y k) [] []
      simpa only [C, nativeOrdinaryOccurrenceJet_nil, nativeOrdinaryJetMultiplier,
        List.prod_nil, List.map_nil, one_mul, mul_one, K, M, ch, ul, vl,
        Matrix.of_apply] using he
  have hslot (k : V) : ∃ (l : Fin (f (p k))) (q : Fin (f k.val)) (flip : Bool),
      ∀ y : X, ‖C y (left k) (right k)‖ₑ ≤
        ‖K (χ (left k)) (if flip then -(y k.val (.inl q)-y (p k) (.inl l))
          else y k.val (.inl q)-y (p k) (.inl l))‖ₑ := by
    have he : s((u (left k)).1, (v (right k)).1) = s(k.val, p k) :=
      jetKernelOneStep_parent_line_endpoints S hS root _ _ H k
    have hb (y : X) : ‖C y (left k) (right k)‖ₑ ≤
        ‖K (χ (left k)) (vl y (right k)-ul y (left k))‖ₑ := by
      rw [hentry]
      split <;> simp
    rcases Sym2.eq_iff.mp he with ⟨hblack,hwhite⟩ | ⟨hblack,hwhite⟩
    · refine ⟨hwhite ▸ (v (right k)).2, hblack ▸ (u (left k)).2, true, fun y => (hb y).trans_eq ?_⟩
      unfold ul vl
      generalize u (left k) = u₀ at hblack ⊢
      generalize v (right k) = v₀ at hwhite ⊢
      obtain ⟨u', ku⟩ := u₀
      obtain ⟨v', kv⟩ := v₀
      dsimp only at hblack hwhite
      subst u' v'
      simp only [↓reduceIte, neg_sub]
    · refine ⟨hblack ▸ (u (left k)).2, hwhite ▸ (v (right k)).2, false, fun y => (hb y).trans_eq ?_⟩
      unfold ul vl
      generalize u (left k) = u₀ at hblack ⊢
      generalize v (right k) = v₀ at hwhite ⊢
      obtain ⟨u', ku⟩ := u₀
      obtain ⟨v', kv⟩ := v₀
      dsimp only at hblack hwhite
      subst u' v'
      rfl
  choose l q flip hslot using hslot
  let J (k : V) (y : ℝ × ℝ) := K (χ (left k)) (if flip k then -y else y)
  have hJ (k : V) : Continuous (J k) := by
    unfold J
    split <;> first | exact (hK _).comp continuous_neg | exact hK _
  have hJcell (k : V) (y : ℝ × ℝ) :
      ‖J k (referenceUV_squareCellLift T (referenceUV_toSquareTorus T y))‖ = ‖J k y‖ := by
    unfold J
    split_ifs
    · have hq (z : ℝ × ℝ) : referenceUV_toSquareTorus T (-z) = -referenceUV_toSquareTorus T z :=
        Prod.ext (AddCircle.coe_neg T) (AddCircle.coe_neg T)
      rw [← hCell (χ (left k)) (-referenceUV_squareCellLift T (referenceUV_toSquareTorus T y)),
        ← hCell (χ (left k)) (-y), hq, hq, referenceUV_squareCellLift_quotient]
    · exact hCell _ _
  have hJmass (k : V) :
      (∫⁻ y : ReferenceUVSquareTorus T, ‖J k (referenceUV_squareCellLift T y)‖ₑ) ≤
        ENNReal.ofReal (B/r) := by
    unfold J
    by_cases hk : flip k
    · simpa only [if_pos hk] using hNeg (χ (left k))
    · simpa only [if_neg hk] using hMass (χ (left k))
  have hLines (y : X) : ‖contractionCovarianceProduct (C y) H.val‖ₑ ≤
      ∏ k : V, ‖J k (y k.val (.inl (q k)) - y (p k) (.inl (l k)))‖ₑ := by
    rw [jetKernelOneStep_history_covariance_prod, ← ofReal_norm, norm_prod,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    rw [← Equiv.prod_comp e (fun k : Fin S.toList.length =>
      ENNReal.ofReal ‖C y (jetKernelOneStepHistoryBlackEmbedding H.val k)
        (jetKernelOneStepHistoryWhiteEmbedding H.val k)‖)]
    exact Finset.prod_le_prod fun k _ => by simpa only [left,right,ofReal_norm,J] using hslot k y
  have hRank (k : Fin (n+1)) (hk : k ≠ root) : tree.dist root root < tree.dist k root := by
    rw [SimpleGraph.dist_self]
    exact htree.pos_dist_of_ne hk
  have h := restoredTree_integral_le T root (fun k => tree.dist k root) hRank
    p (renormalizedAnchorParent_decreases tree htree root) l q J hJ hJcell U
    (fun y => F y * (R y * contractionCovarianceProduct (C y) H.val))
    (A * ENNReal.ofReal (((384/Real.pi^2)*r)^(m-n))) (fun y => by
      simp only [enorm_mul, mul_assoc]
      exact mul_le_mul' (hF y) (mul_le_mul' (hR y) (hLines y)))
  refine h.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))
  calc
    _ ≤ ∏ _ : V, ENNReal.ofReal (B/r) := Finset.prod_le_prod fun k _ => hJmass k
    _ = ENNReal.ofReal ((B/r)^n) := by
      have hv : Fintype.card V = n := by
        calc
          _ = Fintype.card (Fin S.toList.length) := Fintype.card_congr e
          _ = n := by simp [hlength]
      rw [Finset.prod_const, Finset.card_univ, hv, ENNReal.ofReal_pow (by positivity)]

end TiltedIsing.Impl.Reference.Packet7R1
