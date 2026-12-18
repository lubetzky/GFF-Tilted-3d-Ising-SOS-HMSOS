-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticHistories
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.SelectedCenteredRestoredHaar
import TiltedIsing.Impl.Reference.SelectedCenteredRestoredGram
import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea
import Mathlib.Tactic

/-! # The occupied first-shell kinetic estimate on the selected chart -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The outgoing kinetic stencil on a compatible history of the first
ordinary shell is controlled by the selected line and residual Gram
budgets, with one spatial moment of the retained pair. The probe
cancels the free restored Haar area. -/
theorem selectedOrdinaryKineticHistory_integral_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ B κ₀ : ℝ, 1 ≤ Γ ∧ 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) {L : ℝ}, 0 < L →
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let t := c/2
        let T := t*L
        let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        ‖nativeStepRatio D g 0‖ ≤ 1/2 → ‖adaptedMode L (0,0)‖ ≤ c →
        (∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)), n ∈ irModes c L) →
        ∀ [Fact (0 < T)] {n m : ℕ} {f : Fin (n+1) → ℕ} (hf : ∀ i, 0 < f i)
          (root : Fin (n+1)) (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
          (u v : Fin m → Σ i, Fin (f i)) (χ ψ : Fin m → Bool)
          (H : JetKernelOneStepCompatibleHistories S.toList (fun k => (u k).1) (fun k => (v k).1))
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation] (keep : Fin 2 → Σ i, Fin (f i))
          (β : Fin 2 → Bool × Bool) (η : ℝ), 0 ≤ η → η ≤ κ₀ →
        let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
        let C (y : X) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun h k => ∑ l,
          packet7C3RetainedPositionProbe c L T a (χ h,true) (y (u h).1 (.inl (u h).2))
            (phiIdx l false) *
          nativeReceivingCovariance D g L 0 l *
          packet7C3RetainedPositionProbe c L T a (ψ k,false) (y (v k).1 (.inl (v k).2))
            (phiIdx l true)
        let F (y : X) := nativeKineticTestTwo c L
          (ExteriorAlgebra.ιMulti ℂ 2 (fun k =>
            packet7C3RetainedPositionProbe c L T a (β k) (y (keep k).1 (.inl (keep k).2))))
        let σ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
        ‖∫ᵛ y, F y * ((∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S (fun k => (u k).1) (fun k => (v k).1) (C y) p H.val).det) *
            contractionCovarianceProduct (C y) H.val)
          ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ₑ ≤
          ((ENNReal.ofReal Q.sqrtDisc * ENNReal.ofReal (Γ^(m-n))) *
            ∏ k, ∫⁻ x, referenceUV_torusSteinerWeight T η x ∂(U k).variation) *
              ENNReal.ofReal (B^n) := by
  classical
  obtain ⟨Γ₀, hΓ₀, hGram⟩ := selectedCenteredRestoredResidualIntegral_le P
  obtain ⟨B, κ, κ₀, hB, hκ, hκ₀, hHaar⟩ := selectedCenteredRestoredLine_haarMass_le P
  refine ⟨max 1 Γ₀, B, κ₀, le_max_left _ _, hB, hκ₀, ?_⟩
  intro i g L hL D Q c t T a hz hp hMode _ n m f hf root S hS u v χ ψ H U _ keep β η hη hηκ X C F σ
  have ht : 0 < t := by dsimp only [t]; exact half_pos (packet7Radius_pos D)
  let V := {k : Fin (n+1) // k ≠ root}
  let tree := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) S
  let htree : tree.Connected := (wickSpanningTrees_isTree hS).connected
  let p := renormalizedAnchorParent tree htree root
  let e := jetKernelOneStepParentLineIndex S hS root
  let left (k : V) := jetKernelOneStepHistoryBlackEmbedding H.val (e k)
  let right (k : V) := jetKernelOneStepHistoryWhiteEmbedding H.val (e k)
  let ch (β : Bool) : ℤˣ := if β then 1 else -1
  let M (β : Bool) (q : ℝ × ℝ) :=
    Q.shellMultiplier c 0 (nativeStepRatio D g 0) (ch β) q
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
  let edgeWeight (y : ReferenceUVSquareTorus T) := ENNReal.ofReal (referenceUV_steinerEdgeWeight η 0 y)
  have hEdge (y : ReferenceUVSquareTorus T) :
      referenceUV_steinerEdgeWeight η (referenceUV_squareCellLift T y) 0 =
        referenceUV_steinerEdgeWeight η (0 : ReferenceUVSquareTorus T) y := by
    unfold referenceUV_steinerEdgeWeight
    rw [dist_zero_right, dist_zero_left, referenceUV_squareCellLift_norm T (mul_pos ht hL)]
  have hMass (β : Bool) :
      (∫⁻ y : ReferenceUVSquareTorus T,
        edgeWeight y * ‖K β (referenceUV_squareCellLift T y)‖ₑ) ≤ ENNReal.ofReal B := by
    have h := hHaar i g 1 (ch β) hL 0 0 0 η hη hηκ hz (by simpa using hp) (by simp)
    simp only [pow_zero, inv_one, one_smul, div_one, zero_mul, add_zero] at h
    change (∫⁻ y : ReferenceUVSquareTorus T, ENNReal.ofReal
      (referenceUV_steinerEdgeWeight η (referenceUV_squareCellLift T y) 0) *
        ‖K β (referenceUV_squareCellLift T y)‖ₑ) ≤ ENNReal.ofReal B at h
    simpa only [edgeWeight, hEdge] using h
  have hNeg (β : Bool) :
      (∫⁻ y : ReferenceUVSquareTorus T,
        edgeWeight y * ‖K β (-referenceUV_squareCellLift T y)‖ₑ) ≤ ENNReal.ofReal B := by
    have he (y : ReferenceUVSquareTorus T) :
        ‖K β (-referenceUV_squareCellLift T y)‖ =
          ‖K β (referenceUV_squareCellLift T (-y))‖ := by
      have hq (z : ℝ × ℝ) : referenceUV_toSquareTorus T (-z) = -referenceUV_toSquareTorus T z :=
        Prod.ext (AddCircle.coe_neg T) (AddCircle.coe_neg T)
      rw [← hCell β (-referenceUV_squareCellLift T y), hq, referenceUV_squareCellLift_quotient]
    have hw (y : ReferenceUVSquareTorus T) : edgeWeight y = edgeWeight (-y) := by
      simp [edgeWeight, referenceUV_steinerEdgeWeight, dist_zero_left]
    simp_rw [← ofReal_norm, he]
    have hinv : MeasurePreserving Neg.neg (volume : Measure (ReferenceUVSquareTorus T)) volume :=
      (Measure.measurePreserving_neg (volume : Measure (AddCircle T))).prod
        (Measure.measurePreserving_neg (volume : Measure (AddCircle T)))
    have hm : Measurable (fun y : ReferenceUVSquareTorus T =>
        edgeWeight y * ‖K β (referenceUV_squareCellLift T y)‖ₑ) := by
      have he : Continuous (fun y : ReferenceUVSquareTorus T => referenceUV_steinerEdgeWeight η 0 y) := by
        unfold referenceUV_steinerEdgeWeight
        fun_prop
      exact he.measurable.ennreal_ofReal.mul
        ((hK β).measurable.enorm.comp (referenceUV_squareCellLift_measurable T))
    have ha (y : ReferenceUVSquareTorus T) :
        edgeWeight y * ENNReal.ofReal ‖K β (referenceUV_squareCellLift T (-y))‖ =
          edgeWeight (-y) * ‖K β (referenceUV_squareCellLift T (-y))‖ₑ := by
      rw [← hw y, ofReal_norm]
    simpa only [Function.comp_apply, ← ofReal_norm, ha] using (hinv.lintegral_comp hm).le.trans (hMass β)
  let R (y : X) := ∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    (wickResidualMatrix S (fun k => (u k).1) (fun k => (v k).1) (C y) p H.val).det
  have hlength : S.toList.length = n := by
    have h := wickSpanningTrees_card hS
    simp only [Fintype.card_fin] at h
    simpa only [Finset.length_toList] using (show S.card = n by omega)
  have hR (y : X) : ‖R y‖ₑ ≤ ENNReal.ofReal ((max 1 Γ₀)^(m-n)) := by
    have hy := hGram i g 1 hL 0 0 0 hz (by simpa using hp) (by simp) χ ψ
      (fun k => y (u k).1 (.inl (u k).2)) (fun k => y (v k).1 (.inl (v k).2))
      S (fun k => (u k).1) (fun k => (v k).1) H.val
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rw [← hlength]
    exact (by simpa only [pow_zero, inv_one, mul_one, zero_mul, add_zero, R, C] using hy :
      ‖R y‖ ≤ Γ₀^(m-S.toList.length)).trans (pow_le_pow_left₀ hΓ₀.le (le_max_right _ _) _)
  let ul (y : X) (k : Fin m) := y (u k).1 (.inl (u k).2)
  let vl (y : X) (k : Fin m) := y (v k).1 (.inl (v k).2)
  have hentry (y : X) (h k : Fin m) :
      C y h k = if χ h = ψ k then K (χ h) (vl y k-ul y h) else 0 :=
    by simpa only [zero_mul, add_zero, mul_one, C, Matrix.of_apply, K, M, ch, a, T, t, c,
      Q, ul, vl] using
      nativeCenteredRetainedProbe_contract D g 1 hL 0 0 0 (χ h) (ψ k) (ul y h) (vl y k)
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
      (∫⁻ y : ReferenceUVSquareTorus T, edgeWeight y * ‖J k (referenceUV_squareCellLift T y)‖ₑ) ≤
        ENNReal.ofReal B := by
    unfold J
    by_cases hk : flip k
    · simpa only [ite_eq_left hk] using hNeg (χ (left k))
    · simpa only [ite_eq_right hk] using hMass (χ (left k))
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
  let out (k : Fin 2) : Σ i, Fin (f i) ⊕ Fin 0 := ⟨(keep k).1, .inl (keep k).2⟩
  letI (i : Fin (n+1)) : Nonempty (Fin (f i) ⊕ Fin 0) :=
    ⟨.inl ⟨0, hf i⟩⟩
  have hT : 0 < T := Fact.out
  have hTq : 0 < T^2 := sq_pos_of_pos hT
  let A := ENNReal.ofReal (Q.sqrtDisc / T^2)
  have hcancel : A * ENNReal.ofReal (T^2) = ENNReal.ofReal Q.sqrtDisc := by
    unfold A
    rw [← ENNReal.ofReal_mul (div_nonneg Q.sqrtDisc_pos.le hTq.le),
      div_mul_cancel₀ _ hTq.ne']
  have hF (y : X) : ‖F y‖ₑ ≤ A *
      referenceUV_torusSteinerWeight T η (fun k => y (out k).1 (out k).2) := by
    have hscale : ‖(T : ℂ)^2‖ₑ = ENNReal.ofReal (T^2) := by
      rw [← ofReal_norm, norm_pow, Complex.norm_of_nonneg hT.le]
    have hArea : ‖(T : ℂ)^2 * F y‖ₑ ≤ ENNReal.ofReal Q.sqrtDisc *
        referenceUV_torusSteinerWeight T η (fun k => y (out k).1 (out k).2) := by
      simpa only [F, T, t, c, a, Q, Complex.ofReal_inv] using
        nativeKineticTestTwo_retainedPair_area_enorm_le_steiner D hL hMode β
          (fun k => y (keep k).1 (.inl (keep k).2)) hη
    rw [enorm_mul, hscale] at hArea
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hTq) ENNReal.ofReal_ne_top).mp
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (T^2)) A, hcancel]
    exact hArea
  have h := nativeRestoredTree_steinerIntegral_le T hη root (fun k => tree.dist k root) hRank
    p (renormalizedAnchorParent_decreases tree htree root) (fun i => .inl (l i)) (fun i => .inl (q i))
    J hJ hJcell out U (fun y => F y * (R y * contractionCovarianceProduct (C y) H.val))
    (A * ENNReal.ofReal ((max 1 Γ₀)^(m-n))) (fun y => by
      calc
        _ ≤ (A * referenceUV_torusSteinerWeight T η
              (fun k => y (out k).1 (out k).2)) *
            (ENNReal.ofReal ((max 1 Γ₀)^(m-n)) *
              ∏ k : V, ‖J k (y k.val (.inl (q k)) - y (p k) (.inl (l k)))‖ₑ) := by
          simp only [enorm_mul]
          exact mul_le_mul' (hF y) (mul_le_mul' (hR y) (hLines y))
        _ = _ := by ac_rfl)
  have hMassSum : (∏ k : V, ∫⁻ y : ReferenceUVSquareTorus T,
      edgeWeight y * ‖J k (referenceUV_squareCellLift T y)‖ₑ) ≤ ENNReal.ofReal (B^n) := by
    calc
      _ ≤ ∏ _ : V, ENNReal.ofReal B := Finset.prod_le_prod fun k _ => hJmass k
      _ = ENNReal.ofReal (B^n) := by
        have hv : Fintype.card V = n := by
          calc
            _ = Fintype.card (Fin S.toList.length) := Fintype.card_congr e
            _ = n := by simp [hlength]
        rw [Finset.prod_const, Finset.card_univ, hv, ENNReal.ofReal_pow hB.le]
  refine h.trans ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hMassSum)).trans_eq ?_)
  rw [referenceUV_squareTorus_haarArea T hT]
  calc
    _ = (A * ENNReal.ofReal (T^2)) *
        (ENNReal.ofReal ((max 1 Γ₀)^(m-n)) *
          ∏ k, ∫⁻ x, referenceUV_torusSteinerWeight T η x ∂(U k).variation) * ENNReal.ofReal (B^n) :=
      by ac_rfl
    _ = _ := by rw [hcancel, ← mul_assoc (ENNReal.ofReal Q.sqrtDisc)]

end TiltedIsing.Impl.Reference.Packet7R1
