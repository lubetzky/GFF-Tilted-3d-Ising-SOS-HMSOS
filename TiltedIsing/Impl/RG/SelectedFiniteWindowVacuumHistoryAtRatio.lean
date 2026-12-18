-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedMovingRatioSection
import all TiltedIsing.Impl.RG.SelectedMovingRatioSection
import all TiltedIsing.Impl.Reference.NativeSuccessorVacuumHistory
import all TiltedIsing.Impl.Reference.SelectedCenteredOccupied
import Mathlib.Tactic

/-! # Fully contracted auxiliary histories with derivative labels -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A fully contracted history pays the Haar area once. Every derivative
label contributes a power of the shell radius, whether its occurrence
belongs to a tree line or to the interpolated residual determinant.
The prescribed ratio belongs to the physical window and is held fixed
in the covariance at the auxiliary period. -/
theorem selectedFiniteWindowVacuumLabelledHistory_integral_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let r := ((2 : ℝ)^j)⁻¹
        ‖z‖ ≤ 1/2 →
        ∀ {L : ℝ}, 0 < L → 1 ≤ r * L →
        let T := c/2*L
        ∀ [Fact (0 < T)] {n m : ℕ} {f : Fin (n+1) → ℕ}
          (root : Fin (n+1)) (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
          (u v : Fin m → Σ i, Fin (f i)) (χ ψ : Fin m → Bool)
          (H : JetKernelOneStepCompatibleHistories S.toList (fun k => (u k).1) (fun k => (v k).1))
          (d e : Fin m → List (Fin 2)) (hd : ∀ h, (d h).length ≤ 2)
          (he : ∀ h, (e h).length ≤ 2)
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        let C (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :=
          torusCovarianceAtRatio D z j L χ ψ
            (fun h => y (u h).1 (.inl (u h).2)) (fun h => y (v h).1 (.inl (v h).2)) d e
        let σ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
        ‖∫ᵛ y, ((∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S (fun k => (u k).1) (fun k => (v k).1) (C y) t H.val).det) *
            contractionCovarianceProduct (C y) H.val)
          ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ₑ ≤
          (volume : Measure (ReferenceUVSquareTorus T)) Set.univ *
            (∏ k, (U k).variation Set.univ) *
            ENNReal.ofReal (((384/Real.pi^2)*r)^(m-n) * (B/r)^n *
              (2*r)^((∑ h, (d h).length) + (∑ h, (e h).length))) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hLine⟩ := selectedTorusPlacement_centralMass_le_atRatio P
  refine ⟨B, hB, ?_⟩
  intro i z j D c r hz L hL hSide T _ n m f root S hS u v χ ψ H d e hd he U _ C σ
  have hr : 0 < r := by dsimp [r]; positivity
  let s := c/2
  have hs : 0 < s := half_pos (packet7Radius_pos D)
  let Q := packet7C3Parameters D
  let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let V := {k : Fin (n+1) // k ≠ root}
  let tree := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) S
  let htree : tree.Connected := (wickSpanningTrees_isTree hS).connected
  let p := renormalizedAnchorParent tree htree root
  let index := jetKernelOneStepParentLineIndex S hS root
  let bk := jetKernelOneStepHistoryBlackEmbedding H.val
  let wk := jetKernelOneStepHistoryWhiteEmbedding H.val
  let left (k : V) := bk (index k)
  let right (k : V) := wk (index k)
  let A (h l : Fin m) := (d h).count 0 + (e l).count 0
  let B' (h l : Fin m) := (d h).count 1 + (e l).count 1
  let k (h l : Fin m) := (d h).length + (e l).length
  have hk (h l : Fin m) : A h l + B' h l = k h l := by
    have h₁ := jetCount (d h)
    have h₂ := jetCount (e l)
    dsimp [A, B', k]
    omega
  let ch (h : Fin m) : ℤˣ := if χ h then 1 else -1
  let symbol (h l : Fin m) (q : ℝ × ℝ) :=
    infraredMomentumPower (A h l) (B' h l) q * Q.shellMultiplier c j (z) (ch h) q
  let K (h l : Fin m) (y : ℝ × ℝ) :=
    (-(Q.sqrtDisc : ℂ)/(s : ℂ)) * ((s : ℂ)⁻¹)^(k h l) *
      torusProbeKernel c L (symbol h l) (s⁻¹ • y)
  have hK (h l : Fin m) : Continuous (K h l) :=
    continuous_const.mul ((continuous_torusProbeKernel c L (symbol h l)).comp (continuous_const_smul _))
  have hCell (h l : Fin m) (y : ℝ × ℝ) :
      ‖K h l (referenceUV_squareCellLift T (referenceUV_toSquareTorus T y))‖ = ‖K h l y‖ := by
    simp only [K, norm_mul]
    have hc : 2*s = c := by dsimp [s]; ring
    have hNorm := nativeCenteredRestoredSample_norm_cellLift hs hL (symbol h l) y
    rw [hc] at hNorm
    exact congrArg (‖-(Q.sqrtDisc : ℂ)/(s : ℂ)‖ * ‖((s : ℂ)⁻¹)^(k h l)‖ * ·) hNorm
  have hMass (h l : Fin m) :
      (∫⁻ y : ReferenceUVSquareTorus T, ‖K h l (referenceUV_squareCellLift T y)‖ₑ) ≤
        ENNReal.ofReal (B * r^(k h l)/r) := by
    rw [(referenceUV_squareCellLift_preserving T).lintegral_comp (hK h l).measurable.enorm]
    have hl := hLine i z j hz hSide 0 le_rfl hκ₀.le χ (fun _ => χ h) d e h l
      (Nat.add_le_add (hd h) (he l))
    refine (lintegral_mono fun y => ?_).trans hl
    have hContract := nativeOrdinaryOccurrenceJet_contract_units_atRatio D z hL j
      (χ h) (χ h) 0 y (d h) (e l)
    change torusCovarianceAtRatio D z j L χ (fun _ => χ h)
      (fun _ => 0) (fun _ => y) d e h l = _ at hContract
    rw [hContract]
    simp only [K, symbol, k, ch, A, B', absorbedTorusShellCoordinate, enorm_mul, enorm_pow,
      enorm_neg, enorm_one, one_pow, one_mul, mul_assoc, torusProbeKernel, sub_zero,
      if_true, eq_self]
    apply le_mul_of_one_le_left'
    apply ENNReal.one_le_ofReal.mpr
    simp only [referenceUV_steinerEdgeWeight, mul_zero, zero_mul, Real.exp_zero, mul_one]
    exact one_le_pow₀ (by linarith [show 0 ≤ dist (r • y) 0 from dist_nonneg])
  have hNegCell (y : ℝ × ℝ) : referenceUV_toSquareTorus T (-y) = -referenceUV_toSquareTorus T y :=
    Prod.ext (AddCircle.coe_neg T) (AddCircle.coe_neg T)
  have hNeg (h l : Fin m) :
      (∫⁻ y : ReferenceUVSquareTorus T, ‖K h l (-referenceUV_squareCellLift T y)‖ₑ) ≤
        ENNReal.ofReal (B * r^(k h l)/r) := by
    have heq (y : ReferenceUVSquareTorus T) :
        ‖K h l (-referenceUV_squareCellLift T y)‖ =
          ‖K h l (referenceUV_squareCellLift T (-y))‖ := by
      rw [← hCell h l (-referenceUV_squareCellLift T y), hNegCell, referenceUV_squareCellLift_quotient]
    simp_rw [← ofReal_norm, heq, ofReal_norm]
    have hinv : MeasurePreserving Neg.neg (volume : Measure (ReferenceUVSquareTorus T)) volume :=
      (Measure.measurePreserving_neg (volume : Measure (AddCircle T))).prod
        (Measure.measurePreserving_neg (volume : Measure (AddCircle T)))
    exact (hinv.lintegral_comp ((hK h l).measurable.enorm.comp
      (referenceUV_squareCellLift_measurable T))).le.trans (hMass h l)
  let ul (y : X) (h : Fin m) := y (u h).1 (.inl (u h).2)
  let vl (y : X) (l : Fin m) := y (v l).1 (.inl (v l).2)
  have hentry (y : X) (h l : Fin m) :
      ‖C y h l‖ₑ ≤ ‖K h l (vl y l - ul y h)‖ₑ := by
    have hContract := nativeOrdinaryOccurrenceJet_contract_units_atRatio D z hL j
      (χ h) (ψ l) (ul y h) (vl y l) (d h) (e l)
    change C y h l = _ at hContract
    rw [hContract]
    split
    · simp only [K, symbol, k, ch, A, B', absorbedTorusShellCoordinate, enorm_mul, enorm_pow,
        enorm_neg, enorm_one, one_pow, one_mul, mul_assoc, torusProbeKernel]
      exact le_rfl
    · simp
  have hslot (a : V) : ∃ (l : Fin (f (p a))) (h : Fin (f a.val)) (flip : Bool),
      ∀ y : X, ‖C y (left a) (right a)‖ₑ ≤
        ‖K (left a) (right a) (if flip then -(y a.val (.inl h)-y (p a) (.inl l))
          else y a.val (.inl h)-y (p a) (.inl l))‖ₑ := by
    have heq := jetKernelOneStep_parent_line_endpoints S hS root (fun k => (u k).1)
      (fun k => (v k).1) H a
    change s((u (left a)).1, (v (right a)).1) = s(a.val, p a) at heq
    rcases Sym2.eq_iff.mp heq with ⟨hb,hw⟩ | ⟨hb,hw⟩
    · refine ⟨hw ▸ (v (right a)).2, hb ▸ (u (left a)).2, true,
        fun y => (hentry y _ _).trans_eq ?_⟩
      unfold ul vl
      generalize u (left a) = u₀ at hb ⊢
      generalize v (right a) = v₀ at hw ⊢
      obtain ⟨u', ku⟩ := u₀
      obtain ⟨v', kv⟩ := v₀
      dsimp only at hb hw
      subst u' v'
      simp only [↓reduceIte, neg_sub]
    · refine ⟨hb ▸ (u (left a)).2, hw ▸ (v (right a)).2, false,
        fun y => (hentry y _ _).trans_eq ?_⟩
      unfold ul vl
      generalize u (left a) = u₀ at hb ⊢
      generalize v (right a) = v₀ at hw ⊢
      obtain ⟨u', ku⟩ := u₀
      obtain ⟨v', kv⟩ := v₀
      dsimp only at hb hw
      subst u' v'
      rfl
  choose l q flip hslot using hslot
  let J (a : V) (y : ℝ × ℝ) := K (left a) (right a) (if flip a then -y else y)
  have hJ (a : V) : Continuous (J a) := by
    unfold J
    split <;> first | exact (hK _ _).comp continuous_neg | exact hK _ _
  have hJcell (a : V) (y : ℝ × ℝ) :
      ‖J a (referenceUV_squareCellLift T (referenceUV_toSquareTorus T y))‖ = ‖J a y‖ := by
    unfold J
    split_ifs
    · rw [← hCell (left a) (right a) (-referenceUV_squareCellLift T (referenceUV_toSquareTorus T y)),
        ← hCell (left a) (right a) (-y), hNegCell, hNegCell, referenceUV_squareCellLift_quotient]
    · exact hCell _ _ _
  have hJmass (a : V) :
      (∫⁻ y : ReferenceUVSquareTorus T, ‖J a (referenceUV_squareCellLift T y)‖ₑ) ≤
        ENNReal.ofReal (B * r^(k (left a) (right a))/r) := by
    unfold J
    by_cases ha : flip a
    · simpa only [if_pos ha] using hNeg (left a) (right a)
    · simpa only [if_neg ha] using hMass (left a) (right a)
  let R (y : X) := ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    (wickResidualMatrix S (fun h => (u h).1) (fun h => (v h).1) (C y) t H.val).det
  have hn : S.toList.length = n := by
    have h := wickSpanningTrees_card hS
    simp only [Fintype.card_fin] at h
    simpa only [Finset.length_toList] using (show S.card = n by omega)
  let kr := (∑ h, (d (contractionResidualBlack H.val h)).length) +
    (∑ h, (e (contractionResidualWhite H.val h)).length)
  let G := ((384/Real.pi^2)*r)^(m-n)
  have hR (y : X) : ‖R y‖ₑ ≤ ENNReal.ofReal (G * (2*r)^kr) := by
    let I := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let _ : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I, Real.volume_Icc_pi]⟩
    have h := norm_integral_le_of_norm_le_const (μ := volume.restrict I)
      (Filter.Eventually.of_forall fun t =>
        norm_selectedTorusWickResidualDet_le_atRatio D z j hL hz χ ψ (ul y) (vl y) d e
          S (fun h => (u h).1) (fun h => (v h).1) t H.val)
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    simpa [R, C, G, kr, I, hn, r, ul, vl, torusCovarianceAtRatio, Real.volume_Icc_pi, Measure.real] using h
  have hLines (y : X) : ‖contractionCovarianceProduct (C y) H.val‖ₑ ≤
      ∏ a : V, ‖J a (y a.val (.inl (q a)) - y (p a) (.inl (l a)))‖ₑ := by
    rw [← ofReal_norm, jetKernelOneStep_history_covariance_prod, norm_prod,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    rw [← Equiv.prod_comp index (fun h : Fin S.toList.length => ENNReal.ofReal ‖C y (bk h) (wk h)‖)]
    exact Finset.prod_le_prod fun a _ => by simpa only [left,right,ofReal_norm,J] using hslot a y
  have hRank (a : Fin (n+1)) (ha : a ≠ root) : tree.dist root root < tree.dist a root := by
    rw [SimpleGraph.dist_self]
    exact htree.pos_dist_of_ne ha
  have h := restoredTree_integral_le T root (fun a => tree.dist a root) hRank
    p (renormalizedAnchorParent_decreases tree htree root) l q J hJ hJcell U
    (fun y => R y * contractionCovarianceProduct (C y) H.val)
    (ENNReal.ofReal (G * (2*r)^kr)) (fun y => by
      rw [enorm_mul]
      exact mul_le_mul' (hR y) (hLines y))
  refine h.trans ((mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (Finset.prod_le_prod fun a _ => hJmass a))).trans ?_)
  let ks := ∑ a : V, k (left a) (right a)
  have horders : (∑ h, (d h).length) + (∑ h, (e h).length) = ks + kr := by
    have hsum := labelledHistory_contracted_order H.val d e
    rw [← index.sum_comp (fun h => k (bk h) (wk h))] at hsum
    exact hsum
  have hcard : Fintype.card V = n :=
    (Fintype.card_congr index).trans (by simp [hn])
  have hprod : (∏ a : V, ENNReal.ofReal (B * r^(k (left a) (right a))/r)) =
      ENNReal.ofReal ((B/r)^n * r^ks) := by
    simp_rw [mul_div_right_comm B]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, hcard, Finset.prod_pow_eq_pow_sum]
  rw [hprod, horders]
  calc
    _ = (volume : Measure (ReferenceUVSquareTorus T)) Set.univ * (∏ a, (U a).variation Set.univ) *
        ENNReal.ofReal ((G * (2*r)^kr) * ((B/r)^n * r^ks)) := by
      rw [ENNReal.ofReal_mul (show 0 ≤ G * (2*r)^kr by positivity)]
      ac_rfl
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      apply ENNReal.ofReal_le_ofReal
      have hp : r^ks ≤ (2*r)^ks := pow_le_pow_left₀ hr.le (by linarith) _
      calc
        (G * (2*r)^kr) * ((B/r)^n * r^ks) ≤
            (G * (2*r)^kr) * ((B/r)^n * (2*r)^ks) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
        _ = G * (B/r)^n * (2*r)^(ks+kr) := by rw [pow_add]; ring

end TiltedIsing.Impl.Reference.Packet7R1
