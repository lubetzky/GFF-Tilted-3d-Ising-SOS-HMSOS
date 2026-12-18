-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import Mathlib.Tactic
import TiltedIsing.Impl.RG.WardHorizonOrdinaryActivity
import TiltedIsing.Impl.RG.WardOrdinaryGrowingHorizon
import TiltedIsing.Impl.RG.WardOrdinaryInputAmplification
import TiltedIsing.Impl.RG.WardOrdinaryPretrimOrderSum
import TiltedIsing.Impl.RG.WardOrdinaryShellForcing
import TiltedIsing.Impl.RG.WardPlanePretrimSeries
import TiltedIsing.Impl.RG.WardSignedSubsetWindingMass
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import TiltedIsing.Impl.Reference.JointStepGuards
import TiltedIsing.Impl.Reference.LabelledComparisonNorm
import all TiltedIsing.Impl.RG.WardCappedHistoryWinding
public import TiltedIsing.Impl.RG.WardOrdinaryGrowingHorizon
import all TiltedIsing.Impl.RG.WardOrdinaryForcedWindingStep
import all TiltedIsing.Impl.RG.WardOrdinaryPretrimBudget
import all TiltedIsing.Impl.RG.WardOrdinaryUnaryPretrimWinding
import all TiltedIsing.Impl.RG.WardOrdinaryVolumeForcing
import all TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget

/-! # Native winding with a prescribed spatial reserve ceiling -/

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open MeasureTheory
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters
open scoped ENNReal

/-- The one-vertex ordinary Wick defect retains the volume factor
while the proper contraction gains the unary degree reserve. -/
private theorem selectedWardOrdinaryUnaryPretrim_winding_le_of_reserve_cap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ Γ C η c κ₀ : ℝ, 1 ≤ Γ ∧ 0 < C ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ L : ℝ, 1 ≤ R*L →
      let T := (packet7InitialRadius D/2)*L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {f : ℕ} (hf : Even f) (hpos : 0 < f) (β : Fin f → Bool × Bool)
        (dirs : Fin f → List (Fin 2)), (∀ l, (dirs l).length ≤ 2) →
      ∀ (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
        (a A : ℝ), 0 ≤ a → 0 < A → a+A/4 ≤ A → Γ ≤ (A/4)^2 →
      let E := ∫⁻ x, referencePlanar_steinerWeight (κ+η) (R • x) ∂U.variation
      E < ⊤ →
      let row (G : NativePositionShellGeometry) (K : NativePositionProperUnarySubset β) :=
        K.val.coefficient G 0 (fun _ => dirs) (fun l => ⟨0,l⟩) (fun _ => U) (fun _ => 1) 1
      (∑' K : NativePositionProperUnarySubset β,
        ENNReal.ofReal ((a*Real.sqrt R)^K.val.degree *
            R^(ordinaryJetOrder (K.val.directions fun _ => dirs))) *
          ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z)
            ∂(row (nativePositionShellGeometryT D g j L) K -
              row (nativePositionShellGeometryP D g j) K).variation) ≤
        ENNReal.ofReal (C*Real.exp (-c*Real.sqrt (R*L))) *
          (ENNReal.ofReal ((Real.sqrt R)^f*R^(ordinaryJetOrder dirs)) * E) *
          ENNReal.ofReal ((16*Γ/A^2)*A^f) := by
  obtain ⟨B, Γ, C, η, c, κ₀, _, hΓ, hC, hη, hηcap, hc, hκ₀, hWind⟩ :=
    selectedWardRetainedSubset_signedWinding_engineeringMass_of_reserve_cap P ηmax hηmax
  refine ⟨Γ, C, η, c, κ₀, hΓ, hC, hη, hηcap, hc, hκ₀, ?_⟩
  intro i g j D R hz L hL T _ _ κ hκ hcap f hf hpos β dirs hdirs U _ a A ha hA hres hgram E hE row
  let W := ENNReal.ofReal (C*Real.exp (-c*Real.sqrt (R*L))) *
    (ENNReal.ofReal ((Real.sqrt R)^f*R^(ordinaryJetOrder dirs)) * E)
  let cost (K : NativePositionProperUnarySubset β) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f-(K.val.slots l).card)) : ℝ≥0∞) *
      ENNReal.ofReal (a^K.val.degree * Γ^K.val.pairs)
  calc
    _ ≤ ∑' K, W*cost K := by
      refine ENNReal.tsum_le_tsum fun K => ?_
      letI : ∀ _ : Fin 1, IsFiniteMeasure U.variation := fun _ => inferInstance
      have h := hWind i g j hz L hL κ hκ hcap K.val 0 (fun _ => dirs) (fun _ => hdirs)
        (fun l : Fin 0 => ⟨0,l⟩) (fun _ => 1) 1 a ha (fun _ => U) (fun _ => hE)
        (fun _ => ⟨.inl ⟨0,hpos⟩⟩)
      change _ ≤ ENNReal.ofReal ((2*((0 : ℕ) : ℝ)+C)*Real.exp (-c*Real.sqrt (R*L))) *
        ((∏ _ : Fin 1, E) *
          (‖(1 : ℂ) * ((Nat.factorial 0 : ℕ) : ℂ)⁻¹ * ∏ _ : Fin 1, (1 : ℂ)^(f/2)‖ₑ *
            ENNReal.ofReal ((Real.sqrt R)^(∑ _ : Fin 1, f) *
              R^(∑ _ : Fin 1, ordinaryJetOrder dirs)/R^(2*0 : ℕ))) *
          ((Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f-(K.val.slots l).card)) : ℝ≥0∞) *
            ENNReal.ofReal (a^K.val.degree * B^0 * Γ^(K.val.pairs-0)))) at h
      refine h.trans_eq ?_
      simp only [Fin.sum_univ_one, Fin.prod_univ_one, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero,
        inv_one, one_pow, one_mul, enorm_one, pow_zero, Nat.mul_zero, div_one, Nat.sub_zero,
        mul_zero, zero_add, mul_one, W, cost]
      ac_rfl
    _ = W*(∑' K, cost K) := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul' le_rfl (planeUnary_reserve hf a A Γ hA ha
      (zero_le_one.trans hΓ) hres hgram)

/-- The actual pretrim rows have area-normalized signed winding and
absolute planar budgets. The single-vertex and positive-order terms
use the same input field and spatial reserve. -/
private theorem selectedWardOrdinaryPretrimBudget_of_activity_of_reserve_cap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ θ Γ η κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ κ' c : ℝ, κ < κ' ∧ κ' ≤ κ+η ∧ 0 < c ∧
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ L : ℝ, 1 ≤ R*L →
      let T := (packet7InitialRadius D/2)*L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)]
        {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
        (a A : ℝ), 0 ≤ a → 0 < A → a+A/4 ≤ A → Γ ≤ (A/4)^2 → a+4*Real.sqrt Γ ≤ A →
      (∀ l k, (labels.directions 0 l k).length ≤ 2) →
      let W (l : I 0) := ∫⁻ x, referencePlanar_steinerWeight (κ+η) (R • x) ∂(U 0 l).variation
      (∀ l, W l < ⊤) →
      let E := ∑' l, ENNReal.ofReal (A^(labels.degree 0 l)*(Real.sqrt R)^(labels.degree 0 l)*
        R^(ordinaryJetOrder (labels.directions 0 l))/R^2)*W l
      ENNReal.ofReal θ*E ≤ 1/2 →
      let tor := wardOrdinaryPretrimRow labels (nativePositionShellGeometryT D g j L) U
      let pla := wardOrdinaryPretrimRow labels (nativePositionShellGeometryP D g j) U
      let w (l : WardOrdinaryPretrimLabel labels) := ENNReal.ofReal
        ((a*Real.sqrt R)^(wardOrdinaryPretrimDegree labels l)*R^(ordinaryJetOrder (wardOrdinaryPretrimDirs labels l)))
      ENNReal.ofReal (4/R^2) * (∑' l, w l * ∫⁻ x,
        referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(tor l-pla l).variation) ≤
          C*ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L)))*E ∧
      ENNReal.ofReal (4/R^2) * (∑' l, w l * ∫⁻ x,
        referencePlanar_steinerWeight κ' (R • x) ∂(pla l).variation) ≤ C*E := by
  obtain ⟨θw, Γw, Cw, ηw, cw, kw, hθw, hΓw, _, hηw, hcapw, hcw, hkw, hWind⟩ :=
    selectedWardOrdinaryWindingSeries_pretrimMass_le_of_reserve_cap P ηmax hηmax
  obtain ⟨Γu, Cu, ηu, cu, ku, _, hCu, hηu, hcapu, hcu, hku, hUnary⟩ :=
    selectedWardOrdinaryUnaryPretrim_winding_le_of_reserve_cap P ηmax hηmax
  obtain ⟨θp, Γp, kp, _, _, hkp, hPlane⟩ := selectedWardOrdinaryPlanePretrimSeries_mass_le P
  obtain ⟨Γq, kq, _, hkq, hPlaneUnary⟩ := selectedPositionPlaneProperUnary_engineeringMass_of_inputMass P
  let θ := max θw θp
  let Γ := max (max Γw Γu) (max Γp Γq)
  let η := max ηw ηu
  let cap := min (min kw ku) (min kp kq/2)
  have hθ : 0 < θ := hθw.trans_le (le_max_left _ _)
  have hΓ : 1 ≤ Γ := hΓw.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hη : 0 < η := hηw.trans_le (le_max_left _ _)
  have hCap : 0 < cap := lt_min (lt_min hkw hku) (half_pos (lt_min hkp hkq))
  refine ⟨θ, Γ, η, cap, hθ, hΓ, hη, max_le hcapw hcapu, hCap, ?_⟩
  intro κ hκ hcap
  let κ' := κ+min η (min kp kq/2)
  let c := min cw cu
  have hκ' : κ < κ' := lt_add_of_pos_right _ (lt_min hη (half_pos (lt_min hkp hkq)))
  have hκ'η : κ' ≤ κ+η := add_le_add le_rfl (min_le_left _ _)
  have hκ'p : κ' ≤ min kp kq := by
    dsimp only [κ']
    linarith [hcap.trans (min_le_right _ _), min_le_right η (min kp kq/2)]
  let Cs := ENNReal.ofReal Cu*4+128*(2+ENNReal.ofReal Cw)
  let Cp : ℝ≥0∞ := 4+(4+128)
  let C := Cs+Cp
  refine ⟨κ', c, hκ', hκ'η, lt_min hcw hcu, C, by dsimp only [C,Cs,Cp]; finiteness, ?_⟩
  intro i g j D R hz L hRL T _ _ I labels U a A ha hA hRes hGram hTree hDirs W hW E hSmall tor pla w
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hAW : a ≤ A := by linarith
  let v (l : I 0) (k : ℝ) := ∫⁻ x, referencePlanar_steinerWeight k (R • x) ∂(U 0 l).variation
  let b (l : I 0) := ENNReal.ofReal (A^(labels.degree 0 l)*(Real.sqrt R)^(labels.degree 0 l)*
    R^(ordinaryJetOrder (labels.directions 0 l))/R^2)
  let e (k : ℝ) := ∑' l, b l*v l k
  have hV (k : ℝ) (hk : k ≤ κ+η) (l : I 0) : v l k ≤ W l := by
    letI : Nonempty (Fin (labels.degree 0 l) ⊕ Fin (0 : Fin 2).val) := ⟨.inl ⟨0, labels.positive 0 l⟩⟩
    exact lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter _ _ hk _
  have he (k : ℝ) (hk : k ≤ κ+η) : e k ≤ E :=
    ENNReal.tsum_le_tsum fun l => mul_le_mul' le_rfl (hV k hk l)
  have hηw' : κ+ηw ≤ κ+η := add_le_add le_rfl (le_max_left _ _)
  have hηu' : κ+ηu ≤ κ+η := add_le_add le_rfl (le_max_right _ _)
  have hθSmall (θ' k : ℝ) (hθ' : θ' ≤ θ) (hk : k ≤ κ+η) :
      ENNReal.ofReal θ' * e k ≤ 1/2 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hθ') (he k hk)).trans hSmall
  have hSq (θ' : ℝ) (h : θ' ≤ θ) : ENNReal.ofReal θ' * E^2 ≤ E := by
    rw [pow_two, ← mul_assoc]
    exact (mul_le_mul' ((mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl).trans hSmall)
      le_rfl).trans (mul_le_of_le_one_left' (by norm_num))
  have hReserve (Γ' : ℝ) (h : Γ' ≤ Γ) : a+4*Real.sqrt Γ' ≤ A :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num))).trans hTree
  let kD (f : ℕ) (d : Fin f → List (Fin 2)) (μ ν : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
    ENNReal.ofReal ((a*Real.sqrt R)^f*R^(ordinaryJetOrder d)) *
      ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(μ-ν).variation
  let kP (f : ℕ) (d : Fin f → List (Fin 2)) (_ ν : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
    ENNReal.ofReal ((a*Real.sqrt R)^f*R^(ordinaryJetOrder d)) *
      ∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂ν.variation
  let q (k : ∀ f : ℕ, (Fin f → List (Fin 2)) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ → ℝ≥0∞) (l : WardOrdinaryPretrimLabel labels) :=
    k (wardOrdinaryPretrimDegree labels l) (wardOrdinaryPretrimDirs labels l) (tor l) (pla l)
  let unary (k : _) := ∑' l : I 0, ∑' K, q k (.inr ⟨0,nativePositionRootedTuple l Fin.elim0,K⟩)
  let pos (k : _) := ∑' n : ℕ, ∑' l : I 0, ∑' p : Fin (n+1) → I 0, ∑' K,
    q k (.inr ⟨n+1,nativePositionRootedTuple l p,K⟩)
  let t := ENNReal.ofReal (4/R^2)
  let tail := ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L)))
  have hWind' (c' : ℝ) (hc' : c ≤ c') :
      ENNReal.ofReal (Real.exp (-c'*Real.sqrt (R*L))) ≤ tail :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hc') (Real.sqrt_nonneg _)))
  have hPosD : t*pos kD ≤ 128*tail*(2+ENNReal.ofReal Cw)*E := by
    have h := hWind i g j hz L hRL κ hκ.le (hcap.trans ((min_le_left _ _).trans (min_le_left _ _)))
      labels U a A ha (hReserve Γw ((le_max_left _ _).trans (le_max_left _ _))) hDirs
      (fun l => (hV _ hηw' l).trans_lt (hW l)) (hθSmall θw _ (le_max_left _ _) hηw')
    have hBound : t*pos kD ≤ ∑' n : ℕ, ∑' h : I 0, ∑' p : Fin (n+1) → I 0,
        nativePositionOrdinaryWindingTupleMass labels D g j L κ a U (nativePositionRootedTuple h p) := by
      rw [show t*pos kD = ∑' n : ℕ, ∑' h : I 0, ∑' p : Fin (n+1) → I 0,
          t*∑' K, q kD (.inr ⟨n+1,nativePositionRootedTuple h p,K⟩) by
        simp only [pos, ENNReal.tsum_mul_left]]
      refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun h =>
        ENNReal.tsum_le_tsum fun p => ?_
      let p' := nativePositionRootedTuple h p
      let kd (K : NativePositionRetainedSubset (fun i => labels.degree _ (p' i))
          (fun i => labels.colors _ (p' i))) :=
        kD K.degree (K.directions fun i => labels.directions _ (p' i))
          (nativePositionOrdinaryTupleRows labels (nativePositionShellGeometryT D g j L) U p' K)
          (nativePositionOrdinaryTupleRows labels (nativePositionShellGeometryP D g j) U p' K)
      change t * (∑' K : {K // 0 < NativePositionRetainedSubset.pairs K}, kd K.val) ≤
        ENNReal.ofReal (32/R^2)*(∑' K, kd K)
      exact mul_le_mul'
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg R)))
        (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective kd)
    have hE' : ENNReal.ofReal θw*(e (κ+ηw))^2 ≤ E :=
      (mul_le_mul' le_rfl (pow_le_pow_left' (he _ hηw') 2)).trans (hSq θw (le_max_left _ _))
    exact (hBound.trans h).trans ((by
      change 128*ENNReal.ofReal (Real.exp (-cw*Real.sqrt (R*L)))*(2+ENNReal.ofReal Cw)*
        ENNReal.ofReal θw*(e (κ+ηw))^2 ≤ _
      rw [mul_assoc (128*_*_) (ENNReal.ofReal θw)]
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (hWind' cw (min_le_left _ _))) le_rfl) hE'))
  have hPosP : t*pos kP ≤ 128*E := by
    have h := hPlane i g j hz κ' (hκ.trans hκ').le (hκ'p.trans (min_le_left _ _))
      labels U a A ha (hReserve Γp ((le_max_left _ _).trans (le_max_right _ _))) hDirs
      (fun l => (hV _ hκ'η l).trans_lt (hW l)) (hθSmall θp _ (le_max_right _ _) hκ'η)
    have hBound : t*pos kP ≤ ∑' n : ℕ, ∑' h : I 0, ∑' p : Fin (n+1) → I 0,
        nativePositionOrdinaryPlanePretrimTupleMass labels D g j κ' a U (nativePositionRootedTuple h p) := by
      rw [show t*pos kP = ∑' n : ℕ, ∑' h : I 0, ∑' p : Fin (n+1) → I 0,
          t*∑' K, q kP (.inr ⟨n+1,nativePositionRootedTuple h p,K⟩) by
        simp only [pos, ENNReal.tsum_mul_left]]
      refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun h =>
        ENNReal.tsum_le_tsum fun p => ?_
      let p' := nativePositionRootedTuple h p
      let kp (K : NativePositionRetainedSubset (fun i => labels.degree _ (p' i))
          (fun i => labels.colors _ (p' i))) :=
        kP K.degree (K.directions fun i => labels.directions _ (p' i))
          (nativePositionOrdinaryTupleRows labels (nativePositionShellGeometryT D g j L) U p' K)
          (nativePositionOrdinaryTupleRows labels (nativePositionShellGeometryP D g j) U p' K)
      change t * (∑' K : {K // 0 < NativePositionRetainedSubset.pairs K}, kp K.val) ≤ t*(∑' K, kp K)
      exact mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective kp)
    exact (hBound.trans h).trans (by
      rw [mul_assoc]
      exact mul_le_mul' le_rfl
        ((mul_le_mul' le_rfl (pow_le_pow_left' (he _ hκ'η) 2)).trans (hSq θp (le_max_right _ _))))
  -- The same area factor turns each linear one-vertex price into the input mass.
  have hF (l : I 0) : IsFiniteMeasure (U 0 l).variation := by
    letI : Nonempty (Fin (labels.degree 0 l) ⊕ Fin (0 : Fin 2).val) := ⟨.inl ⟨0, labels.positive 0 l⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le (κ+η) (by positivity) _).trans_lt (hW l)
  have hLinear (Γ' : ℝ) (hCap : Γ' ≤ (A/4)^2) :
      ENNReal.ofReal (16*Γ'/A^2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ (sq_pos_of_pos hA)]
    nlinarith
  have hUnaryD : t*unary kD ≤ ENNReal.ofReal Cu*4*tail*E := by
    dsimp only [unary]
    rw [← ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum fun l => ?_).trans_eq (ENNReal.tsum_mul_left)
    have hΓ' : Γu ≤ Γ := (le_max_right _ _).trans (le_max_left _ _)
    haveI := hF l
    have hRoot := wardOrdinaryPretrim_unarySum_eq labels kD
      (nativePositionShellGeometryT D g j L) (nativePositionShellGeometryP D g j) U U l
    change t * _ ≤ (ENNReal.ofReal Cu*4*tail)*(b l*W l)
    rw [show (∑' K, q kD (.inr ⟨0,nativePositionRootedTuple l Fin.elim0,K⟩)) = _ from hRoot]
    have h := hUnary i g j hz L hRL κ hκ.le (hcap.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (labels.even 0 l) (labels.positive 0 l) (labels.colors 0 l) (labels.directions 0 l) (hDirs l)
      (U 0 l) a A ha hA hRes (hΓ'.trans hGram) ((hV _ hηu' l).trans_lt (hW l))
    refine (mul_le_mul' le_rfl h).trans ?_
    rw [ENNReal.ofReal_mul hCu.le, ENNReal.ofReal_mul (by positivity : 0 ≤ 16*Γu/A^2)]
    have hPrice : t*(ENNReal.ofReal ((Real.sqrt R)^(labels.degree 0 l)*R^(ordinaryJetOrder (labels.directions 0 l))) *
        ENNReal.ofReal (A^(labels.degree 0 l))) = 4*b l := by
      dsimp only [t,b]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    calc
      _ = ENNReal.ofReal Cu*ENNReal.ofReal (Real.exp (-cu*Real.sqrt (R*L))) *
          ((t*(ENNReal.ofReal ((Real.sqrt R)^(labels.degree 0 l)*R^(ordinaryJetOrder (labels.directions 0 l)))*
            ENNReal.ofReal (A^(labels.degree 0 l)))) * v l (κ+ηu) * ENNReal.ofReal (16*Γu/A^2)) := by
        dsimp only [R,v]; ac_rfl
      _ ≤ _ := by
        rw [hPrice]
        refine (mul_le_mul' (mul_le_mul' le_rfl (hWind' cu (min_le_right _ _)))
          (mul_le_mul' (mul_le_mul' le_rfl (hV _ hηu' l))
            (hLinear Γu (hΓ'.trans hGram)))).trans_eq ?_
        rw [mul_one]; ac_rfl
  have hUnaryP : t*unary kP ≤ 4*E := by
    dsimp only [unary]
    rw [← ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum fun l => ?_).trans_eq (ENNReal.tsum_mul_left)
    have hΓ' : Γq ≤ Γ := (le_max_right _ _).trans (le_max_right _ _)
    have hRoot := wardOrdinaryPretrim_unarySum_eq labels kP
      (nativePositionShellGeometryT D g j L) (nativePositionShellGeometryP D g j) U U l
    change t * _ ≤ 4*(b l*W l)
    rw [show (∑' K, q kP (.inr ⟨0,nativePositionRootedTuple l Fin.elim0,K⟩)) = _ from hRoot]
    have h := (hPlaneUnary i g j hz κ' (hκ.trans hκ').le (hκ'p.trans (min_le_right _ _))
      (labels.even 0 l) (labels.positive 0 l) (labels.colors 0 l) (labels.directions 0 l) (hDirs l)
      (U 0 l) 1 a A ha hA hRes (hΓ'.trans hGram) ((hV _ hκ'η l).trans_lt (hW l))).2
    refine (mul_le_mul' le_rfl h).trans ?_
    simp only [one_pow, enorm_one, mul_one]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 16*Γq/A^2)]
    have hPrice : t*(ENNReal.ofReal ((Real.sqrt R)^(labels.degree 0 l)*R^(ordinaryJetOrder (labels.directions 0 l))) *
        ENNReal.ofReal (A^(labels.degree 0 l))) = 4*b l := by
      dsimp only [t,b]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    calc
      _ = (t*(ENNReal.ofReal ((Real.sqrt R)^(labels.degree 0 l)*R^(ordinaryJetOrder (labels.directions 0 l)))*
          ENNReal.ofReal (A^(labels.degree 0 l)))) * v l κ' * ENNReal.ofReal (16*Γq/A^2) := by
        dsimp only [R,v]; ac_rfl
      _ ≤ _ := by
        rw [hPrice]
        refine (mul_le_mul' (mul_le_mul' le_rfl (hV _ hκ'η l))
          (hLinear Γq (hΓ'.trans hGram))).trans_eq ?_
        rw [mul_one, mul_assoc]
  have hCarryP : t*(∑' l : I 0, q kP (.inl l)) ≤ 4*E := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun l => ?_
    change t*(ENNReal.ofReal ((a*Real.sqrt R)^(labels.degree 0 l)*R^(ordinaryJetOrder (labels.directions 0 l))) *
      v l κ') ≤ 4*(b l*W l)
    rw [← mul_assoc, ordinaryPretrim_areaWeight R a hR ha, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr)) (hV _ hκ'η l))
  have hCarryD : (∑' l : I 0, q kD (.inl l)) = 0 := by
    apply ENNReal.tsum_eq_zero.mpr
    intro l
    change w (.inl l) * (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x)
      ∂(U 0 l-U 0 l).variation) = 0
    rw [sub_self, VectorMeasure.variation_zero, lintegral_zero_measure, mul_zero]
  constructor
  · change t*(∑' l, q kD l) ≤ C*tail*E
    rw [wardOrdinaryPretrimLabel_tsum, hCarryD, zero_add, mul_add]
    refine (add_le_add hUnaryD hPosD).trans ?_
    calc
      _ = Cs*tail*E := by dsimp only [Cs]; simp only [add_mul]; ac_rfl
      _ ≤ C*tail*E := mul_le_mul' (mul_le_mul' le_self_add le_rfl) le_rfl
  · change t*(∑' l, q kP l) ≤ C*E
    rw [wardOrdinaryPretrimLabel_tsum, mul_add, mul_add]
    refine (add_le_add hCarryP (add_le_add hUnaryP hPosP)).trans ?_
    calc
      _ = Cp*E := by dsimp only [Cp]; simp only [add_mul]
      _ ≤ C*E := mul_le_mul' le_add_self le_rfl

/-- At small ordinary activity the full signed same-input shell defect
has a uniform volume tail, including its normalized contact atoms. -/
private theorem selectedWardOrdinaryVolume_forcing_le_of_activity_of_reserve_cap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ θ Γ η κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∃ c : ℝ, 0 < c ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ L : ℝ, 1 ≤ R*L →
      let T := (packet7InitialRadius D/2)*L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
        {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
        (ρ A : ℝ), 0 < ρ → 0 < A →
      let ζ := nativeDivisor D g (j+1)
      ζ ≠ 0 →
      let a := ρ*Real.sqrt (‖ζ⁻¹‖/2)
      a+A/4 ≤ A → Γ ≤ (A/4)^2 → a+4*Real.sqrt Γ ≤ A →
      (∀ l k, (labels.directions 0 l k).length ≤ 2) →
      let W (l : I 0) := ∫⁻ x, referencePlanar_steinerWeight (κ+η) (R • x) ∂(U 0 l).variation
      (∀ l, W l < ⊤) →
      let E := ∑' l, ENNReal.ofReal (A^(labels.degree 0 l)*(Real.sqrt R)^(labels.degree 0 l)*
        R^(ordinaryJetOrder (labels.directions 0 l))/R^2)*W l
      ENNReal.ofReal θ*E ≤ 1/2 →
      let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let p m l := nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) ζ U m l -
          nativePositionKineticContacts D g (j+1) m l
      nativeJetFamilyMass (out.degree 0) T κ ρ (R/2) (R/2) (out.directions 0)
        (nativePositionShellRowsT_withContacts labels D g j L U 0 -
          nativePositionShellRowsP labels nativePositionLocalWordLabels D g j U p 0) ≤
        C*ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L)))*E := by
  obtain ⟨θ, Γ, η, κ₀, hθ, hΓ, hη, hηcap, hκ₀, hBudget⟩ := selectedWardOrdinaryPretrimBudget_of_activity_of_reserve_cap P ηmax hηmax
  refine ⟨θ, Γ, η, κ₀, hθ, hΓ, hη, hηcap, hκ₀, ?_⟩
  intro κ hκ hcap
  obtain ⟨κ', c₀, hκ', _, hc₀, C₀, hC₀, hRaw⟩ := hBudget κ hκ hcap
  obtain ⟨C₁, hC₁, hForce⟩ := wardOrdinaryShell_windingMass_le_of_pretrimMass κ κ' hκ hκ'
  let σ₀ := s.val/(4*(1+b*s.val))
  let d := κ'-κ
  let c := min c₀ (d*Real.sqrt σ₀)
  let B := 1+ENNReal.ofReal (Real.exp (2*d))
  have hd : 0 < d := sub_pos.mpr hκ'
  have hσ₀ : 0 < σ₀ := by dsimp only [σ₀]; positivity [s.property, P.hb]
  have hB : B < ⊤ := by dsimp only [B]; finiteness
  refine ⟨C₁*C₀*(1+3*B), ENNReal.mul_lt_top (ENNReal.mul_lt_top hC₁ hC₀) (by finiteness),
    c, lt_min hc₀ (mul_pos hd (Real.sqrt_pos.mpr hσ₀)), ?_⟩
  intro i g j D R hz L hRL T _ _ _ I labels U ρ A hρ hA ζ hζ a hRes hGram hTree hDirs W hW E hSmall out p
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hE : E < ⊤ := by
    by_contra! h
    rw [top_unique h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ).ne'] at hSmall
    exact (not_le_of_gt (by norm_num : (1/2 : ℝ≥0∞) < ⊤)) hSmall
  let w (l : WardOrdinaryPretrimLabel labels) := ENNReal.ofReal
    ((a*Real.sqrt R)^(wardOrdinaryPretrimDegree labels l)*R^(ordinaryJetOrder (wardOrdinaryPretrimDirs labels l)))
  let tor := wardOrdinaryPretrimRow labels (nativePositionShellGeometryT D g j L) U
  let pla := wardOrdinaryPretrimRow labels (nativePositionShellGeometryP D g j) U
  let Δ := ∑' l, w l*∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(tor l-pla l).variation
  let F := ∑' l, w l*∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(pla l).variation
  let t := ENNReal.ofReal (4/R^2)
  let tail := ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L)))
  obtain ⟨hΔ, hF⟩ : t*Δ ≤ C₀*ENNReal.ofReal (Real.exp (-c₀*Real.sqrt (R*L)))*E ∧ t*F ≤ C₀*E :=
    hRaw i g j hz L hRL labels U a A ha hA hRes hGram hTree hDirs hW hSmall
  have ht : t ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < 4/R^2)).ne'
  have hΔfin : Δ < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
    (hΔ.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC₀ ENNReal.ofReal_lt_top) hE)).ne ht
  have hFfin : F < ⊤ := ENNReal.lt_top_of_mul_ne_top_right (hF.trans_lt (ENNReal.mul_lt_top hC₀ hE)).ne ht
  have hTail₀ : ENNReal.ofReal (Real.exp (-c₀*Real.sqrt (R*L))) ≤ tail :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.sqrt_nonneg _)))
  let wind := ENNReal.ofReal (Real.exp (-2*d*Real.sqrt (R*(T/4)))) +
    ENNReal.ofReal (Real.exp (-2*d*(Real.sqrt (R*T/2)-1)))
  have hσ : σ₀ ≤ packet7InitialRadius D/2 := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.1
  have hSide : Real.sqrt σ₀*Real.sqrt (R*L) ≤ Real.sqrt (R*T) := by
    change _ ≤ Real.sqrt (R*((packet7InitialRadius D/2)*L))
    rw [show R*((packet7InitialRadius D/2)*L) = (packet7InitialRadius D/2)*(R*L) by ring,
      Real.sqrt_mul (hσ₀.le.trans hσ)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hσ) (Real.sqrt_nonneg _)
  have hExp : c*Real.sqrt (R*L) ≤ d*Real.sqrt (R*T) := by
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hSide hd.le)
  have hQuarter : 2*Real.sqrt (R*(T/4)) = Real.sqrt (R*T) := by
    rw [show R*(T/4) = R*T/4 by ring, Real.sqrt_div (Fact.out : 0 < R*T).le]
    rw [show Real.sqrt 4 = 2 by norm_num]
    ring
  have hHalf : Real.sqrt (R*T) ≤ 2*Real.sqrt (R*T/2) := by
    have h := Real.sqrt_le_sqrt (show R*T/4 ≤ R*T/2 by linarith [(Fact.out : 0 < R*T).le])
    rw [← hQuarter]
    exact mul_le_mul_of_nonneg_left (by simpa only [show R*(T/4) = R*T/4 by ring] using h) (by norm_num)
  have hW₁ : ENNReal.ofReal (Real.exp (-2*d*Real.sqrt (R*(T/4)))) ≤ tail := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [show -2*d*Real.sqrt (R*(T/4)) = -d*Real.sqrt (R*T) by rw [← hQuarter]; ring]
    linarith
  have hW₂ : ENNReal.ofReal (Real.exp (-2*d*(Real.sqrt (R*T/2)-1))) ≤
      ENNReal.ofReal (Real.exp (2*d))*tail := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [hExp, mul_le_mul_of_nonneg_left hHalf hd.le]
  have hWvol : wind ≤ B*tail := by
    dsimp only [wind, B]
    rw [add_mul, one_mul]
    exact add_le_add hW₁ hW₂
  refine (hForce labels D g j L ρ hρ U hζ hΔfin hFfin).trans ?_
  change C₁*t*(Δ+3*(wind*F)) ≤ (C₁*C₀*(1+3*B))*tail*E
  have aΔ : t*Δ ≤ C₀*tail*E := hΔ.trans (mul_le_mul' (mul_le_mul' le_rfl hTail₀) le_rfl)
  calc
    _ = C₁*((t*Δ)+3*(wind*(t*F))) := by rw [mul_assoc C₁ t, mul_add t]; congr 1; ac_rfl
    _ ≤ C₁*((C₀*tail*E)+3*((B*tail)*(C₀*E))) :=
      mul_le_mul' le_rfl (add_le_add aΔ (mul_le_mul' le_rfl (mul_le_mul' hWvol hF)))
    _ = _ := by simp only [mul_add, add_mul, one_mul, mul_one]; ac_rfl

/-- A common torus shell has uniform input amplification and its
same-input plane comparison gains the signed winding factor. -/
private theorem selectedWardOrdinaryShell_forcedWindingStep_of_reserve_cap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ θ Γ η κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ β C c : ℝ, 0 ≤ β ∧ 0 ≤ C ∧ 0 < c ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (L : ℝ), 1 ≤ R*L →
      let T := (packet7InitialRadius D/2)*L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
        {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U V : NativePositionWords labels)
        (ρ : ℝ), 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      let ζ := nativeDivisor D g (j+1)
      ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 9/8 →
      (∀ l k, (labels.directions 0 l k).length ≤ 2) →
      (∀ l, IsFiniteMeasure (U 0 l).variation) →
      let mass := nativeJetFamilyMass (labels.degree 0) T κ ρ R R (labels.directions 0)
      let plane := nativeJetPlaneFamilyMass (labels.degree 0) (κ+η) ρ R R (labels.directions 0) (V 0)
      ENNReal.ofReal θ*(mass (U 0)+plane) ≤ 1/2 →
      let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      nativeJetFamilyMass (out.degree 0) T κ ρ (R/2) (R/2) (out.directions 0)
        (nativePositionShellRowsT_withContacts labels D g j L U 0 -
          wardOrdinaryPlaneShellWithContacts labels D g j V 0) ≤
        ENNReal.ofReal β * mass (U 0-V 0) +
          ENNReal.ofReal (C*Real.exp (-c*Real.sqrt (R*L)))*plane := by
  obtain ⟨θf, Γf, η, κf, hθf, hΓf, hη, hηcap, hκf, hForce⟩ := selectedWardOrdinaryVolume_forcing_le_of_activity_of_reserve_cap P ηmax hηmax
  obtain ⟨θa, Γa, κa, hθa, hΓa, hκa, hAmp⟩ := selectedWardOrdinaryShell_amplification_le_of_activity P
  let θ := max θf θa
  let Γ := max Γf Γa
  have hθ : 0 < θ := hθf.trans_le (le_max_left ..)
  refine ⟨θ, Γ, η, min κf κa, hθ, hΓf.trans (le_max_left ..), hη, hηcap, lt_min hκf hκa, ?_⟩
  intro κ hκ hCap
  obtain ⟨F, hF, c, hc, hFrc⟩ := hForce κ hκ (hCap.trans (min_le_left ..))
  obtain ⟨B, hB, hAmpl⟩ := hAmp κ hκ (hCap.trans (min_le_right ..))
  refine ⟨B.toReal, F.toReal, c, ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, hc, ?_⟩
  intro i g j D R hz L hRL T _ _ _ I labels U V ρ hρ hRes ζ hζ hDiv hDirs hU mass plane hSmall out
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hRL) hR.le
  have hFin : mass (U 0)+plane < ⊤ := by
    by_contra! h
    rw [top_unique h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ).ne'] at hSmall
    exact (not_le_of_gt (by norm_num : (1/2 : ℝ≥0∞) < ⊤)) hSmall
  let w (l : I 0) := ∫⁻ x, referencePlanar_steinerWeight (κ+η) (R • x) ∂(V 0 l).variation
  have hSlots (l : I 0) : Nonempty (Fin (labels.degree 0 l) ⊕ Fin 0) :=
    ⟨.inl ⟨0, labels.positive 0 l⟩⟩
  have hW (l : I 0) : w l < ⊤ := by
    have hTerm := (ENNReal.le_tsum (f := fun l =>
      ENNReal.ofReal (ρ^(labels.degree 0 l)*(Real.sqrt R)^(labels.degree 0 l)*
        R^(ordinaryJetOrder (labels.directions 0 l))/R^2)*w l) l).trans_lt
      (le_add_self.trans_lt hFin)
    exact ENNReal.lt_top_of_mul_ne_top_right hTerm.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hV (l : I 0) : IsFiniteMeasure (V 0 l).variation := by
    letI : Nonempty (Fin (labels.degree 0 l) ⊕ Fin (0 : Fin 2).val) := hSlots l
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le (κ+η) (by positivity) (R • x)).trans_lt (hW l)
  have hProj : mass (V 0) ≤ plane := by
    have h := nativeJetFamilyMassAt_le_plane (labels.degree 0) hSlots T κ ρ R R hκ.le
      (labels.directions 0) (V 0)
    have hMono : nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
        (labels.directions 0) (V 0) ≤ plane := by
      unfold nativeJetPlaneFamilyMass plane
      refine ENNReal.tsum_le_tsum fun l => mul_le_mul' le_rfl ?_
      letI : Nonempty (Fin (labels.degree 0 l) ⊕ Fin (0 : Fin 2).val) := hSlots l
      exact lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter _ _ (by linarith) _
    exact (by simpa only [mass, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R*T)] using h :
      mass (V 0) ≤ _).trans hMono
  have hRA : 16*Real.sqrt Γa ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γf Γa)) (by norm_num)).trans hRes
  have hRF : 16*Real.sqrt Γf ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left Γf Γa)) (by norm_num)).trans hRes
  have hGram : Γf ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓf)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by nlinarith [Real.sqrt_nonneg Γf]) 2
  have hField : ρ*Real.sqrt (‖ζ⁻¹‖/2) ≤ 3/4*ρ := by
    rw [mul_comm ρ]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_left (by norm_num)).2 (by linarith)) hρ.le
  have hA := hAmpl i g j hz hL labels U V ρ hρ hRA hDiv hDirs hU hV
    ((mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right ..)) (add_le_add le_rfl hProj)).trans hSmall)
  have hS := hFrc i g j hz L hRL labels V ρ ρ hρ hρ hζ (by linarith) hGram
    (by linarith) hDirs hW
    ((mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left ..)) le_add_self).trans hSmall)
  let F₁ (Y : NativePositionWords labels) := nativePositionShellRowsT_withContacts labels D g j L Y 0
  let F₂ := wardOrdinaryPlaneShellWithContacts labels D g j V 0
  have hTri := nativeJetFamilyMass_sub_le (out.degree 0) T κ ρ (R/2) (R/2) (out.directions 0)
    (F₁ U) (F₁ V) F₂
  refine hTri.trans (add_le_add ?_ ?_)
  · rw [ENNReal.ofReal_toReal hB.ne]
    exact hA
  · simpa only [F₁, F₂, wardOrdinaryPlaneShellWithContacts,
      nativeJetPlaneFamilyMass, plane, out, T, R, D, Nat.add_zero, Fin.val_zero, Pi.sub_def,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hF.ne] using hS

/-- Quantitative UV matching to a fixed plane seed supplies the ordinary
mass premise through the moving stop. The shell induction charges the
initial signed difference alongside the per-shell winding defects. -/
theorem selectedWardOrdinaryTrack_prefixMass_of_fixedPlane_of_reserve_cap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ ρ₀ η κ₀ : ℝ, 0 < ρ₀ ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < κ₀ ∧
    ∀ (κ ρ B J θ₀ w₀ : ℝ), 0 < κ → κ ≤ κ₀ → ρ₀ ≤ ρ → 0 ≤ B → 0 ≤ J → 0 < θ₀ → 0 < w₀ →
    ∃ d > 0,
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (L : ℝ) (N : ℕ),
      let D := packet7C3SelectedChart P i
      let a := packet7InitialRadius D
      let T := (a/2)*L
      let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
      Real.pi/(4*a) ≤ L/(2 : ℝ)^N →
      (∀ j < N, 1 ≤ R j*L) → ‖g‖ < d →
      (∀ j ≤ N, ‖nativeStepRatio D g j‖ ≤ 1/201) →
      let base := nativePositionOrdinaryTrackSeedLabels
      ∀ (u : ℝ → NativePositionWords base.2) (seed : NativePositionWords base.2),
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let U j := nativePositionTorusTrack base D g 0 u j L
      let V := wardOrdinarySignedPlaneTrack base D g seed
      let M j := nativeJetFamilyMassAt ((labels j).degree 0) T κ ρ (R j) (R j) ((labels j).directions 0)
      (∀ j ≤ N, nativeJetPlaneFamilyMass ((labels j).degree 0) (κ+η) ρ (R j) (R j)
        ((labels j).directions 0) (V j 0) ≤ ENNReal.ofReal (B*‖g‖)) →
      M 0 (U 0 0-V 0 0) ≤ ENNReal.ofReal (J*‖g‖*Real.exp (-w₀*Real.sqrt L)) →
      ∀ j ≤ N, ENNReal.ofReal θ₀ * M j (U j 0) ≤ ENNReal.ofReal (1/800) := by
  obtain ⟨θ, Γ, η, κ₀, hθ, hΓ, hη, hηcap, hκ₀, hStep⟩ := selectedWardOrdinaryShell_forcedWindingStep_of_reserve_cap P ηmax hηmax
  let ρ₀ := 16*Real.sqrt Γ
  have hρ₀ : 0 < ρ₀ := mul_pos (by norm_num) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))
  refine ⟨ρ₀, η, κ₀, hρ₀, hη, hηcap, hκ₀, ?_⟩
  intro κ ρ B J θ₀ w₀ hκ hCap hρ hB hJ hθ₀ hw₀
  obtain ⟨β, A, w₁, hβ, hA, hw₁, hShell⟩ := hStep κ hκ hCap
  let w := min w₀ w₁
  have hw : 0 < w := lt_min hw₀ hw₁
  obtain ⟨E, hE, hMem⟩ := wardHorizon_ordinaryActivity_of_windingComparison β w hβ hw
  let K := (A*B+J)*E
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let d := min (1/(2*(1+θ)*(1+(B+K+B)))) (1/(800*(1+θ₀)*(1+(B+K))))
  have hd : 0 < d := by dsimp only [d]; positivity
  refine ⟨d, hd, ?_⟩
  intro i g L N D a T R hVolume hActive hg hRatio base u seed labels U V M hPlane hSeed
  have hBase (m : Fin 2) (l : base.1 m) (k : Fin ((base.2.degree m l))) :
      (base.2.directions m l k).length ≤ 2 := Nat.zero_le _
  have hScale := packet7C3SelectedChart_gaussianWidth_mem_compact P i
  have ha : 0 < a := by dsimp only [a]; linarith [hScale.1, hScale.2.1]
  have ha₁ : a ≤ 1 := by dsimp only [a]; linarith [hScale.2.2]
  have hL : 0 < L := by
    have h := (div_pos Real.pi_pos (by positivity : 0 < 4*a)).trans_le hVolume
    simpa only [zero_mul] using (lt_div_iff₀ (by positivity : 0 < (2 : ℝ)^N)).mp h
  have hT : 0 < T := mul_pos (div_pos ha (by norm_num)) hL
  have hR j : 0 < R j := inv_pos.mpr (pow_pos zero_lt_two _)
  let F j := nativeJetPlaneFamilyMass ((labels j).degree 0) (κ+η) ρ (R j) (R j)
    ((labels j).directions 0) (V j 0)
  have hPlane' j (hj : j ≤ N) : nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
      ((labels j).directions 0) (V j 0) ≤ ENNReal.ofReal (B*‖g‖) := by
    refine (show _ ≤ F j from ?_).trans (hPlane j hj)
    unfold F nativeJetPlaneFamilyMass
    refine ENNReal.tsum_le_tsum fun l => mul_le_mul' le_rfl ?_
    letI : Nonempty (Fin ((labels j).degree 0 l) ⊕ Fin (0 : Fin 2).val) := ⟨.inl ⟨0,(labels j).positive 0 l⟩⟩
    exact lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter _ _ (by linarith) _
  have hBudget : ENNReal.ofReal θ * (ENNReal.ofReal ((B+K)*‖g‖)+ENNReal.ofReal (B*‖g‖)) ≤ 1/2 := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hθ.le,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply ENNReal.ofReal_le_ofReal
    have hden : 0 < 2*(1+θ)*(1+(B+K+B)) := by positivity
    have h := (lt_div_iff₀ hden).mp (hg.trans_le (min_le_left ..))
    have hMono : θ*(B+K+B) ≤ (1+θ)*(1+(B+K+B)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have hLe := mul_le_mul_of_nonneg_right hMono (norm_nonneg g)
    nlinarith only [h, hLe]
  have hSize j : R j*L = L/(2 : ℝ)^j := by dsimp only [R]; rw [div_eq_mul_inv, mul_comm]
  have hRec j (hj : j < N)
      (hU : M j (U j 0) ≤ ENNReal.ofReal (B*‖g‖)+ENNReal.ofReal (((A*B*‖g‖)+J*‖g‖)*E)) :
      M (j+1) (U (j+1) 0 - V (j+1) 0) ≤ ENNReal.ofReal β * M j (U j 0 - V j 0) +
        ENNReal.ofReal ((A*B*‖g‖)*Real.exp (-w*Real.sqrt (L/(2 : ℝ)^(j+1)))) := by
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R j*T) := ⟨mul_pos (hR j) hT⟩
    letI : Fact (0 < (R j/2)*T) := ⟨mul_pos (half_pos (hR j)) hT⟩
    let m := nativeJetFamilyMass (m := 0) ((labels j).degree 0) T κ ρ (R j) (R j) ((labels j).directions 0)
    have hm (Y : NativePositionWords (labels j)) : M j (Y 0) = m (Y 0) := by
      simp only [M, m, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R j*T)]
    have hSum : ENNReal.ofReal (B*‖g‖)+ENNReal.ofReal (((A*B*‖g‖)+J*‖g‖)*E) =
        ENNReal.ofReal ((B+K)*‖g‖) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      dsimp only [K]
      congr 1
      ring
    have hM : m (U j 0) ≤ ENNReal.ofReal ((B+K)*‖g‖) := by rwa [← hm, ← hSum]
    have hFinite (l : (nativePositionTrackLabels base j).1 0) : IsFiniteMeasure (U j 0 l).variation := by
      exact isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ (R j) (R j) hκ.le
        (hρ₀.trans_le hρ) (hR j) ((labels j).positive 0 l) ((labels j).directions 0 l) (U j 0 l)
        ((ENNReal.le_tsum l).trans_lt (hM.trans_lt ENNReal.ofReal_lt_top))
    have hζ : nativeDivisor D g (j+1) ≠ 0 := by
      apply ne_zero_of_norm_sub_one_lt_one
      rw [nativeDivisor_eq_one_add_stepRatio, add_sub_cancel_left]
      exact (hRatio (j+1) (Nat.succ_le_of_lt hj)).trans_lt (by norm_num)
    have hInv : ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 9/8 := by
      rw [nativeDivisor_eq_one_add_stepRatio]
      exact (norm_inv_one_add_le_of_small ((hRatio (j+1) (Nat.succ_le_of_lt hj)).trans (by norm_num))).trans (by norm_num)
    have h := hShell i g j ((hRatio j hj.le).trans (by norm_num)) L (hActive j hj) (labels j)
      (U j) (V j) ρ (hρ₀.trans_le hρ) hρ hζ hInv
      (nativePositionTrackLabels_directions_length_le_two base hBase j 0) hFinite
      ((mul_le_mul' le_rfl (add_le_add hM (hPlane j hj.le))).trans hBudget)
    have hNext : R (j+1) = R j/2 := by dsimp only [R]; rw [pow_succ, mul_inv, div_eq_mul_inv]
    have hTU : U (j+1) = nativePositionShellRowsT_withContacts (labels j) D g j L (U j) := by
      let shell (k : ℕ) :=
        haveI : Fact (0 < ((2 : ℝ)^k)⁻¹*T) := ⟨mul_pos (hR k) hT⟩
        nativePositionShellRowsT_withContacts (labels j) D g k L (U j)
      have h0 : U (j+1) = shell (0+j) := by
        change nativePositionTorusTrackShell base D g 0 j L (U j) = _
        unfold nativePositionTorusTrackShell
        exact dite_eq_left hT
      simpa only [Nat.zero_add] using h0
    have hPV : V (j+1) = wardOrdinaryPlaneShellWithContacts (labels j) D g j (V j) := rfl
    have hX : M (j+1) (U (j+1) 0-V (j+1) 0) ≤
        ENNReal.ofReal β * M j (U j 0-V j 0) + ENNReal.ofReal (A*Real.exp (-w₁*Real.sqrt (R j*L)))*F j := by
      simp only [M, hNext, hTU, hPV, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R j*T),
        dite_eq_left (Fact.out : 0 < (R j/2)*T)]
      exact h
    refine hX.trans (add_le_add le_rfl ?_)
    have hx : L/(2 : ℝ)^(j+1) ≤ R j*L := by rw [hSize]; gcongr <;> linarith
    have hExp : Real.exp (-w₁*Real.sqrt (R j*L)) ≤
        Real.exp (-w*Real.sqrt (L/(2 : ℝ)^(j+1))) := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul (min_le_right ..) (Real.sqrt_le_sqrt hx) (Real.sqrt_nonneg _) hw₁.le
    calc
      _ ≤ ENNReal.ofReal (A*Real.exp (-w₁*Real.sqrt (R j*L)))*ENNReal.ofReal (B*‖g‖) :=
        mul_le_mul' le_rfl (hPlane j hj.le)
      _ = ENNReal.ofReal ((A*B*‖g‖)*Real.exp (-w₁*Real.sqrt (R j*L))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hExp (by positivity))
  have hSeed' : M 0 (U 0 0-V 0 0) ≤ ENNReal.ofReal (J*‖g‖*Real.exp (-w*Real.sqrt L)) := by
    apply hSeed.trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (min_le_left ..) (Real.sqrt_nonneg _)
  have h := hMem a L κ ρ (A*B*‖g‖) (J*‖g‖) (B*‖g‖) ha ha₁ hκ.le (by positivity)
    (by positivity) N hVolume labels U V hPlane' hSeed' hRec
  intro j hj
  have hTrack := (h j hj).2
  have he : ((A*B*‖g‖)+J*‖g‖)*E = K*‖g‖ := by dsimp only [K]; ring
  rw [he, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul] at hTrack
  refine (mul_le_mul' le_rfl hTrack).trans ?_
  rw [← ENNReal.ofReal_mul hθ₀.le]
  apply ENNReal.ofReal_le_ofReal
  have hden : 0 < 800*(1+θ₀)*(1+(B+K)) := by positivity
  have hSmall := (lt_div_iff₀ hden).mp (hg.trans_le (min_le_right ..))
  have hCoeff : θ₀*(B+K) ≤ (1+θ₀)*(1+(B+K)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hLe := mul_le_mul_of_nonneg_right hCoeff (norm_nonneg g)
  nlinarith only [hSmall, hLe]

end TiltedIsing.Impl.RG.Weak51.WardMerger
