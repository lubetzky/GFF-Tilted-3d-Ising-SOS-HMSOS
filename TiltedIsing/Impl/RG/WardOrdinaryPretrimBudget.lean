-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryPretrimOrderSum
public import TiltedIsing.Impl.RG.WardOrdinaryUnaryPretrimWinding
public import TiltedIsing.Impl.RG.WardPlanePretrimSeries
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

private theorem ordinaryPretrim_areaWeight (R a : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (f k : ℕ) :
    ENNReal.ofReal (4/R^2)*ENNReal.ofReal ((a*Real.sqrt R)^f*R^k) =
      4*ENNReal.ofReal (a^f*(Real.sqrt R)^f*R^k/R^2) := by
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4/R^2),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
  congr 1
  rw [mul_pow]
  ring

/-- The actual pretrim rows have area-normalized signed winding and
absolute planar budgets. The single-vertex and positive-order terms
use the same input field and spatial reserve. -/
theorem selectedWardOrdinaryPretrimBudget_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ η κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < η ∧ 0 < κ₀ ∧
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
  obtain ⟨θw, Γw, Cw, ηw, cw, kw, hθw, hΓw, _, hηw, hcw, hkw, hWind⟩ :=
    selectedWardOrdinaryWindingSeries_pretrimMass_le P
  obtain ⟨Γu, Cu, ηu, cu, ku, _, hCu, hηu, hcu, hku, hUnary⟩ :=
    selectedWardOrdinaryUnaryPretrim_winding_le P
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
  refine ⟨θ, Γ, η, cap, hθ, hΓ, hη, hCap, ?_⟩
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

end TiltedIsing.Impl.RG.Weak51.WardMerger
