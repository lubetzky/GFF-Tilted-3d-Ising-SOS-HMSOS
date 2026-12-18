-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardGeometricTupleWinding
public import TiltedIsing.Impl.RG.WardWindingOrderSum
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The area-normalized signed Wick defect of one ordinary tuple before
the Taylor branches and contacts are formed. -/
@[expose] noncomputable def nativePositionOrdinaryWindingTupleMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L κ a : ℝ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹*((packet7InitialRadius D/2)*L))]
    (U : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 0 r) : ℝ≥0∞ :=
  let R := ((2 : ℝ)^j)⁻¹
  let T := (packet7InitialRadius D/2)*L
  let f (i : Fin (r+1)) := labels.degree _ (p i)
  let β (i : Fin (r+1)) := labels.colors _ (p i)
  let dirs (i : Fin (r+1)) := labels.directions _ (p i)
  let orderFactor := ((r+1 : ℕ) : ℂ)⁻¹
  let diff (K : NativePositionRetainedSubset f β) :=
    K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs nativePositionTupleSource
      (fun i => U _ (p i)) (fun _ => 1) orderFactor -
    K.coefficient (nativePositionShellGeometryP D g j) 0 dirs nativePositionTupleSource
      (fun i => U _ (p i)) (fun _ => 1) orderFactor
  ENNReal.ofReal (32/R^2) *
    (∑' K, ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
      (∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(diff K).variation))

/-- The signed positive-order pretrim defects are summable at each
active shell with a single volume tail and a uniform activity cap. -/
theorem selectedWardOrdinaryWindingSeries_pretrimMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ C η c κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < C ∧ 0 < η ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ (L : ℝ), 1 ≤ R*L →
        let T := (packet7InitialRadius D/2)*L
        ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
          (a A : ℝ), 0 ≤ a → a+4*Real.sqrt Γ ≤ A →
        (∀ l k, (labels.directions 0 l k).length ≤ 2) →
        let W (l : I 0) := ∫⁻ y, referencePlanar_steinerWeight (κ+η) (R • y) ∂(U 0 l).variation
        (∀ l, W l < ⊤) →
        let e (l : I 0) := ENNReal.ofReal (A^(labels.degree 0 l) * (Real.sqrt R)^(labels.degree 0 l) *
          R^(ordinaryJetOrder (labels.directions 0 l)) / R^2) * W l
        ENNReal.ofReal θ*(∑' l, e l) ≤ 1/2 →
        (∑' n : ℕ, ∑' h : I 0, ∑' p : Fin (n+1) → I 0,
          nativePositionOrdinaryWindingTupleMass labels D g j L κ a U (nativePositionRootedTuple h p)) ≤
          (128 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L))) *
            (2+ENNReal.ofReal C) * ENNReal.ofReal θ * (∑' l, e l)^2 := by
  classical
  obtain ⟨θ, Γ, C, η, c, κ₀, hθ, hΓ, hC, hη, hc, hκ₀, hTuple⟩ :=
    selectedWardConnectedTuple_signedWinding_geometricMass P
  refine ⟨θ, Γ, C, η, c, κ₀, hθ, hΓ, hC, hη, hc, hκ₀, ?_⟩
  intro i g j D R hz L hrL T _ _ κ hκ hcap I labels U a A ha hReserve hDirs W hW e hSmall
  let mass (n : ℕ) (h : I 0) (p : Fin (n+1) → I 0) :=
    nativePositionOrdinaryWindingTupleMass labels D g j L κ a U (nativePositionRootedTuple h p)
  let F := (32 : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L)))
  have hTupleMass (n : ℕ) (h : I 0) (p : Fin (n+1) → I 0) :
      mass n h p ≤ F*(2*(n+1 : ℝ≥0∞)+ENNReal.ofReal C)*ENNReal.ofReal θ^(n+1)*e h*
        ∏ i, e (p i) := by
    let r := n+1
    let q : NativePositionShellTuple I 0 r := nativePositionRootedTuple h p
    let f (l : Fin (r+1)) := labels.degree _ (q l)
    let β (l : Fin (r+1)) := labels.colors _ (q l)
    let dirs (l : Fin (r+1)) := labels.directions _ (q l)
    let src (l : Fin (r+1)) := (nativePositionTupleSector 0 l).val
    let keep : Fin (0 : Fin 2).val ≃ Σ l, Fin (src l) :=
      Equiv.ofBijective _ (nativePositionTupleSource_bijective 0 r)
    have hInputs (l : Fin (r+1)) :
        (∫⁻ y, referencePlanar_steinerWeight (κ+η) (R • y) ∂(U _ (q l)).variation) < ⊤ :=
      Fin.cases (hW h) (fun k => hW (p k)) l
    have hDirs' (l : Fin (r+1)) (k : Fin (f l)) : (dirs l k).length ≤ 2 := by
      revert k
      exact Fin.cases (hDirs h) (fun k => hDirs (p k)) l
    have hSlots (l : Fin (r+1)) : Nonempty (Fin (f l) ⊕ Fin (src l)) :=
      ⟨.inl ⟨0, labels.positive _ (q l)⟩⟩
    haveI (l : Fin (r+1)) : IsFiniteMeasure (U _ (q l)).variation := by
      let := hSlots l
      constructor
      rw [← lintegral_one]
      exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le (κ+η)
        (by positivity) (R • x)).trans_lt (hInputs l)
    let orderFactor : ℂ := ((r+1 : ℕ) : ℂ)⁻¹
    have hFactor : ‖orderFactor‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      simp only [orderFactor, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))
    let price (l : Fin (r+1)) :=
      ENNReal.ofReal (A^(f l) * (Real.sqrt R)^(f l) *
        R^(ordinaryJetOrder (dirs l)+src l)/R^2) *
        (‖(1 : ℂ)^(f l/2)‖ₑ *
          ∫⁻ y, referencePlanar_steinerWeight (κ+η) (R • y) ∂(U _ (q l)).variation)
    have hOne (l : Fin (r+1)) : price l = e (Fin.cases h p l) := by
      refine Fin.cases ?_ (fun k => ?_) l
      · simp only [price, q, nativePositionRootedTuple, f, dirs, src,
          nativePositionTupleSector, Fin.val_zero, Nat.add_zero, one_pow, enorm_one, one_mul, e, W]
        rfl
      · simp only [price, q, nativePositionRootedTuple, f, dirs, src,
          nativePositionTupleSector, Fin.val_zero, Nat.add_zero, one_pow, enorm_one, one_mul, e, W]
        rfl
    have hBound := hTuple i g j hz L hrL κ hκ hcap β (Nat.succ_pos n) 0 dirs
      hDirs' keep (fun _ => 1) orderFactor a A ha hReserve (fun l => U _ (q l)) hInputs hSlots
    change _ ≤ F*(2*(r : ℝ≥0∞)+ENNReal.ofReal C)*‖orderFactor‖ₑ*ENNReal.ofReal θ^r*
      ∏ l, price l at hBound
    have hProd : (∏ l, price l) = e h * ∏ k, e (p k) := by
      rw [Fin.prod_univ_succ, hOne 0]
      congr 1
      apply Finset.prod_congr rfl
      intro k _
      exact hOne k.succ
    have hScale : ENNReal.ofReal (32/R^2*R^(0 : Fin 2).val) = ENNReal.ofReal (32/R^2) := by
      simp only [Fin.val_zero, pow_zero, mul_one]
    rw [hProd, hScale] at hBound
    change mass n h p ≤ F*(2*(r : ℝ≥0∞)+ENNReal.ofReal C)*‖orderFactor‖ₑ*ENNReal.ofReal θ^r*
      (e h * ∏ k, e (p k)) at hBound
    exact hBound.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hFactor) le_rfl) le_rfl).trans_eq
      (by simp only [mul_one, r, Nat.cast_add, Nat.cast_one, mul_assoc]))
  refine (wardWinding_orderSum_le_of_tupleMass e e (ENNReal.ofReal θ) (ENNReal.ofReal C) F
    hSmall mass hTupleMass).trans_eq ?_
  dsimp only [F]
  rw [pow_two, ← mul_assoc 4, show (4 : ℝ≥0∞)*32 = 128 by norm_num]
  ac_rfl

end TiltedIsing.Impl.RG.Weak51.WardMerger
