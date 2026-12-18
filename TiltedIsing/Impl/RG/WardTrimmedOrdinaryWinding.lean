-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryWindingSeries
public import TiltedIsing.Impl.RG.WardPretrimWinding
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The common raw retained rows of one ordinary ordered tuple. -/
@[expose] noncomputable def nativePositionOrdinaryTupleRows
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (geom : NativePositionShellGeometry) (U : NativePositionWords labels)
    {r : ℕ} (p : NativePositionShellTuple I 0 r)
    (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i)) (fun i => labels.colors _ (p i))) :=
  K.coefficient geom 0 (fun i => labels.directions _ (p i)) nativePositionTupleSource
    (fun i => U _ (p i)) (fun _ => 1) (((r+1 : ℕ) : ℂ)⁻¹)

/-- The normalized Taylor-branch variation of the signed defect of an
ordinary ordered tuple with the same input on the torus and plane. -/
@[expose] noncomputable def nativePositionOrdinaryTrimmedWindingTupleMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L κ ρ : ℝ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹*((packet7InitialRadius D/2)*L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2)*((packet7InitialRadius D/2)*L))]
    (U : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 0 r) : ℝ≥0∞ :=
  let R := ((2 : ℝ)^j)⁻¹
  let T := (packet7InitialRadius D/2)*L
  let trim (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i)) (fun i => labels.colors _ (p i))) :=
    K.trim (fun i => labels.directions _ (p i)) (by decide : (0 : ℕ) ≤ 1)
  let tor := nativePositionOrdinaryTupleRows labels (nativePositionShellGeometryT D g j L) U p
  let pla := nativePositionOrdinaryTupleRows labels (nativePositionShellGeometryP D g j) U p
  let ζ := nativeDivisor D g (j+1)
  nativeJetFamilyMass (fun b : NativePositionTrimFamilyLabel trim => b.1.degree)
    T κ ρ (R/2) (R/2) (fun b => (trim b.1).directions b.2)
    (nativePositionTrimFamily trim (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _))) ζ tor -
      nativePositionTrimFamily trim nativePositionTrimGeometryP ζ pla)

/-- The planar absolute pretrim price of an ordinary tuple at the
larger spatial exponent used by its finite-volume comparison. -/
@[expose] noncomputable def nativePositionOrdinaryPlanePretrimTupleMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ' a : ℝ)
    (U : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 0 r) : ℝ≥0∞ :=
  let R := ((2 : ℝ)^j)⁻¹
  let dirs (i : Fin (r+1)) := labels.directions _ (p i)
  let pla := nativePositionOrdinaryTupleRows labels (nativePositionShellGeometryP D g j) U p
  ENNReal.ofReal (4/R^2) *
    (∑' K, ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
      (∫⁻ z, referencePlanar_steinerWeight κ' (R • z) ∂(pla K).variation))

/-- Summing the positive-order ordinary Wick branches preserves the
winding rate under the pretrim signed and planar absolute budgets. -/
theorem wardTrimmedOrdinaryWindingSeries_le_of_pretrim
    (κ κ' : ℝ) (hκ : 0 < κ) (hκ' : κ < κ') :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L ρ : ℝ),
      let R := ((2 : ℝ)^j)⁻¹
      let T := (packet7InitialRadius D/2)*L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)], 0 ≤ ρ →
      ∀ (U : NativePositionWords labels),
      let tor {r} (p : NativePositionShellTuple I 0 r) :=
        nativePositionOrdinaryTupleRows labels (nativePositionShellGeometryT D g j L) U p
      let pla {r} (p : NativePositionShellTuple I 0 r) :=
        nativePositionOrdinaryTupleRows labels (nativePositionShellGeometryP D g j) U p
      (∀ {r} (p : NativePositionShellTuple I 0 (r+1)) K,
        (∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(tor p K).variation) < ⊤ ∧
        (∫⁻ z, referencePlanar_steinerWeight κ' (R • z) ∂(pla p K).variation) < ⊤) →
      let a := ρ * Real.sqrt (‖(nativeDivisor D g (j+1))⁻¹‖ / 2)
      let wind := ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (R*T)))
      (∑' n : ℕ, ∑' h : I 0, ∑' p : Fin (n+1) → I 0,
        nativePositionOrdinaryTrimmedWindingTupleMass labels D g j L κ ρ U (nativePositionRootedTuple h p)) ≤
        C * (∑' n : ℕ, ∑' h : I 0, ∑' p : Fin (n+1) → I 0,
          nativePositionOrdinaryWindingTupleMass labels D g j L κ a U (nativePositionRootedTuple h p)) +
        C * (wind * ∑' n : ℕ, ∑' h : I 0, ∑' p : Fin (n+1) → I 0,
          nativePositionOrdinaryPlanePretrimTupleMass labels D g j κ' a U (nativePositionRootedTuple h p)) := by
  classical
  obtain ⟨C, hC, hTrim⟩ := wardTrimFamily_windingMass_le_of_pretrim κ κ' hκ hκ'
  refine ⟨C, hC, ?_⟩
  intro I labels D g j L ρ R T _ _ _ hρ U tor pla hFinite a wind
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let tr {r} (p : NativePositionShellTuple I 0 r) :=
    nativePositionOrdinaryTrimmedWindingTupleMass labels D g j L κ ρ U p
  let raw {r} (p : NativePositionShellTuple I 0 r) :=
    nativePositionOrdinaryWindingTupleMass labels D g j L κ a U p
  let plane {r} (p : NativePositionShellTuple I 0 r) :=
    nativePositionOrdinaryPlanePretrimTupleMass labels D g j κ' a U p
  have hEach (n : ℕ) (p : NativePositionShellTuple I 0 (n+1)) :
      tr p ≤ C*raw p + (C*wind)*plane p := by
    let dirs (i : Fin (n+1+1)) := labels.directions _ (p i)
    let trim (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i))) := K.trim dirs (by decide : (0 : ℕ) ≤ 1)
    have hSlots (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i))) : Nonempty (Fin K.degree ⊕ Fin 0) := ⟨.inl ⟨0,K.degree_pos⟩⟩
    letI : ∀ K, IsFiniteMeasure (tor p K).variation := by
      intro K
      letI : Nonempty (Fin K.degree ⊕ Fin (0 : Fin 2).val) := hSlots K
      constructor
      rw [← lintegral_one]
      exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ.le _).trans_lt
        (hFinite p K).1
    letI : ∀ K, IsFiniteMeasure (pla p K).variation := by
      intro K
      letI : Nonempty (Fin K.degree ⊕ Fin (0 : Fin 2).val) := hSlots K
      constructor
      rw [← lintegral_one]
      exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ' (hκ.trans hκ').le _).trans_lt
        (hFinite p K).2
    have h := hTrim (m := (0 : Fin 2).val) trim (fun K => K.degree_even) hSlots T R ρ hR hρ (nativeDivisor D g (j+1))
      (tor p) (pla p) (fun K => (hFinite p K).1) (fun K => (hFinite p K).2)
    let w (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i))) :=
      ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs)))
    let x := ∑' K, w K * ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(tor p K-pla p K).variation
    let y := ∑' K, w K * ∫⁻ z, referencePlanar_steinerWeight κ' (R • z) ∂(pla p K).variation
    have ht : tr p ≤ C*ENNReal.ofReal (4/R^2)*(x+wind*y) := by
      have hCoeff : ENNReal.ofReal (4/R^2*R^(0 : Fin 2).val) = ENNReal.ofReal (4/R^2) := by
        simp only [Fin.val_zero, pow_zero, mul_one]
      rw [hCoeff] at h
      convert h using 1
      unfold tr nativePositionOrdinaryTrimmedWindingTupleMass
      rfl
    have hArea : ENNReal.ofReal (4/R^2) ≤ ENNReal.ofReal (32/R^2) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
    calc
      _ ≤ _ := ht
      _ = C*(ENNReal.ofReal (4/R^2)*x) + (C*wind)*(ENNReal.ofReal (4/R^2)*y) := by rw [mul_add]; ac_rfl
      _ ≤ _ := add_le_add (mul_le_mul' le_rfl (mul_le_mul' hArea le_rfl)) le_rfl
  refine (ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun h => ENNReal.tsum_le_tsum fun p =>
    hEach n (nativePositionRootedTuple h p)).trans_eq ?_
  simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left]
  rw [mul_assoc]

end TiltedIsing.Impl.RG.Weak51.WardMerger
