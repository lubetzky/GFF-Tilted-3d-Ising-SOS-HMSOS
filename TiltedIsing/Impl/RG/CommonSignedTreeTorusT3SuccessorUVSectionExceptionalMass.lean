-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeQuartetColdCap
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionFieldLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSlottedAlternation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTorusChartAbsorb
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionSystoleDecay
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong
import Mathlib.Tactic

/-! # Exceptional section histories and the slotted chart-mass adapter -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local notation "J[" T "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- A section length can be undefined only when at least one original owner is an oversized
ordinary pattern. In the empty-source carrier there is no free-edge owner. -/
theorem uvSectionExceptional_none_imp_largeOwner
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord) {k d : ℕ}
    (σ : Equiv.Perm (Fin d)) (h : UVNativeFieldHistory T k)
    (hNone : uvSectionFieldLength D hT root σ h = none) :
    ∃ i : Fin (k+1), ∃ P : RGTorusPattern T,
      h.val.1 i = .inl P ∧ D.cstar * (T.scale : ℝ) ≤ (rgTorusPatternSize P : ℝ) := by
  classical
  unfold uvSectionFieldLength at hNone
  dsimp only at hNone
  by_cases hAll : ∀ i : Fin (k+1),
      (uvNativeUnaryPrimitiveLength D hT (J := J[T]) (h.val.1 i)).isSome
  · simp only [ite_eq_left hAll] at hNone
    cases hNone
  · obtain ⟨i, hi⟩ := not_forall.mp hAll
    rcases hp : h.val.1 i with P | e
    · refine ⟨i, P, hp, ?_⟩
      by_contra hn
      have hs : (rgTorusPatternSize P : ℝ) < D.cstar * (T.scale : ℝ) := lt_of_not_ge hn
      have hsome : (uvNativeUnaryPrimitiveLength D hT (J := J[T]) (.inl P)).isSome := by
        simp [uvNativeUnaryPrimitiveLength, hs]
      exact hi (by simpa [hp] using hsome)
    · have he : e.val ∈ Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
          (∅ : Finset CoefficientRgEdge) := e.property
      simp at he

/-- The exceptional tuple mass is exponentially suppressed by the original owner-size reserve.
The premise is the full reserved absolute mass on the unrestricted tuple carrier; it is the input
provided by the tagged native history-mass estimate. -/
theorem uvSectionExceptionalTupleMass_tsum_le_of_sizeReserve
    {T : RGTorusShape} {τ : ℝ}
    (A : Type*) (arity : A → ℕ)
    (primitive : (a : A) → Fin (arity a) → TorusFirstTreesInput T J[T])
    (len : A → Option ℝ) (mass : A → ℝ≥0∞) {η : ℝ} (hη : 0 ≤ η) (B : ℝ≥0∞)
    (hNoneLarge : ∀ a, len a = none →
      ∃ i, τ * (T.scale : ℝ) ≤ vacuumTorusInputSize (primitive a i))
    (hReserve : ∑' a, (∏ i, ENNReal.ofReal
      (Real.exp (η * vacuumTorusInputSize (primitive a i)))) * mass a ≤ B) :
    (∑' a : {a // len a = none}, mass a.val) ≤
      ENNReal.ofReal (Real.exp (-η * (τ * (T.scale : ℝ)))) * B := by
  classical
  let large : A → Prop := fun a => ∃ i, τ * (T.scale : ℝ) ≤ vacuumTorusInputSize (primitive a i)
  have hcap : (∑' a, (∏ i, ENNReal.ofReal
      (Real.exp (η * vacuumTorusInputSize (primitive a i)))) * mass a) ≤ B := hReserve
  have hlarge := uvNativeTuple_exceptionalMass_le_of_sizeReserve arity primitive hη mass B
    (τ := τ) hcap
  let incl (a : {a : A // len a = none}) : {a : A // large a} :=
    ⟨a.val, hNoneLarge a.val a.property⟩
  have hincl : Function.Injective incl := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun x : {a : A // large a} => x.val) hab
  exact (ENNReal.tsum_comp_le_tsum_of_injective hincl (fun a => mass a.val)).trans hlarge

/-- The reserved mass of actual `none`-length section histories is charged by the same
oversized-owner class as the all-arity theorem. The tuple carrier is unrestricted, so `.inr`
inputs are accounted for if the source set is later enlarged; in the current empty-source carrier
the local implication rules them out. -/
abbrev uvSectionNativeTupleCarrier {T : RGTorusShape} :=
  Σ k : ℕ, Σ P : Fin (k+1) → TorusFirstTreesInput T J[T],
    {h : UVNativeTupleHistory P // 0 < h.degree}

theorem uvSectionExceptionalFieldMass_tsum_le_of_sizeReserve
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord)
    (σ : ∀ j : uvSectionNativeTupleCarrier (T := T),
      Equiv.Perm (Fin j.2.2.val.degree))
    (mass : uvSectionNativeTupleCarrier (T := T) → ℝ≥0∞) {η : ℝ}
    (hη : 0 ≤ η) (B : ℝ≥0∞)
    (hReserve : ∑' j, (∏ i, ENNReal.ofReal (Real.exp
      (η * vacuumTorusInputSize (j.2.1 i)))) * mass j ≤ B) :
    (∑' j : {j : uvSectionNativeTupleCarrier (T := T) //
      uvSectionFieldLength D hT root (σ j) (uvFieldHistoryOfTree j.2.2.val) = none},
      mass j.val) ≤ ENNReal.ofReal (Real.exp (-η * (D.cstar * (T.scale : ℝ)))) * B := by
  let len (j : uvSectionNativeTupleCarrier (T := T)) :=
    uvSectionFieldLength D hT root (σ j) (uvFieldHistoryOfTree j.2.2.val)
  have hNoneLarge (j : uvSectionNativeTupleCarrier (T := T)) (hn : len j = none) :
      ∃ i, D.cstar * (T.scale : ℝ) ≤ vacuumTorusInputSize (j.2.1 i) := by
    obtain ⟨i, P, hp, hs⟩ := uvSectionExceptional_none_imp_largeOwner D hT root (σ j)
      (uvFieldHistoryOfTree j.2.2.val) hn
    have hp' : j.2.1 i = .inl P := hp
    refine ⟨i, ?_⟩
    rw [hp']
    simpa [vacuumTorusInputSize] using hs
  simpa only [len] using uvSectionExceptionalTupleMass_tsum_le_of_sizeReserve
    (T := T) (τ := D.cstar) (A := uvSectionNativeTupleCarrier (T := T))
    (arity := fun j => j.1+1) (primitive := fun j i => j.2.1 i) len mass hη B hNoneLarge hReserve

/-- The all-arity size reserve absorbs the torus chart exponential while retaining half of its
exceptional decay. This is the scale condition from `uvOversize_decay_of_admissible` with the
reserve exponent split evenly between chart growth and the remaining mass penalty. -/
theorem uvSectionExceptional_chartExponent_le_of_oversizeReserve
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {Hs sc sMax η κc a : ℝ} (hShape : D.shapeConstant ≤ Hs) (hHs : 0 < Hs)
    (hsc : 0 ≤ sc) (hscMax : sc ≤ sMax) (hη : 0 < η) (hκc : 0 ≤ κc)
    (hκa : κc * Real.sqrt (48 * Hs ^ 2) ≤ a / 2) (ha : 0 ≤ a)
    (hscale : (a / 2) ^ 2 * sMax * Hs /
      (4 * ((η / 2) * D.cstar) ^ 2) ≤ (T.scale : ℝ)) :
    Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ)))) *
      Real.exp (-η * (D.cstar * (T.scale : ℝ))) ≤
        Real.exp (-(η / 2) * (D.cstar * (T.scale : ℝ))) := by
  let R := vacuumTreeSystole T / 4
  have hR : (T.scale : ℝ) / (24 * Hs) ≤ R := by
    exact (vacuumTreeSystole_quarter_ge D hT hShape).trans
      (by dsimp [R]; exact le_rfl)
  have hAbs := uvChartExponent_absorb_torus hHs hκc hsc
    (D := 2 * Hs * (T.scale : ℝ)) le_rfl hR hκa
  have hChart : Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ)))) ≤
      Real.exp ((a / 2) * Real.sqrt (sc * R)) := by
    have hcancel : Real.exp (-(a * Real.sqrt (sc * R))) *
        Real.exp (a * Real.sqrt (sc * R)) = 1 := by
      rw [← Real.exp_add]
      simp
    have hmul := mul_le_mul_of_nonneg_right hAbs
      (Real.exp_nonneg (a * Real.sqrt (sc * R)))
    calc
      _ = Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ)))) *
          (Real.exp (-(a * Real.sqrt (sc * R))) * Real.exp (a * Real.sqrt (sc * R))) := by
        rw [hcancel, mul_one]
      _ = (Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ)))) *
          Real.exp (-(a * Real.sqrt (sc * R)))) *
            Real.exp (a * Real.sqrt (sc * R)) := by ring
      _ ≤ Real.exp (-((a / 2) * Real.sqrt (sc * R))) *
          Real.exp (a * Real.sqrt (sc * R)) := hmul
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hSize := uvOversize_decay_of_admissible D hT hShape (by positivity : 0 ≤ a / 2)
    hsc hscMax (half_pos hη) hscale
  have hChart' : Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ)))) ≤
      Real.exp ((η / 2) * (D.cstar * (T.scale : ℝ))) :=
    hChart.trans (Real.exp_le_exp.mpr hSize)
  calc
    _ ≤ Real.exp ((η / 2) * (D.cstar * (T.scale : ℝ))) *
        Real.exp (-η * (D.cstar * (T.scale : ℝ))) :=
      mul_le_mul_of_nonneg_right hChart' (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The output shape of the slotted long-window chain, with arbitrary per-degree pinned budgets.
The budgets are the place to insert the exceptional pinned-row estimate; this lemma performs the
signed permutation and `finiteVolumeJetChartWeight` bookkeeping. -/
theorem uvSectionExceptional_chartMass_tsum_le_of_pinnedBudgets
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (hτ : ∀ w x, ‖G.flavorTwist D w x‖ = 1)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (W : (n : ℕ) → Fin (n+2) → (Fin (n+2) → JetLeg × Q[T]) → ℂ)
    (B : ℕ → ℝ) (hB : ∀ n i,
      (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
        uvChartWordWeight (torusFirstStepModePeriodLattice T) κ s z * ‖W n i z‖ else 0) ≤ B n) :
    (∑' n : ℕ, ENNReal.ofReal
      (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Q[T],
        finiteVolumeJetChartWeight (torusFirstStepModePeriodLattice T) κ ρ s ⟨n, α, q⟩ *
          ‖(∑ σ : Equiv.Perm (Fin (n+2)), (σ.sign : ℂ) *
              W n (σ.symm 0) ((fun i => (α i, (Fin.cons 0 q : Fin (n+2) → Q[T]) i)) ∘ σ)) /
            ∏ j : Fin (n+1), finiteVolumeBBFLegGauge (torusFirstStepModePeriodLattice T)
              (G.flavorTwist D) (α j.succ).1 (q j)‖)) ≤
      ∑' n : ℕ, ENNReal.ofReal
        (ρ ^ (n+2) * s ^ (((n+2 : ℕ) : ℝ) / 2 - 2) * B n) := by
  refine ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
  exact uvSlottedAlt_chartMass_le G D hτ κ ρ s hρ hs n (W n) (hB n)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
