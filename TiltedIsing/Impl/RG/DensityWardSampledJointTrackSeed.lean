-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardSampledJointWords
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingSymmetry
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthTrack
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrackTerminal
import TiltedIsing.Impl.RG.DensityTransferJointSeedPropagation
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter Finset MeasureTheory Set
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open Weak51.FiniteWindow TwoRun PlaneContract
open scoped ENNReal Topology

/-- The joint UV words supply a weighted initial family for the
ordinary receiving track. The opposite transfers give a neutral
projected mark, and its signed read retains both source slots. -/
theorem wardJointTrackSeed_of_weightedMaskedRead
    (window : Window) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (C : ℂ)
    (B : ℝ≥0∞) (hB : B ≠ ⊤) :
    let D := window.D
    let L := window.L
    let c := packet7InitialRadius D
    let T := c/2*L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) window.pos⟩
    let Q := nativeReceivingLowModeProjection c L 0
    let I := Σ f : {f : ℕ // 2 ≤ f ∧ Even f}, Fin f.val → Bool × Bool
    ∀ (U : (l : I) → VectorMeasure ((Fin l.1.val ⊕ Fin 2) → ℝ × ℝ) ℂ)
      (H : (ℤ × ℤ) → Alg (irDim c L)),
    (∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then ENNReal.ofReal (ρ^f) * ∑ β, ∫⁻ x,
        referenceUV_torusSteinerWeight T κ x ∂(U ⟨⟨f,hf⟩,β⟩).variation else 0) ≤ B →
    (∀ n u, HasSum (fun l => (basis _).coord u (Q (C •
      finiteWindowTransferWord window l.2 (fun _ => []) ![n,-n] (U l))))
      ((basis _).coord u (Q (H n)))) →
    ∃ words : I → NativeEarlierJoinWord 2,
      nativeEarlierJoinFamilyMass words T κ ρ 1 ≤ ‖C‖ₑ * B ∧
      ∀ n, parityMap _ (Q (H n)) = Q (H n) ∧
        (∀ z, nativeOrdinaryTranslate c L T z (Q (H n)) = Q (H n)) ∧
        ∀ u, HasSum (fun l => (basis _).coord u (Q (earlierJoinEval window ![n,-n] (words l))))
          ((basis _).coord u (Q (Q (H n)))) := by
  classical
  intro D L c T Q I U H hBudget hRead
  let hT : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) window.pos⟩
  let hRT : Fact (0 < (1 : ℝ)*T) := ⟨by simpa only [one_mul] using hT.out⟩
  let words (l : I) : NativeEarlierJoinWord 2 :=
    ⟨l.1.val, l.2, fun _ => [], l.1.property.2, zero_lt_two.trans_le l.1.property.1,
      fun _ => Nat.zero_le _, C • U l⟩
  let mass (l : I) := nativeJetMass T κ ρ 1 1 (fun _ => []) (U l)
  have hMass : (∑' l : I, mass l) ≤ B := by
    rw [ENNReal.tsum_sigma']
    let valid : Set ℕ := {f | 2 ≤ f ∧ Even f}
    let bound (f : ℕ) := if hf : 2 ≤ f ∧ Even f then ∑ β, mass ⟨⟨f,hf⟩, β⟩ else 0
    have hSum : (∑' f : ↥valid, ∑' β, mass ⟨f,β⟩) = ∑' f : ℕ, bound f := by
      simp only [tsum_fintype]
      have hEq (f : ↥valid) : (∑ β, mass ⟨f,β⟩) = bound f := by
        have hf : 2 ≤ f.val ∧ Even f.val := f.property
        dsimp only [bound]
        rw [dite_eq_left hf]
        cases f
        rfl
      simp only [hEq]
      rw [tsum_subtype valid]
      exact tsum_congr fun f => by
        by_cases hf : 2 ≤ f ∧ Even f
        · rw [Set.indicator_of_mem (show f ∈ valid from hf)]
        · rw [Set.indicator_of_notMem (show f ∉ valid from hf)]
          dsimp only [bound]
          rw [dite_eq_right hf]
    change (∑' f : ↥valid, ∑' β, mass ⟨f,β⟩) ≤ B
    rw [hSum]
    refine le_trans ?_ hBudget
    apply ENNReal.tsum_le_tsum
    intro f
    dsimp only [bound]
    split_ifs with hf
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun β _ => ?_
      simp only [mass, nativeJetMass, Real.sqrt_one, one_pow, mul_one, div_one, one_mul, one_smul]
      exact le_rfl
    · exact le_rfl
  let finite (l : I) : IsFiniteMeasure (U l).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ 1 1 hκ hρ zero_lt_one
      (zero_lt_two.trans_le l.1.property.1) (fun _ => []) (U l)
      ((ENNReal.le_tsum l).trans_lt (hMass.trans_lt (lt_top_iff_ne_top.mpr hB)))
  let scaledFinite (l : I) : IsFiniteMeasure (words l).measure.variation := by
    change IsFiniteMeasure (C • U l).variation
    rw [VectorMeasure.variation_smul]
    infer_instance
  refine ⟨words, ?_, ?_⟩
  · simp only [nativeEarlierJoinFamilyMass, nativeJetFamilyMassAt, dite_eq_left hRT.out,
      nativeJetFamilyMass, words, nativeJetMass_smul_eq, ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hMass
  · intro n
    have hRows (u : Finset (Fin (4*irDim c L))) :
        HasSum (fun l => (basis _).coord u (Q (earlierJoinEval window ![n,-n] (words l))))
          ((basis _).coord u (Q (H n))) := by
      obtain ⟨w, _, hw⟩ := coord_receivingProjection c L 0 u
      refine (hRead n u).congr_fun fun l => ?_
      change (basis _).coord u (Q (finiteWindowTransferWord window l.2 (fun _ => []) ![n,-n] (C • U l))) =
        (basis _).coord u (Q (C • finiteWindowTransferWord window l.2 (fun _ => []) ![n,-n] (U l)))
      have hw' (Z : Alg (irDim c L)) : (basis _).coord u (Q Z) = w * (basis _).coord u Z := hw Z
      rw [hw', hw', finiteWindowTransferWord_coord_smul, map_smul, smul_eq_mul]
    obtain ⟨hEven, hCharge⟩ := nativeMovingMarked_even_and_translate_of_maskedReads window
      (fun l => (words l).degree) (fun l => (words l).even) (fun l => (words l).colors)
      (fun l => (words l).dirs) (fun l => (words l).measure) ![n,-n] 0 (H n) hRows
    refine ⟨hEven, ?_, ?_⟩
    · intro z
      have hCancel : (∏ l, finiteWindowTransferCharacter T z (![n,-n] l)) = 1 := by
        have hq : (![n,-n] : Fin 2 → ℤ × ℤ) = fun k => if k = 0 then -(-n) else -n := by
          funext k
          fin_cases k <;> simp
        rw [hq]
        exact oppositeBirthCharacters_prod_eq_one T z (-n)
      rw [hCharge z, hCancel, one_smul]
    · intro u
      have hIdem : Q (Q (H n)) = Q (H n) := by
        rw [show Q = _ from nativeReceivingLowModeProjection_eq c L 0]
        exact torus_apply_idempotent _ (fun i => by split_ifs <;> simp) (H n)
      rw [hIdem]
      exact hRows u

/-- Starting from the projected joint seed gives the same terminal
read as starting from the full Ward joint mark. -/
theorem wardJointSeed_terminal_eq_of_seedMask
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (H Y : Alg (irDim (packet7InitialRadius D) L))
    (hVac : nativeReceivingVacuum D g L j ≠ 0) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L
    let advance := sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 j
    earlierJoinTerminalRead D g L j Y (advance (Q 0 H)) =
      earlierJoinTerminalRead D g L j Y (advance H) := by
  intro c Q advance
  have hMask (t : ℕ) :
      Q t (sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 t (Q 0 H)) =
        Q t (sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 t H) := by
    induction t with
    | zero =>
      simp only [sourceRemainderEvolution_self, LinearMap.id_apply]
      rw [show Q 0 = _ from nativeReceivingLowModeProjection_eq c L 0]
      exact torus_apply_idempotent _ (fun i => by split_ifs <;> simp) H
    | succ t ih =>
      simp only [sourceRemainderEvolution, ite_eq_left (Nat.zero_le t), LinearMap.comp_apply]
      exact nativeReceivingTransfer_succMask_eq_of_inputMask D g L t _ _ ih
  have hRead Z := earlierJoinTerminalRead_mask D g L j Y hVac Z
  rw [← hRead (advance (Q 0 H)), show Q j (advance (Q 0 H)) = Q j (advance H) from hMask j, hRead]

end TiltedIsing.Impl.Reference.Packet7R1
