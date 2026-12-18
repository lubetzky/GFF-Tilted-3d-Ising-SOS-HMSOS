-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedEnvelope
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledInput
import TiltedIsing.Impl.RG.ReferenceUVTorusShellMixedVariation

/-! # Variation stability of the undivided auxiliary kinetic tuple -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem auxiliaryPairedWord_sub {f : ℕ} (c L T : ℝ) [Fact (0 < T)]
    (a : ℂ) (β : Fin f → Bool × Bool) (U V : VM f 0)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] :
    nativeSuccessorPairedJetWord c L T a β (fun _ => []) (U - V) =
      nativeSuccessorPairedJetWord c L T a β (fun _ => []) U -
        nativeSuccessorPairedJetWord c L T a β (fun _ => []) V := by
  change nativeOrdinaryPairedJetWord c L T a β (fun _ => []) (U-V) =
    nativeOrdinaryPairedJetWord c L T a β (fun _ => []) U -
      nativeOrdinaryPairedJetWord c L T a β (fun _ => []) V
  simp only [nativeOrdinaryPairedJetWord_nil, nativeCenteredPairedWord,
    referenceUV_restoreCoefficient_sub T U V, ← Finset.sum_sub_distrib, ← sub_smul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [VectorMeasure.integral_sub_vectorMeasure
    (nativeCentered_wordCoord_integrable c L T a β U u)
    (nativeCentered_wordCoord_integrable c L T a β V u)]

private theorem auxiliaryKineticTuple_sub_eq_sum
    (D : AdaptedInfraredCutoffData) (B : {B : ℝ // 0 < B}) (z : ℂ)
    {r : ℕ} {f : Fin (r+1) → ℕ} (β : ∀ k, Fin (f k) → Bool × Bool)
    (U V : ∀ k, VM (f k) 0)
    [∀ k, IsFiniteMeasure (U k).variation] [∀ k, IsFiniteMeasure (V k).variation] :
    selectedAuxiliaryBareWordKineticRead D B z β U -
        selectedAuxiliaryBareWordKineticRead D B z β V =
      ∑ j, selectedAuxiliaryBareWordKineticRead D B z β
        (fun k => if k < j then U k else if j = k then U k - V k else V k) := by
  classical
  let c := packet7InitialRadius D
  let T := c/2*B.val
  let Q := packet7C3Parameters D
  let a : ℂ := (Real.sqrt ((c/2)^3*Q.sqrtDisc) : ℂ)⁻¹
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) B.property⟩
  let w (k : Fin (r+1)) (μ : VM (f k) 0) :=
    nativeSuccessorPairedJetWord c B.val T a (β k) (fun _ => []) μ
  let Y k := w k (U k)
  let Z k := w k (V k)
  let F := centeredCumulantTest (n := r+1) (Matrix.diagonal (Q.shellCovariance c B.val 0 z))
    (nativeKineticTestTwo c B.val)
  have hRead (A : ∀ k, VM (f k) 0) :
      selectedAuxiliaryBareWordKineticRead D B z β A =
        ((r+1).factorial : ℂ)⁻¹ * F (fun k => w k (A k)) := by
    simp only [selectedAuxiliaryBareWordKineticRead,F,centeredCumulantTest_apply,w,a,Q,T,c]
  have hW (j : Fin (r+1)) :
      (fun k => w k (if k < j then U k else if j = k then U k - V k else V k)) =
        fun k => if k < j then Y k else if j = k then Y k - Z k else Z k := by
    funext k
    by_cases hk : k < j
    · simp only [if_pos hk]
      rfl
    · by_cases h : j = k
      · simp only [if_neg hk,if_pos h]
        simpa only [w,Y,Z] using auxiliaryPairedWord_sub c B.val T a (β k) (U k) (V k)
      · simp only [if_neg hk,if_neg h]
        rfl
  have he := F.map_sub_map_piecewise Y Z Finset.univ
  simp only [Finset.piecewise_univ, Finset.mem_univ, true_implies] at he
  simp only [hRead,hW,← Finset.mul_sum,← mul_sub]
  exact congrArg (((r+1).factorial : ℂ)⁻¹ * ·) he

/-- Changing the signed input measures by an error tending to zero in the
quadratic torus weight changes the fixed-order kinetic read by a quantity
tending to zero, for the same guarded covariance on both sides. -/
theorem selectedAuxiliaryKineticTuple_sub_tendsto_of_weightedVariation
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) {r : ℕ} {f : Fin (r+1) → ℕ}
    (hf : ∀ k, Even (f k)) (hp : ∀ k, 0 < f k) (β : ∀ k, Fin (f k) → Bool × Bool)
    {I : Type*} {l : Filter I} (B : I → {B : ℝ // 0 < B}) (z : I → ℂ)
    (U V : I → ∀ k, VM (f k) 0) (C : ℝ≥0∞) (hC : C < ⊤) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T x := c/2*(B x).val
    let M (x : I) {d : ℕ} (μ : VM d 0) :=
      letI : Fact (0 < T x) := ⟨mul_pos (packet7InitialRadius_half_pos D) (B x).property⟩
      ∫⁻ y, referenceUV_torusSteinerWeight (T x) 0 y ∂μ.variation
    (∀ᶠ x in l, ‖z x‖ ≤ 1/2 ∧ 1 ≤ (B x).val ∧ 2*Real.pi/c ≤ (B x).val) →
    (∀ᶠ x in l, ∀ k, M x (U x k) ≤ C ∧ M x (V x k) ≤ C) →
    (∀ k, Tendsto (fun x => M x (U x k - V x k)) l (𝓝 0)) →
    Tendsto (fun x => selectedAuxiliaryBareWordKineticRead D (B x) (z x) β (U x) -
      selectedAuxiliaryBareWordKineticRead D (B x) (z x) β (V x)) l (𝓝 0) := by
  classical
  intro D c T M hGuard hMass hErr
  obtain ⟨A,G,_,hG,H⟩ := TwoRun.selectedAuxiliaryBareKineticTuple_enorm_le_atRatio P
  let Δ (x : I) (j k : Fin (r+1)) :=
    if k < j then U x k else if j = k then U x k - V x k else V x k
  let d (x : I) (j : Fin (r+1)) :=
    selectedAuxiliaryBareWordKineticRead D (B x) (z x) β (Δ x j)
  let K (j : Fin (r+1)) :=
    ENNReal.ofReal (packet7C3Parameters D).sqrtDisc * ENNReal.ofReal (G^r) *
      (∏ k ∈ Finset.univ.erase j, ENNReal.ofReal (A^(f k)) * C) * ENNReal.ofReal (A^(f j))
  have hK j : K j ≠ ⊤ := by
    unfold K
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.prod_ne_top fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC.ne))
      ENNReal.ofReal_ne_top
  have hRows (j : Fin (r+1)) : Tendsto (d · j) l (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    have hh := ENNReal.Tendsto.const_mul (a := K j) (hErr j) (Or.inr (hK j))
    simp only [mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hGuard,hMass,(hErr j).eventually_lt_const ENNReal.zero_lt_top]
      with x hx hMx hFinErr
    letI : Fact (0 < T x) := ⟨mul_pos (packet7InitialRadius_half_pos D) (B x).property⟩
    have hM (k : Fin (r+1)) (hk : k ≠ j) : M x (Δ x j k) ≤ C := by
      by_cases h : k < j
      · simpa only [Δ,if_pos h] using (hMx k).1
      · simpa only [Δ,if_neg h,if_neg (Ne.symm hk)] using (hMx k).2
    have hj : Δ x j j = U x j - V x j := by simp [Δ]
    have hFin (k : Fin (r+1)) : M x (Δ x j k) < ⊤ := by
      by_cases hk : k = j
      · subst k
        simpa only [hj] using hFinErr
      · exact (hM k hk).trans_lt hC
    letI : ∀ k, IsFiniteMeasure (Δ x j k).variation := fun k => ⟨by
      let : Nonempty (Slots (f k) 0) := ⟨.inl ⟨0,hp k⟩⟩
      rw [← lintegral_one]
      exact (lintegral_mono fun y =>
        referenceUV_torusSteinerWeight_one_le (T x) 0 le_rfl y).trans_lt (hFin k)⟩
    refine (H i (z x) (B x).val (B x).property hx.1 hx.2.1 hx.2.2 hf β (Δ x j) hFin).trans ?_
    change ENNReal.ofReal (packet7C3Parameters D).sqrtDisc * ENNReal.ofReal (G^r) *
      (∏ k, ENNReal.ofReal (A^(f k)) * M x (Δ x j k)) ≤ _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    change _ * ((∏ k ∈ Finset.univ.erase j, _) *
      (ENNReal.ofReal (A^(f j)) * M x (Δ x j j))) ≤ _
    rw [hj]
    refine (mul_le_mul' le_rfl (mul_le_mul' (Finset.prod_le_prod' fun k hk =>
      mul_le_mul' le_rfl (hM k (Finset.mem_erase.mp hk).1)) le_rfl)).trans_eq ?_
    unfold K
    ac_rfl
  have hSum : Tendsto (fun x => ∑ j, d x j) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun j _ => hRows j
  refine hSum.congr' ?_
  filter_upwards [hMass] with x hMx
  letI : Fact (0 < T x) := ⟨mul_pos (packet7InitialRadius_half_pos D) (B x).property⟩
  have hFin (k : Fin (r+1)) (μ : VM (f k) 0) (hμ : M x μ ≤ C) :
      IsFiniteMeasure μ.variation := ⟨by
    let : Nonempty (Slots (f k) 0) := ⟨.inl ⟨0,hp k⟩⟩
    rw [← lintegral_one]
    exact (lintegral_mono fun y =>
      referenceUV_torusSteinerWeight_one_le (T x) 0 le_rfl y).trans_lt (hμ.trans_lt hC)⟩
  letI : ∀ k, IsFiniteMeasure (U x k).variation := fun k => hFin k _ (hMx k).1
  letI : ∀ k, IsFiniteMeasure (V x k).variation := fun k => hFin k _ (hMx k).2
  exact (auxiliaryKineticTuple_sub_eq_sum D (B x) (z x) β (U x) (V x)).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
