-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryWickDensity
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticContacts
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryWickDensity
import all TiltedIsing.Impl.RG.FiniteWindowLiftProofs
import TiltedIsing.Impl.Reference.NativeSuccessorTrimWords
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import TiltedIsing.Impl.Reference.PositionSubsetPairing

/-! # Fixed-word auxiliary-period limit of the signed kinetic cumulant -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The undivided auxiliary kinetic cumulant collects the signed histories
inside each raw retained subset before applying the kinetic test. -/
theorem auxiliaryOrdinaryTuple_kinetic_eq_retainedSubsets_atRatio
    (D : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (z : ℂ) (j : ℕ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {r : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let C := (packet7C3Parameters D).shellCovariance c L j z
    let G := selectedTorusGeometryAtRatio D z j L
    let X i := nativeSuccessorPairedJetWord c L T a (β i) (dirs i) (U i)
    nativeKineticTestTwo c L (phiEmbed (gaussianCovarianceJointCumulant
      (Matrix.diagonal C) (fun i => splitAlg (substitute (X i))))) =
    ∑ S : {S : ∀ i, Finset (Fin (f i)) // 0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S},
      let K := nativePositionRetainedSubsetOfSlots hf β S
      let row := K.coefficient G 0 dirs (Fin.elim0 : Fin 0 → Σ i, Fin 0) U (fun _ => 1)
        (r.factorial : ℂ)
      nativeKineticTestTwo c L (nativeSuccessorPairedJetWord c L T a K.colors
        (K.directions dirs) row) := by
  classical
  intro c T a C G X
  let Good := {S : ∀ i, Finset (Fin (f i)) // 0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S}
  let K (S : Good) := nativePositionRetainedSubsetOfSlots hf β S
  let keep : Fin 0 → Σ i : Fin (r+1), Fin 0 := Fin.elim0
  let row (S : Good) := (K S).coefficient G 0 dirs keep U (fun _ => 1) (r.factorial : ℂ)
  let W (S : Good) := nativeSuccessorPairedJetWord c L T a (K S).colors ((K S).directions dirs) (row S)
  let Y := phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
    (fun i => splitAlg (substitute (X i))))
  have ht := nativeKineticTestTwo_of_neutralCoords c L T Finset.univ W Y 1
    (fun u hu hNeutral => ?_)
  · change nativeKineticTestTwo c L Y = _
    simpa only [one_mul] using ht.symm
  simp only [one_mul, Y]
  rw [auxiliaryOrdinaryTuple_coord_eq_positiveHistories_atRatio D L hL z j hf β dirs U u hu hNeutral,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  let F (x : (Fin (K S).degree ⊕ Fin 0) → ℝ × ℝ) :=
    nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u)
      (K S).colors (fun l => ((K S).directions dirs l).map ![(1,0),(0,1)]) (x ∘ Sum.inl)
  obtain ⟨hMeas, B, hB⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded
    c L T a ((basis _).coord u) (K S).colors
    (fun l => ((K S).directions dirs l).map ![(1,0),(0,1)])
  have hmp : Measurable (fun x : (Fin (K S).degree ⊕ Fin 0) → ℝ × ℝ => x ∘ Sum.inl) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  let χ (l : Fin (K S).pairs) := (β ((K S).pick (.inl l)).1 ((K S).pick (.inl l)).2).1
  let ψ (l : Fin (K S).pairs) :=
    (β ((K S).pick (.inr (.inl l))).1 ((K S).pick (.inr (.inl l))).2).1
  let ν (H : JetKernelOneStepWickHistories (K S).occurrences.blackVertex (K S).occurrences.whiteVertex) :=
    nativePositionPlacedHistoryRow G (K S).occurrences (K S).pick H 0 χ ψ dirs keep
      (.inl ⟨0, (K S).degree_pos⟩) U 1
  have hFinite (H) : IsFiniteMeasure (ν H).variation :=
    (auxiliaryPlacedHistory_integral_atRatio D L hL z j (K S).occurrences (K S).pick H
        0 χ ψ dirs keep (.inl ⟨0, (K S).degree_pos⟩) U 1 (fun _ => 0) measurable_const 0
        (fun _ => by simp)).1
  have hFact : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
  let : IsFiniteMeasure (row S).variation := by
    dsimp only [row]
    rw [nativePositionSubsetCoefficient_eq_scaledHistorySum]
    simp only [one_pow, Finset.prod_const_one, mul_one, mul_inv_cancel₀ hFact, one_smul]
    exact nativeWindow_finsetSum_finiteVariation _ _ hFinite
  change (basis _).coord u (W S) = (T : ℂ)^2 *
    (∑ H, ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; ν H])
  unfold W
  rw [coord_nativeSuccessorPairedJetWord,
    nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u (K S).colors
      ((K S).directions dirs) (row S)
      (nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral c L T a u hNeutral _ _ _)]
  have h := (K S).coefficient_pair_eq_historySum_of_finiteRows G 0 dirs keep U (fun _ => 1)
    (r.factorial : ℂ) F (hMeas.comp hmp) B (fun x => hB (x ∘ Sum.inl)) hFinite
  simp only [one_pow, Finset.prod_const_one, mul_one, mul_inv_cancel₀ hFact, one_mul] at h
  exact congrArg ((T : ℂ)^2 * ·) h

/-- A fixed auxiliary tuple tends to the signed plane contact read.
Only the individual plane inputs need finite positive spatial mass.
The outgoing kinetic test is undivided and the logarithmic order
factorial appears once. -/
theorem selectedAuxiliaryOrdinaryTuple_kinetic_tendsto_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (hz : ‖z‖ < 1/4)
    (j : ℕ) {r : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ k, Even (f k)) (hPos : ∀ k, 0 < f k)
    (β : ∀ k, Fin (f k) → Bool × Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (hDirs : ∀ k a, (dirs k a).length ≤ 2)
    (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ k, IsFiniteMeasure (U k).variation]
    (hWin : ∀ κ : ℝ, 0 < κ → ∀ k,
      (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y) ∂(U k).variation) < ⊤) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
    let Side := {L : ℝ // 0 < L}
    let Good := {S : ∀ k, Finset (Fin (f k)) // 0 < ∑ k, (S k).card ∧ NativePositionSlotsBalanced β S}
    let plane (S : Good) :=
      let K := nativePositionRetainedSubsetOfSlots hf β S
      let V := K.coefficient (nativePositionShellGeometryPAtRatio D j z) 0 dirs
        (Fin.elim0 : Fin 0 → Σ k, Fin 0) U (fun _ => 1) (r.factorial : ℂ)
      (Q.sqrtDisc : ℂ) * (Complex.I * nativePositionContactAmplitude
        (K.trim dirs (nativePositionSourceDegree_le 0)) nativePositionTrimGeometryP K.colors 1 V
        (nativePositionKineticLabel true 1))
    Tendsto (fun L : Side =>
      let T := c/2 * L.val
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      let X k := nativeSuccessorPairedJetWord c L.val T a (β k) (dirs k) (U k)
      ((r+1).factorial : ℂ)⁻¹ * nativeKineticTestTwo c L.val (phiEmbed
        (gaussianCovarianceJointCumulant (Matrix.diagonal (Q.shellCovariance c L.val j z))
          (fun k => splitAlg (substitute (X k)))))) (comap Subtype.val atTop)
      (𝓝 (((r+1).factorial : ℂ)⁻¹ * ∑ S : Good, plane S)) := by
  classical
  intro D c Q a Side Good plane
  obtain ⟨κ, hκ, H⟩ := selectedAuxiliaryRetainedSubset_pretrimMass_of_planeInput P
  have hz' : ‖z‖ ≤ 1/2 := by linarith
  let K (S : Good) := nativePositionRetainedSubsetOfSlots hf β S
  let keep : Fin 0 → Σ k : Fin (r+1), Fin 0 := Fin.elim0
  let read (L : Side) (S : Good) :=
    let T := c/2 * L.val
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    let V := (K S).coefficient (selectedTorusGeometryAtRatio D z j L.val) 0 dirs keep
      U (fun _ => 1) (r.factorial : ℂ)
    nativeKineticTestTwo c L.val (nativeSuccessorPairedJetWord c L.val T a
      (K S).colors ((K S).directions dirs) V)
  have hRead (S : Good) : Tendsto (fun L => read L S) (comap Subtype.val atTop) (𝓝 (plane S)) := by
    obtain ⟨M, hM, hMass⟩ := H i z j hz' κ hκ.le le_rfl (K S) 0 dirs hDirs U
      (r.factorial : ℂ) hPos (hWin κ hκ)
    have hSlots (k : Fin (r+1)) : Nonempty (Fin (f k) ⊕ Fin 0) := ⟨.inl ⟨0,hPos k⟩⟩
    have h := selectedPositionRetainedSubset_kineticTest_tendsto_of_pretrimMass
      P i z j hz (K S) 0 dirs hDirs hSlots U (r.factorial : ℂ) κ hκ (hWin κ hκ) M hM hMass
    simpa only [read, plane, K, keep, a, Complex.ofReal_inv] using h
  have hSum := (tendsto_finsetSum Finset.univ fun S _ => hRead S).const_mul
    (((r+1).factorial : ℂ)⁻¹)
  apply hSum.congr'
  filter_upwards with L
  let : Fact (0 < c/2 * L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
  exact congrArg (((r+1).factorial : ℂ)⁻¹ * ·)
    (auxiliaryOrdinaryTuple_kinetic_eq_retainedSubsets_atRatio D L.val L.property z j hf β dirs U).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
