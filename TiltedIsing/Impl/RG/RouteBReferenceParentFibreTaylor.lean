-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedContractedRegroup
import all TiltedIsing.Impl.RG.SelectedFiniteWindowStagedContractedRegroup
import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryTaylorFibre

/-! # Ordinary cut read through the product of incoming fibres -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- At a fixed grouped Wick cut, the product of incoming label fibres
sums to the cut on the grouped input. The same setwise reconstruction
allows both the Fourier read and the Taylor subtraction through the sum,
at any outgoing momenta. The factor from the rooted logarithm stays in
each cut row. -/
theorem packet9RouteB_ordinaryCut_remainder_hasSum_of_parentFibres
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g : ℂ) (j : ℕ) (z : ℂ) (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 →
      ∀ {r : ℕ} (p : FiniteWindowGroupedCutIndex r)
        (F : Fin (r+1) → Type) [∀ k, Countable (F k)]
        (x : ∀ k, F k → VM (p.1 k).1.val 0) (U : SelectedPlaneWords),
      let K := finiteWindowGroupedCut p.1 p.2
      let d (k : Fin (r+1)) := selectedPlaneDirections ∘ (p.1 k).2
      let u (k : Fin (r+1)) := U (p.1 k).1.val 0 (p.1 k).2 Fin.elim0
      let C (y : ∀ k, VM (p.1 k).1.val 0) :=
        K.coefficient (nativePositionShellGeometryPAtRatio D j z)
          0 d (Fin.elim0 : Fin 0 → Σ _ : Fin (r+1), Fin 0) y (fun _ => 1) ((r+1 : ℂ)⁻¹)
      let row (t : ∀ k, F k) := C (fun k => x k (t k))
      let read (V : VM K.degree 0) (μ : Slots K.degree 0 → ReferenceSamplingPlane) :=
        receiverLeaf D V (K.directions d) μ - receiverLocal D (K.directions d) V μ
      (∀ k, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x k t).variation) < ⊤) →
      (∀ k E, MeasurableSet E → HasSum (fun t => x k t E) (u k E)) →
      (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(row t).variation) < ⊤ ∧
      (∀ E, MeasurableSet E → HasSum (fun t => row t E) (C u E)) ∧
      ∀ μ, HasSum (fun t => read (row t) μ) (read (C u) μ) := by
  obtain ⟨κ₁,h₁,H⟩ := selectedPositionPlaneRetainedSubset_mass_le_product_atRatio P
  obtain ⟨κ₂,h₂,L⟩ :=
    selectedPositionPlaneRetainedSubset_weightedVariation_tendsto_of_movingInput_and_ratio P
  refine ⟨min κ₁ κ₂,lt_min h₁ h₂,?_⟩
  intro i g j z κ hκ hk D R hg hz r p F _ x U K d u C row read hx hu
  let keep : Fin 0 → Σ _ : Fin (r+1), Fin 0 := Fin.elim0
  let a : ℂ := (r+1 : ℂ)⁻¹
  have hd (k l) : (d k l).length ≤ 2 := selectedPlaneDirections_length_le_two _
  have hn (k) : Nonempty (Fin (p.1 k).1.val ⊕ Fin 0) :=
    ⟨.inl ⟨0,(p.1 k).1.property.2⟩⟩
  let : Nonempty (Fin K.degree ⊕ Fin 0) := ⟨.inl ⟨0,K.degree_pos⟩⟩
  let w (k) (y : Pos (p.1 k).1.val 0) := referencePlanar_steinerWeight κ (R • y)
  have hw k y : 1 ≤ w k y := by
    let := hn k
    exact referencePlanar_steinerWeight_one_le κ hκ.le _
  obtain ⟨c,hc,hb⟩ := H i g j hg κ hκ.le
    (hk.trans (min_le_left ..)) K 0 d hd hn keep (fun _ => 1) a
  have zeroC (y : ∀ k, VM (p.1 k).1.val 0) (k) (hy : y k = 0) : C y = 0 :=
    planeHistoryRowSumAtRatio_eq_zero_of_exists_zero D z j
      K.occurrences K.pick 0 _ _ d keep (.inl ⟨0,K.degree_pos⟩) y _ k hy
  have fin (y : ∀ k, VM (p.1 k).1.val 0)
      (hy : ∀ k, (∫⁻ t, w k t ∂(y k).variation) < ⊤)
      (k) : IsFiniteMeasure (y k).variation := by
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono (hw k)).trans_lt (hy k)
  obtain ⟨hMass,hRead⟩ := summingBoxes w hw
    (fun y : Pos K.degree 0 => referencePlanar_steinerWeight κ (R • y))
    (fun _ => referencePlanar_steinerWeight_one_le κ hκ.le _)
    C x u c hc (hb z hz) zeroC
    (fun y v hy hv => by
      let := fin y hy
      let := fin v hv
      exact selectedPositionPlaneRetainedSubset_coefficientAtRatio_sub_eq_sum
        P i g j z hg hz K 0 d hd hn keep y v (fun _ => 1) a κ hκ.le hy hv)
    (fun l y B hB => L i g j hg κ hκ.le (hk.trans (min_le_right ..))
      K 0 d hd hn keep (fun _ => 1) a l (fun _ => z) z hz y u B hB
      tendsto_const_nhds (Eventually.of_forall fun _ => hz))
    hx hu
  refine ⟨hMass,hRead,fun μ => ?_⟩
  exact packet9RouteB_ordinaryRemainder_hasSum_of_setwise K.degree_pos
    (packet7C3Parameters D) (packet7C3PositionScale_pos D) R κ (by dsimp [R]; positivity)
    hκ (K.directions d) row (C u) hMass hRead μ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
