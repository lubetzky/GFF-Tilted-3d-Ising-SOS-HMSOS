-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardSampledSeeds
public import TiltedIsing.Impl.RG.DensityTransferUVPlaneWordRead
public import TiltedIsing.Impl.Reference.NativeColumnSeedLabels
public import TiltedIsing.Impl.RG.FiniteWindowLift
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedMeasure
import all TiltedIsing.Impl.RG.DensityTransferInitialLimit
import TiltedIsing.Impl.RG.DensityTransferUnitWord
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import TiltedIsing.Impl.Reference.NativeUVCalibratedSeed
import TiltedIsing.Impl.Reference.LabelledContacts
import TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Aligned UV singleton data for the Ward histories -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

/-- The separate Ward labels start from the same aligned UV words at
their respective transfers. The first label subtracts precisely the
native initial density atom, whose scalar converges to one. -/
theorem selectedWardSampledSingletonWords_planeSeed
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ κT κ d C : ℝ, 0 < κT ∧ 0 < κ ∧ 0 < d ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      g ∈ ball (0 : ℂ) d → ∀ w : ℤˣ,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let labels := nativeInitialColumnLabels (decide (w = 1))
      let q (L : ℝ) := nativeFiniteDensity D g w L 0
      let α := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ * (nativeDivisor D g 0)⁻¹
      let atom := nativeSourceUnitAtomAmplitude D g 0
      ∃ (U : ℝ → ∀ l, VectorMeasure ((Fin (labels.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
        (V : ∀ l, VectorMeasure ((Fin (labels.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
        (X : ℝ → ∀ l, VectorMeasure ((Fin (labels.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
        (Y : ∀ l, VectorMeasure ((Fin (labels.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ),
        Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 1) (T L) κ ρ 1 1
          (labels.directions 1) (U L - V)) atTop (𝓝 0) ∧
        Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 1) (T L) κ ρ 1 1
          (labels.directions 1) (X L - Y)) atTop (𝓝 0) ∧
        (∑' l, ENNReal.ofReal (ρ ^ labels.degree 1 l) *
          (∫⁻ x, referencePlanar_steinerWeight (2*κ) x ∂(Y l).variation)) ≤
            ENNReal.ofReal (C*‖g‖) + ENNReal.ofReal (ρ^2) * ‖(α-1)*atom‖ₑ ∧
        (∑' l, ENNReal.ofReal (ρ ^ labels.degree 1 l) *
          (∫⁻ x, referencePlanar_steinerWeight (2*κ) x ∂(V l).variation)) ≤
            ENNReal.ofReal (C*‖g‖) + ENNReal.ofReal (ρ^2) * ‖α*atom‖ₑ ∧
        ∀ w' : ℤˣ, ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) [Fact (0 < T L)] [Fact (0 < (1 : ℝ)*T L)],
          nativeJetFamilyMass (labels.degree 1) (T L) κT ρ 1 1 (labels.directions 1) (U L) ≤
            ENNReal.ofReal (C*‖g‖) + ENNReal.ofReal (ρ^2) * ‖α*atom‖ₑ ∧
          nativeJetFamilyMass (labels.degree 1) (T L) κT ρ 1 1 (labels.directions 1) (X L) ≤
            ENNReal.ofReal (C*‖g‖) + ENNReal.ofReal (ρ^2) * ‖(α-q L)*atom‖ₑ ∧
          let a (m k : ℤ × ℤ) := if k = m then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
          let A (v v' : ℤˣ) (m : ℤ × ℤ) := packet7C3WardAbsorbedMarks D g L v v' (a m) (a (-m)) 0
          let window : Window := ⟨D, L, hL, 0⟩
          ∀ (n : ℤ × ℤ) (u : Finset (Fin (4*irDim c L))),
            let read F l := (basis _).coord u
              (finiteWindowTransferWord window (labels.colors 1 l) (labels.directions 1 l) (fun _ => n) (F l))
            HasSum (read (U L)) ((basis _).coord u (A w w' n).1) ∧
            HasSum (read (U L)) ((basis _).coord u (A w' w (-n)).2.1) ∧
            HasSum (read (X L)) ((basis _).coord u
              ((A w w' n).1 - q L • nativeSourceUnitAtTransfer D g w L 0 n)) := by
  classical
  obtain ⟨κT, κ, d, C, hκT, hκ, hd, hC, hWords⟩ :=
    selectedNativeUVTransfer_positiveOrders_planeWordRead P ρ hρ
  obtain ⟨ds, hds, hSeeds⟩ := selectedWardSampledSeeds_eq_nativeUVLimits P
  obtain ⟨dq, hdq, hDensity⟩ := selectedNativeFiniteDensity_zero_tendsto P
  obtain ⟨dc, hdc, hGuards⟩ := selectedNativeUVRestart_initialColumn_guards P
  let δ := min 1 (min d (min ds (min dq dc)))
  refine ⟨κT, κ, δ, C, hκT, hκ,
    lt_min zero_lt_one (lt_min hd (lt_min hds (lt_min hdq hdc))), hC, ?_⟩
  intro i g hg w D c T labels q α atom
  have hD : δ ≤ min ds (min dq dc) := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨μ, ν, hPlane, hCmp, hCut⟩ := hWords i g
    (ball_subset_ball ((min_le_right ..).trans (min_le_left ..)) hg) w
  have hq := hDensity i w g (ball_subset_ball (hD.trans
    ((min_le_right ..).trans (min_le_left ..))) hg)
  obtain ⟨hDiv, _, _⟩ := hGuards i w g (ball_subset_ball (hD.trans
    ((min_le_right ..).trans (min_le_right ..))) hg)
  let χ := decide (w = 1)
  let U (L : ℝ) := nativeInitialColumnWords χ (μ L) (α*atom)
  let V := nativeInitialColumnWords χ ν (α*atom)
  let X (L : ℝ) := nativeInitialColumnWords χ (μ L) ((α-q L)*atom)
  let Y := nativeInitialColumnWords χ ν ((α-1)*atom)
  have hT : ∀ᶠ L : ℝ in atTop, 0 < T L :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hL => mul_pos (packet7InitialRadius_half_pos D) hL
  have hPlaneAtom (γ : ℂ) :
      (∑' l, ENNReal.ofReal (ρ ^ labels.degree 1 l) *
        (∫⁻ x, referencePlanar_steinerWeight (2*κ) x
          ∂(nativeInitialColumnWords χ ν γ l).variation)) ≤
        ENNReal.ofReal (C*‖g‖) + ENNReal.ofReal (ρ^2) * ‖γ‖ₑ := by
    let term (l : NativeUVMarkedIndex ⊕ Unit) := ENNReal.ofReal (ρ ^ labels.degree 1 l) *
      (∫⁻ x, referencePlanar_steinerWeight (2*κ) x
        ∂(nativeInitialColumnWords χ ν γ l).variation)
    change (∑' l, term l) ≤ _
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,
      tsum_eq_single () (fun i hi => (hi (Subsingleton.elim i ())).elim)]
    apply add_le_add hPlane
    change ENNReal.ofReal (ρ^2) * (∫⁻ x, referencePlanar_steinerWeight (2*κ) x
      ∂(VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ).variation) ≤ _
    have hZero : referencePlanar_steinerWeight (2*κ) (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) = 1 :=
      steinerWeight_zero_positions _
    rw [VectorMeasure.variation_dirac, lintegral_smul_measure,
      lintegral_dirac' _ (referencePlanar_steinerWeight_measurable _), hZero, smul_eq_mul, mul_one]
  refine ⟨U, V, X, Y, nativeInitialColumnWords_tendsto_of_uv_and_atom χ T κ ρ μ ν
    _ _ tendsto_const_nhds hT hCmp, nativeInitialColumnWords_tendsto_of_uv_and_atom χ T κ ρ μ ν
      _ _ ((tendsto_const_nhds.sub hq).mul_const atom) hT hCmp,
    hPlaneAtom _, hPlaneAtom _, ?_⟩
  · intro w'
    have hgS : g ∈ ball (0 : ℂ) ds := ball_subset_ball (hD.trans (min_le_left ..)) hg
    filter_upwards [hCut, hSeeds i g hgS w w', hSeeds i g hgS w' w] with L hCutL hl hr
    intro hL _ _
    have hMass (γ : ℂ) :
        nativeJetFamilyMass (labels.degree 1) (T L) κT ρ 1 1 (labels.directions 1)
          (nativeInitialColumnWords χ (μ L) γ) ≤
            ENNReal.ofReal (C*‖g‖) + ENNReal.ofReal (ρ^2) * ‖γ‖ₑ := by
      let term (l : NativeUVMarkedIndex ⊕ Unit) :=
        nativeJetMass (T L) κT ρ 1 1 (labels.directions 1 l)
          (nativeInitialColumnWords χ (μ L) γ l)
      change (∑' l, term l) ≤ _
      rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,
      tsum_eq_single () (fun i hi => (hi (Subsingleton.elim i ())).elim)]
      apply add_le_add (hCutL hL).1
      change nativeJetMass (T L) κT ρ 1 1 (fun _ : Fin 2 => [])
        (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ) ≤ _
      rw [nativeJetMass_dirac_contact ⟨.inr 0⟩]
      simp
    refine ⟨hMass _, hMass _, ?_⟩
    intro a A window n u read
    let unit := nativeSourceUnitAtTransfer D g w L 0 n
    let cal := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹
    let b := (basis (irDim c L)).coord u
    let readμ (l : NativeUVMarkedIndex) := b
      (finiteWindowTransferWord window l.2.2 (fun _ => []) (fun _ => n) (μ L l))
    have hFree : nativeSourceUnitAtTransfer D 0 w L 0 n = (nativeDivisor D g 0)⁻¹ • unit := by
      have hDiv' : nativeDivisor D g 0 ≠ 0 := hDiv
      simp only [unit, nativeSourceUnitAtTransfer, nativeDivisor_zero_coupling, one_mul,
        smul_smul, ← mul_assoc, inv_mul_cancel₀ hDiv']
    have hAtomRead (z : ℂ) : b (finiteWindowTransferWord window
        (labels.colors 1 (.inr ())) (labels.directions 1 (.inr ())) (fun _ => n)
        (nativeInitialColumnWords χ (μ L) (z*atom) (.inr ()))) = b (z • unit) :=
      congrArg b (finiteWindowTransferWord_nativeSourceUnitAtom window g w 0 n z)
    obtain ⟨_, _, hl⟩ := hl
    obtain ⟨_, _, hr⟩ := hr
    have hLeft : Tendsto (fun N : ℤ => b (nativeUVCalibratedTransferInsertion D g w L N n))
        atTop (𝓝 (b (A w w' n).1)) := (hl n).1 u
    have hRight : Tendsto (fun N : ℤ => b (nativeUVCalibratedTransferInsertion D g w L N n))
        atTop (𝓝 (b (A w' w (-n)).2.1)) := by
      as_aux_lemma =>
        have h := (hr (-n)).2.1 u
        change Tendsto (fun N : ℤ => b (nativeUVCalibratedTransferInsertion D g w L N (-(-n))))
          atTop (𝓝 (b (A w' w (-n)).2.1)) at h
        rwa [neg_neg] at h
    have hBoth : b (A w w' n).1 = b (A w' w (-n)).2.1 := tendsto_nhds_unique hLeft hRight
    have hPositive : HasSum readμ (b ((A w w' n).1 - α • unit)) := by
      as_aux_lemma =>
        by_cases hu : 2 ≤ u.card ∧ Even u.card
        · obtain ⟨hSum, hLim⟩ := (hCutL hL).2 n u hu
          have hL' := hLeft.sub (tendsto_const_nhds (x := b (α • unit)) (f := atTop (α := ℤ)))
          have hEq : (∑' l, readμ l) = b ((A w w' n).1 - α • unit) := by
            change Tendsto (fun N : ℤ => b (nativeUVCalibratedTransferInsertion D g w L N n -
              cal • nativeSourceUnitAtTransfer D 0 w L 0 n)) atTop (𝓝 (∑' l, readμ l)) at hLim
            simp only [hFree, smul_smul, map_sub] at hLim
            rw [map_sub]
            exact tendsto_nhds_unique hLim hL'
          exact hEq ▸ hSum
        · have hDegree : u.card ≠ 2 := fun h => hu ⟨h.ge, h.symm ▸ even_two⟩
          have hZero (z : ℂ) : b (z • unit) = 0 := by
            rw [← hAtomRead z]
            exact finiteWindowTransferWord_coord_eq_zero_of_card_ne window _ _ _ _ u hDegree
          have hLeft0 : b (A w w' n).1 = 0 := by
            apply tendsto_nhds_unique hLeft
            refine tendsto_const_nhds.congr fun N => ?_
            have hZ := nativeTransferInitial_cutoff_coord_eq_zero D g w L N n u hu
            change b (nativeUVCalibratedTransferInsertion D g w L N n - q L • unit) = 0 at hZ
            rw [map_sub, hZero, sub_zero] at hZ
            exact hZ.symm
          have hRead0 (l : NativeUVMarkedIndex) : readμ l = 0 :=
            finiteWindowTransferWord_coord_eq_zero_of_card_ne window _ _ _ _ u
              (fun h => hu (h.symm ▸ l.1.property))
          rw [map_sub, hLeft0, hZero, sub_zero]
          exact (hasSum_zero : HasSum (fun _ : NativeUVMarkedIndex => (0 : ℂ)) 0).congr_fun
            (fun l => hRead0 l)
    have hRead (z : ℂ) :
        HasSum (read (nativeInitialColumnWords χ (μ L) (z*atom)))
          (b ((A w w' n).1 - α • unit) + b (z • unit)) := by
      as_aux_lemma =>
        have hOne : HasSum (fun _ : Unit => b (z • unit)) (b (z • unit)) := hasSum_unique _
        have hSum : HasSum (Sum.elim readμ (fun _ : Unit => b (z • unit)))
            (b ((A w w' n).1 - α • unit) + b (z • unit)) :=
          HasSum.sum hPositive hOne
        apply hSum.congr_fun
        intro l
        cases l with
        | inl l => rfl
        | inr l => cases l; exact hAtomRead z
    have hFull : HasSum (read (U L)) (b (A w w' n).1) := by
      simpa only [U, map_sub, sub_add_cancel] using hRead α
    refine ⟨hFull, ?_, ?_⟩
    · rw [← hBoth]
      exact hFull
    · have hValue : b ((A w w' n).1 - α • unit) + b ((α-q L) • unit) =
          b ((A w w' n).1 - q L • unit) := by
        simp only [map_sub, map_smul, smul_eq_mul]
        ring
      exact hValue ▸ hRead (α-q L)

end TiltedIsing.Impl.Reference.Packet7R1
