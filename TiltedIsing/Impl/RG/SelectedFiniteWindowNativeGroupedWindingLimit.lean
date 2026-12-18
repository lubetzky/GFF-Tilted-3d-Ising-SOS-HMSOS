-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedKineticWinding
import TiltedIsing.Impl.Reference.PositionKineticTestLimit
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout

/-! # Native kinetic identification from grouped pretrim winding -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- Total weighted winding of the actual native pretrim cuts suffices to
identify the outgoing ratio with the signed grouped plane series. -/
theorem nativeStepRatio_succ_eq_of_groupedWinding
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ κ' ρ : ℝ)
    (hκ : 0 < κ) (hκ' : κ < κ') (hρ : 0 < ρ)
    (U : {L : ℝ // 0 < L} → SelectedPlaneWords) (V : SelectedPlaneWords)
    (B : ℝ≥0∞) (hB : B < ⊤) :
    let Side := {L : ℝ // 0 < L}
    let l : Filter Side := comap Subtype.val atTop
    let c := packet7InitialRadius D
    let T (L : Side) := c/2*L.val
    let R := ((2 : ℝ)^j)⁻¹
    let z := nativeStepRatio D g j
    let w (L : Side) : Window := ⟨D,L.val,L.property,0⟩
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let d (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
    let a := ρ * Real.sqrt (1/2)
    let tor (L : Side) (p : I) :=
      letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D z j L.val) (U L) p.2
    let plane (p : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) V p.2
    let M (L : Side) :=
      letI : Fact (0 < R*T L) := ⟨mul_pos (by positivity) (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
      nativeJetFamilyMass (fun p => (K p).degree) (T L) κ a R R d
    nativeJetPlaneFamilyMass (fun p => (K p).degree) κ' a R R d plane < ⊤ →
    (∀ᶠ L in l, M L (tor L) ≤ B) →
    Tendsto (fun L => M L (tor L-plane)) l (𝓝 0) →
    (∀ᶠ L in l, HasSum (finiteWindowGroupedKineticTerm (w L) z j (U L))
      (nativeKineticTestTwo c L.val (gmt20NativePotential (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g (j+1) L.val))) →
    nativeStepRatio D g (j+1) = -(∑' p, finiteWindowGroupedKineticPlaneRead D z j V p) /
      ((packet7C3Parameters D).sqrtDisc : ℂ) := by
  intro Side l c T R z w I K d a tor plane M hPlane hTor hDiff hRead
  let Δ := (packet7C3Parameters D).sqrtDisc
  let P := nativeJetPlaneFamilyMass (fun p => (K p).degree) κ' a R R d plane
  let H (L : Side) := nativeKineticTestTwo c L.val (gmt20NativePotential (packet7C3Parameters D)
    packet7C3UVProfile c packet7Gaussian g (j+1) L.val)
  let H₀ := ∑' p, finiteWindowGroupedKineticPlaneRead D z j V p
  let e (L : Side) := ENNReal.ofReal (Δ * (2*Real.pi/(T L*(R/2)*ρ^2))) *
      (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ))
  let wind (L : Side) := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(T L/4)))) +
      ENNReal.ofReal (Real.exp (-2*(κ'-κ)*(Real.sqrt (R*T L/2)-1)))
  have hR : 0 < R := by dsimp [R]; positivity
  have ht : 0 < c/2 := packet7InitialRadius_half_pos D
  have hTop := (tendsto_comap : Tendsto (Subtype.val : Side → ℝ) l atTop)
  have hT : Tendsto T l atTop := hTop.const_mul_atTop ht
  have hFine : Tendsto (fun L => Real.pi / T L) l (𝓝 0) :=
    (tendsto_const_nhds (x := Real.pi)).div_atTop hT
  have he : Tendsto e l (𝓝 0) := by
    have hmesh : Tendsto (fun L => Δ * (2*Real.pi/(T L*(R/2)*ρ^2))) l (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_const_nhds (x := 2*Real.pi)).div_atTop
          ((hT.atTop_mul_const (half_pos hR)).atTop_mul_const (pow_pos hρ 2))).const_mul Δ
    have he' := ENNReal.tendsto_ofReal hmesh
    rw [ENNReal.ofReal_zero] at he'
    simpa only [e,zero_mul] using ENNReal.Tendsto.mul_const he' (Or.inr (by finiteness))
  have hWind : Tendsto wind l (𝓝 0) := by
    have hC : 0 < 2*(κ'-κ) := by linarith
    have hw₁ := (hT.atTop_mul_const (by norm_num : (0 : ℝ) < 4⁻¹)).const_mul_atTop hR
    have hw₁' := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Real.tendsto_sqrt_atTop.comp hw₁).const_mul_atTop hC)
    have hw₂ := (hT.const_mul_atTop hR).atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
    have hw₂' := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_atTop_add_const_right _ (-1) (Real.tendsto_sqrt_atTop.comp hw₂)).const_mul_atTop hC)
    have h₁ := ENNReal.tendsto_ofReal hw₁'
    have h₂ := ENNReal.tendsto_ofReal hw₂'
    simpa only [wind,Function.comp_def,div_eq_mul_inv,ENNReal.ofReal_zero,zero_add,
      ← neg_mul, sub_eq_add_neg] using h₁.add h₂
  let q := ENNReal.ofReal (ρ^2)
  have hq₀ : q ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hρ 2)).ne'
  have hqFin : q ≠ ⊤ := ENNReal.ofReal_ne_top
  let bound (L : Side) := q*(e L*B) + ENNReal.ofReal Δ*(192*(M L (tor L-plane) + 3*(wind L*P)))
  have hBound : Tendsto bound l (𝓝 0) := by
    have hMesh := ENNReal.Tendsto.const_mul (a := q)
      (ENNReal.Tendsto.mul_const he (Or.inr hB.ne)) (Or.inr hqFin)
    have hW := ENNReal.Tendsto.const_mul (a := 3)
      (ENNReal.Tendsto.mul_const hWind (Or.inr hPlane.ne)) (Or.inr (by norm_num))
    have hCut := ENNReal.Tendsto.const_mul (a := 192)
      (hDiff.add (by simpa only [zero_mul,mul_zero] using hW)) (Or.inr (by norm_num))
    have hD := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Δ) hCut (Or.inr ENNReal.ofReal_ne_top)
    simpa only [bound,zero_mul,mul_zero,zero_add,add_zero] using hMesh.add hD
  have hLimit : Tendsto H l (𝓝 H₀) := by
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_enorm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h := fun L => q⁻¹ * bound L)
      tendsto_const_nhds ?_ (Eventually.of_forall fun _ => zero_le) ?_
    · simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := q⁻¹) hBound
        (Or.inr (ENNReal.inv_ne_top.mpr hq₀))
    filter_upwards [hTor,hRead,hDiff.eventually_lt_const ENNReal.zero_lt_top,
      hFine.eventually (Iic_mem_nhds (by positivity : 0 < R/2/2)),
      hTop.eventually_ge_atTop Real.pi, hTop.eventually_ge_atTop ((2*Real.pi/c)*2^j)]
      with L hTorL hReadL hDiffL hFineL hPi hSize
    have hMode (n : ℤ × ℤ) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
        ∃ h : n ∈ irModes c L.val, irEquiv c L.val (⟨n,h⟩, (1 : ℤˣ)) ∈ lowShellModes c L.val j := by
      obtain ⟨h,hLow⟩ := minimalModes_mem_lowShellModes_of_dyadic_size c
        (packet7InitialRadius_pos D) L.property j hSize n (by simpa [or_comm,or_left_comm] using hn)
      exact ⟨h,hLow 1⟩
    have h := (finiteWindowGroupedKinetic_winding_le_of_pretrimMass
      (w L) z j (U L) V κ κ' ρ hκ hκ' hρ hFineL hPi hMode
      (hTorL.trans_lt hB) hDiffL hPlane).2.2
    rw [hReadL.tsum_eq] at h
    have hFinal : q * ‖H L - H₀‖ₑ ≤ bound L :=
      h.trans (add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl hTorL)) le_rfl)
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hq₀ hqFin, one_mul] using
      mul_le_mul' (le_refl q⁻¹) hFinal
  have hMap : map (Subtype.val : Side → ℝ) l = atTop := by
    refine Filter.map_comap_of_mem ?_
    exact (eventually_gt_atTop (0 : ℝ)).mono fun L hL => ⟨⟨L,hL⟩,rfl⟩
  apply nativeStepRatio_succ_eq_of_tendsto
  rw [← hMap]
  exact tendsto_map'_iff.mpr hLimit

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
