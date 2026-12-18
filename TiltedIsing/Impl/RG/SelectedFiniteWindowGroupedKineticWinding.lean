-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCommonKineticRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedContactWinding
import TiltedIsing.Impl.Reference.PositionQuadraticMeshError
import TiltedIsing.Impl.Reference.PositionKineticBranchSum

/-! # Winding comparison for the undivided grouped kinetic read -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The signed kinetic mesh and the signed plane read of the same grouped
shell differ by the finite mesh error, the incoming pretrim defect and
the plane contact wrapping error. The estimate is at divisor one. -/
theorem finiteWindowGroupedKinetic_winding_le_of_pretrimMass
    (w : Window) (z : ℂ) (j : ℕ) (U V : SelectedPlaneWords) (κ κ' ρ : ℝ)
    (hκ : 0 < κ) (hκ' : κ < κ') (hρ : 0 < ρ) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := by positivity
    let hT := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let d (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
    let a := ρ * Real.sqrt (1/2)
    let Δ := (packet7C3Parameters w.D).sqrtDisc
    let tor (p : I) := finiteWindowGroupedOrdinaryCutAt
      (selectedTorusGeometryAtRatio w.D z j w.L) U p.2
    let plane (p : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio w.D j z) V p.2
    let M := nativeJetFamilyMass (fun p => (K p).degree) T κ a R R d
    let P := nativeJetPlaneFamilyMass (fun p => (K p).degree) κ' a R R d plane
    let wind := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(T/4)))) +
      ENNReal.ofReal (Real.exp (-2*(κ'-κ)*(Real.sqrt (R*T/2)-1)))
    let e := ENNReal.ofReal (Δ * (2*Real.pi/(T*(R/2)*ρ^2))) *
      (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ))
    Real.pi / T ≤ R/2/2 → Real.pi ≤ w.L →
    (∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c w.L, irEquiv c w.L (⟨n,hn⟩,(1 : ℤˣ)) ∈ lowShellModes c w.L j) →
    M tor < ⊤ → M (tor-plane) < ⊤ → P < ⊤ →
    Summable (fun p => ‖finiteWindowGroupedKineticTerm w z j U p‖) ∧
    Summable (fun p => ‖finiteWindowGroupedKineticPlaneRead w.D z j V p‖) ∧
    ENNReal.ofReal (ρ^2) *
      ‖(∑' p, finiteWindowGroupedKineticTerm w z j U p) -
        (∑' p, finiteWindowGroupedKineticPlaneRead w.D z j V p)‖ₑ ≤
      ENNReal.ofReal (ρ^2) * (e * M tor) + ENNReal.ofReal Δ * (192 * (M (tor-plane) + 3*(wind*P))) := by
  intro c T R hR hT I K d a Δ tor plane M P wind e
    hFine hPeriod hMode hM hDiff hPlane
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let tr (p : I) := (K p).trim (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
    (nativePositionSourceDegree_le 0)
  let l := nativePositionKineticLabel true 1
  let A (p : I) := nativePositionContactAmplitude (tr p) (nativePositionTrimGeometryT T R hR)
    (K p).colors 1 (tor p) l
  let B (p : I) := nativePositionContactAmplitude (tr p) nativePositionTrimGeometryP (K p).colors 1 (plane p) l
  let F := finiteWindowGroupedKineticTerm w z j U
  let J : ℂ := (Δ : ℂ) * Complex.I
  have hWeight : nativeJetContactWeight 0 ρ (R/2) (nativePositionLocalWordLabels.directions 0 l) = ρ^2 := by
    have hOrder : ordinaryJetOrder (nativePositionLocalWordLabels.directions 0 l) = 1 := by
      change ordinaryJetOrder (nativePositionQuadraticContactDirs (some (1,1))) = 1
      simp [ordinaryJetOrder, Fin.sum_univ_two, nativePositionQuadraticContactDirs]
    unfold nativeJetContactWeight
    rw [hOrder, show nativePositionLocalWordLabels.degree 0 l = 2 from rfl]
    simp only [Nat.add_zero, pow_one, Real.sq_sqrt (half_pos hR).le]
    rw [max_eq_right (by positivity), mul_assoc, ← pow_two, mul_div_cancel_right₀ _ (pow_ne_zero _ (half_pos hR).ne')]
  have hWind := ordinaryContactSeries_winding_le_of_engineeringMass
    (fun p => (K p).degree) (fun p => (K p).degree_even) (fun p => (K p).degree_pos)
    (fun p => (K p).colors) d tr T R κ κ' ρ hR hκ hκ' hρ 1 one_ne_zero tor plane
  simp only [inv_one, norm_one] at hWind
  obtain ⟨hA,hB,hW⟩ := hWind hM hDiff hPlane l
  have hPoint (p : I) : ‖F p - J * A p‖ₑ ≤ e * nativeJetMass T κ a R R (d p) (tor p) := by
    have hMp := (ENNReal.le_tsum (f := fun p => nativeJetMass T κ a R R (d p) (tor p)) p).trans_lt hM
    have hMass : (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂(tor p).variation) < ⊤ := by
      exact ENNReal.lt_top_of_mul_ne_top_right hMp.ne (ENNReal.ofReal_pos.mpr (by
        dsimp only [a]; positivity)).ne'
    letI : Nonempty (Slots (K p).degree 0) := ⟨.inl ⟨0, (K p).degree_pos⟩⟩
    letI : IsFiniteMeasure (tor p).variation := ⟨by
      rw [← lintegral_one]
      exact (lintegral_mono (fun y => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ.le
        (R • y))).trans_lt hMass⟩
    have hMesh := nativePositionQuadraticContact_meshError_le w.D w.pos j κ ρ R hR hκ hρ
      hFine hPeriod 1 (some 1) hMode (K p).colors (d p) (tr p) (tor p)
    have hHalf : nativeJetMass T κ ρ (R/2) R (d p) (tor p) ≤
        4 * nativeJetMass T κ a R R (d p) (tor p) := by
      refine (nativeJetMass_pretrim_le_engineering (K p).degree_even (d p) T κ ρ R hρ.le hR _).trans_eq ?_
      let y := a^(K p).degree * (Real.sqrt R)^(K p).degree * R^ordinaryJetOrder (d p)
      have hy : ENNReal.ofReal (4/R^2) * ENNReal.ofReal y =
          4 * ENNReal.ofReal (y/R^2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1
        ring
      simp only [nativeJetMass, Nat.add_zero, show ρ * Real.sqrt (1/2) = a from rfl, mul_pow, ← mul_assoc]
      exact congrArg (· * _) hy
    have hHalfFin : ordinaryJetMass T κ ρ (R/2) R (d p) (tor p) < ⊤ := by
      rw [← nativeJetMass_zeroSources]
      exact hHalf.trans_lt (ENNReal.mul_lt_top (by norm_num) hMp)
    have hErr := hMesh hHalfFin
    simp only [← nativeJetMass_zeroSources] at hErr
    have hRead : nativePositionQuadraticMeshRead c w.L 1 (some 1) = nativeKineticTestTwo c w.L := by
      rfl
    change ‖finiteWindowGroupedKineticTerm w z j U p - J * A p‖ₑ ≤ _
    rw [finiteWindowGroupedKineticTerm_eq_paired]
    rw [hRead] at hErr
    exact hErr.trans ((mul_le_mul' le_rfl hHalf).trans_eq (by dsimp only [e]; ring))
  have hErr : (∑' p, ‖F p - J * A p‖ₑ) ≤ e * M tor := by
    unfold M nativeJetFamilyMass
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hPoint
  have hErrSum := tsum_enorm_ne_top_iff_summable_norm.mp
    (hErr.trans_lt (ENNReal.mul_lt_top (by dsimp [e]; finiteness) hM)).ne
  have hF : Summable F := (hErrSum.of_norm.add (hA.of_norm.mul_left J)).congr fun p => sub_add_cancel _ _
  have hMesh : ‖(∑' p, F p) - J * (∑' p, A p)‖ₑ ≤ e * M tor := by
    rw [← tsum_mul_left, ← hF.tsum_sub (hA.of_norm.mul_left J)]
    exact enorm_tsum_le_tsum_enorm.trans hErr
  have hBRead (p : I) : finiteWindowGroupedKineticPlaneRead w.D z j V p = J * B p := by
    simp only [finiteWindowGroupedKineticPlaneRead, J, B, mul_assoc]
    rfl
  have hFm : Summable (fun p => ‖F p‖) := by
    have h := hErrSum.add (hA.mul_left ‖J‖)
    refine h.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
    rw [← norm_mul]
    have h := norm_add_le (F p - J * A p) (J * A p)
    rwa [sub_add_cancel] at h
  refine ⟨hFm, ?_, ?_⟩
  · simp_rw [hBRead, norm_mul]
    exact hB.mul_left ‖J‖
  simp_rw [hBRead, tsum_mul_left]
  change ENNReal.ofReal (ρ^2) * ‖(∑' p, F p) - J * (∑' p, B p)‖ₑ ≤ _
  rw [hWeight] at hW
  have hJ : ‖J‖ₑ = ENNReal.ofReal Δ := by
    have hΔ : 0 ≤ Δ := (packet7C3Parameters w.D).sqrtDisc_pos.le
    simp only [J, ← ofReal_norm, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg hΔ]
  calc
    _ ≤ ENNReal.ofReal (ρ^2) * (‖(∑' p, F p) - J * (∑' p, A p)‖ₑ +
        ‖J * ((∑' p, A p) - (∑' p, B p))‖ₑ) := by
      rw [mul_sub]
      have h := enorm_add_le ((∑' p, F p) - J * (∑' p, A p))
        (J * (∑' p, A p) - J * (∑' p, B p))
      rw [sub_add_sub_cancel] at h
      exact mul_le_mul' le_rfl h
    _ ≤ _ := by
      rw [mul_add]
      refine add_le_add (mul_le_mul' le_rfl hMesh) ?_
      rw [enorm_mul J, hJ, ← mul_assoc, mul_comm (ENNReal.ofReal (ρ^2)) (ENNReal.ofReal Δ), mul_assoc]
      exact mul_le_mul' le_rfl hW

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
