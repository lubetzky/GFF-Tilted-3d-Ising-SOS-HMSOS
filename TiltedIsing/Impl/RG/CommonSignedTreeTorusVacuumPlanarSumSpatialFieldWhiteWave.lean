-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldWaveGeometry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldResolvent
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLine
import Mathlib.Tactic

/-! # The zero-jet row of the transposed outgoing inverse -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer Weak51
open scoped Topology

/-- Both parts of the cutoff-one covariance contribute to the absolute
zero-jet row mass needed by the white emitted correction. -/
theorem vacuumPlanarSpatial_cutoffOneZeroJetRow_summable
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M) {κ s Ci Cg Cn Gn : ℝ}
    (gc : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Ci Cg)
    (g : JetKernelTreeShellControl (sourceRGShellPairing (movingNativeChart O)
      (adaptedInfraredShellMultiplier (physicalNativeShellChart (movingNativeChart O)) 0))
      κ (s/2) Cn Gn) (w : Fin 2) :
    Summable (fun x : Pt => ‖shellInverseFourierInterpolation (vacuumPlanarSectionDiagonal O 1 w)
      (rgIntegerDisplacement x)‖) := by
  let A := movingNativeChart O
  let C := movingNativeCorrectionSymbol O
  let H := adaptedInfraredShellMultiplier (physicalNativeShellChart A) 0
  let k (F : ℝ × ℝ → ℂ) (x : Pt) :=
    shellInverseFourierInterpolation F (rgIntegerDisplacement x)
  have hc : Summable (fun x : Pt => ‖k (C w) x‖) :=
    vacuumPlanarSpatial_zeroJetFourierRow_summable O C gc w
  have hn : Summable (fun x : Pt => ‖k (H w) x‖) :=
    vacuumPlanarSpatial_zeroJetFourierRow_summable A H g w
  have he (x : Pt) : k (vacuumPlanarSectionDiagonal O 1 w) x = k (C w) x + k (H w) x := by
    have h := vacuumPlanarSpatial_sectionPairing_eq_correction_and_native P O hM 1
      ((jetBlackLabel w,JetMultiIndex.zero),x) ((jetWhiteLabel w,JetMultiIndex.zero),0)
    simpa only [ite_eq_right (by decide : (1 : Fin 2) ≠ 0),vacuumPlanarSpatial_line_eq_inverse,
      jetLegMultiplier_zero,one_mul] using h
  apply summable_norm_iff.mpr
  exact (hc.of_norm.add hn.of_norm).congr (fun x => (he x).symm)

/-- In the full white inverse the remaining zero-jet row applies one
unabsorbed line to the transposed reduced wave. Its limit has exactly
one copy of the same absorbed reciprocal as the black wave. -/
theorem vacuumPlanarSpatial_whiteZeroJet_tendsto
    {I : Type*} [AddCommGroup I] [DecidableEq I] (c : I → ℂ) (χ : AddChar I ℂ)
    (g j : ℂ) (hden : 1 + g*j ≠ 0)
    (hc : Summable (fun x => ‖c x‖)) (hFourier : (∑' x, c x * χ (-x)) = g)
    (u : (V : Finset I) → V → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hu : ∀ V x, ‖u V x‖ ≤ M)
    (hu₀ : ∀ x, Tendsto (fun V : Finset I =>
      if hx : x ∈ V then u V ⟨x,hx⟩ else 0) atTop (𝓝 ((1+g*j)⁻¹ * χ (-x)))) (x : I) :
    Tendsto (fun V : Finset I => if x ∈ V then
      χ (-x) - j * (∑ y : V, c (y.val-x) * u V y) else 0) atTop
      (𝓝 ((1+g*j)⁻¹ * χ (-x))) := by
  let d := 1 + g*j
  have hc' : Summable (fun y => ‖c (y-x)‖) :=
    ((Equiv.addRight (-x)).summable_iff.mpr hc).congr
      (fun y => congrArg (fun t => ‖c t‖) (sub_eq_add_neg y x).symm)
  have h := vacuumPlanarSpatial_outgoingLift_tendsto (fun y => c (y-x)) u
    (fun y => d⁻¹ * χ (-y)) M hM hc' hu hu₀
  have hsum : (∑' y, c (y-x) * (d⁻¹ * χ (-y))) = g * (d⁻¹ * χ (-x)) := by
    rw [← (Equiv.addLeft x).tsum_eq (fun y => c (y-x) * (d⁻¹ * χ (-y))),
      ← hFourier, ← tsum_mul_right]
    apply tsum_congr
    intro y
    simp only [Equiv.coe_addLeft,add_comm x y,add_sub_cancel_right,neg_add_rev,AddChar.map_add_eq_mul]
    ring
  rw [hsum] at h
  have hnorm : χ (-x) - j * (g * (d⁻¹ * χ (-x))) = d⁻¹ * χ (-x) := by
    have hd : d ≠ 0 := hden
    calc
      _ = (d*d⁻¹) * χ (-x) - (j*g) * (d⁻¹ * χ (-x)) := by
        rw [mul_inv_cancel₀ hd,one_mul]
        ring
      _ = _ := by dsimp only [d]; ring
  have hlim : Tendsto (fun V : Finset I => χ (-x) - j * ∑ y : V, c (y.val-x) * u V y)
      atTop (𝓝 (χ (-x) - j * (g * (d⁻¹ * χ (-x))))) :=
    tendsto_const_nhds.sub (h.const_mul j)
  rw [hnorm] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop ({x} : Finset I)] with V hV
  exact (ite_eq_left (hV (Finset.mem_singleton_self x))).symm

end TiltedIsing.Impl.RG.Packet3

