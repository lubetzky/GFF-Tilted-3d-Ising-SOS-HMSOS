-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuadraticMeshRead
public import TiltedIsing.Impl.Reference.PositionKineticTestLimit
public import TiltedIsing.Impl.Reference.PositionShellWithContacts
import TiltedIsing.Impl.Reference.SelectedOrdinaryReflection
import TiltedIsing.Impl.Reference.SelectedOrdinaryInversion
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import TiltedIsing.Impl.Reference.SelectedOrdinaryMomentumAction
import Mathlib.Tactic

/-! # The signed symmetry limits for the diagonal quadratic mesh -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The finite native symmetries determine the mass and both slope mesh
limits from the positive-chirality second slope. -/
theorem selectedNativeQuadraticMesh_tendsto_of_kinetic
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ j,
        let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g j
        ∀ {k : ℂ}, Tendsto (fun L : ℝ => nativeKineticTestTwo c L (V L)) atTop (𝓝 k) →
        ∀ (w : ℤˣ) (axis : Option (Fin 2)),
          Tendsto (fun L : ℝ => nativePositionQuadraticMeshRead c L w axis (V L)) atTop
            (𝓝 (match axis with
              | none => 0
              | some i => if i = 0 then -Complex.I * k else ((w : ℤ) : ℂ) * k)) := by
  obtain ⟨dν, hdν, hν⟩ := nativeSelectedPotential_nu_eq_zero P
  obtain ⟨dr, hdr, hRot⟩ := nativeSelectedPotential_quarterTurn P
  obtain ⟨df, hdf, hRef⟩ := nativeSelectedPotential_chiralReflection P
  refine ⟨min dν (min dr df), lt_min hdν (lt_min hdr hdf), ?_⟩
  intro i g hg D c j V k hK w axis
  have hcHalf := packet7InitialRadius_half_pos D
  have hc : 0 < c := by linarith only [hcHalf]
  have hPeriod : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ (c/2)*L :=
    (eventually_gt_atTop 0).and
      (((tendsto_const_mul_atTop_of_pos hcHalf).mpr tendsto_id).eventually (eventually_ge_atTop 1))
  have hMass : ∀ᶠ L : ℝ in atTop, ∀ w, (finiteLocalValues c L (V L)).nu w = 0 :=
    hPeriod.mono fun L hL w => hν i g (hg.trans_le (min_le_left _ _)) L hL.1 hL.2 j w
  have hSlope :
      ∀ᶠ L : ℝ in atTop, let F := (finiteLocalValues c L (V L)).grad
        (F w).1 = -Complex.I * (F 1).2 ∧ (F w).2 = ((w : ℤ) : ℂ) * (F 1).2 := by
    filter_upwards [hPeriod] with L hL
    dsimp only
    have hRotV := hRot i g (hg.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      L hL.1 hL.2 j
    have hRefV := hRef i g (hg.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      L hL.1 hL.2 j
    have hrot' (u : ℤˣ) (n : ℤ × ℤ) :
        twoPointKernel c L (V L) (nativeQuarterTurn n) u =
          (Complex.I * ((u : ℤ) : ℂ)) * twoPointKernel c L (V L) n u :=
      twoPointKernel_eq_phase_of_momentumAction nativeQuarterTurnPerm
        (nativeQuarterTurn_mem_irModes hc hL.1) (Equiv.refl ℤˣ)
        (fun u => Complex.I * ((u : ℤ) : ℂ)) (V L) hRotV n u
    have href' (n : ℤ × ℤ) :
        twoPointKernel c L (V L) (n.1,-n.2-1) (-1) = twoPointKernel c L (V L) n 1 := by
      change twoPointKernel c L (V L) (nativeChiralReflection n) (nativeChiralitySwap 1) = _
      simpa only [one_mul] using twoPointKernel_eq_phase_of_momentumAction nativeChiralReflection
        (nativeChiralReflection_mem_irModes hc hL.1) nativeChiralitySwap (fun _ => 1) (V L) hRefV n 1
    have hNeg := nativeFiniteGrad_snd_neg_eq_of_chiralReflection (V L) href'
    have hRotW := nativeFiniteGrad_fst_eq_of_quarterTurn (V L) w (hrot' w)
    rcases Int.units_eq_one_or w with rfl | rfl
    · simp [hRotW]
    · constructor
      · rw [hRotW, hNeg]
        push_cast
        ring
      · simpa using hNeg
  have hGrad : Tendsto (fun L : ℝ => ((finiteLocalValues c L (V L)).grad 1).2) atTop (𝓝 k) := by
    simpa only [nativeKineticTestTwo_eq_grad] using hK
  simp_rw [nativePositionQuadraticMeshRead_eq_finiteLocalValues]
  rcases axis with _ | axis
  · exact tendsto_const_nhds.congr' (hMass.mono fun L hL => (hL w).symm)
  · fin_cases axis
    · change Tendsto (fun L : ℝ => ((finiteLocalValues c L (V L)).grad w).1)
        atTop (𝓝 (-Complex.I * k))
      exact (hGrad.const_mul (-Complex.I)).congr' (hSlope.mono fun L hL => hL.1.symm)
    · have hAxis : (1 : Fin 2) ≠ 0 := by decide
      change Tendsto (fun L : ℝ => if (1 : Fin 2) = 0 then ((finiteLocalValues c L (V L)).grad w).1
        else ((finiteLocalValues c L (V L)).grad w).2) atTop
        (𝓝 (if (1 : Fin 2) = 0 then -Complex.I * k else ((w : ℤ) : ℂ) * k))
      simp only [ite_eq_right hAxis]
      exact (hGrad.const_mul ((w : ℤ) : ℂ)).congr' (hSlope.mono fun L hL => hL.2.symm)

/-- An ordinary diagonal contact with vanishing normalized mesh error
converges after kinetic subtraction to its prescribed amplitude. -/
theorem selectedNativeQuadraticContact_tendsto_of_meshError
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Q := packet7C3Parameters D
      ∀ j,
        let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g (j+1)
        ∀ {k : ℂ}, Tendsto (fun L : ℝ => nativeKineticTestTwo c L (V L)) atTop (𝓝 k) →
        ∀ (w : ℤˣ) (axis : Option (Fin 2)),
        let lab : NativePositionLocalLabel 0 :=
          .inl (nativePositionLocalPairColors (decide (w = 1)), axis.map fun a => (1,a))
        let ζ := nativeDivisor D g (j+1)
        let J : ℂ := if axis.isSome then (Q.sqrtDisc : ℂ) * Complex.I
          else ((((c/2) * Q.sqrtDisc) : ℝ) : ℂ)
        let S := {L : ℝ // 0 < L}
        ∀ A : S → ℂ,
          Tendsto (fun L : S => ζ⁻¹ * nativePositionQuadraticMeshRead c L.val w axis (V L.val) -
            J * A L) (comap Subtype.val atTop) (𝓝 0) →
          Tendsto (fun L : S => A L - nativePositionKineticContacts D g (j+1) 0 lab)
            (comap Subtype.val atTop) (𝓝 (nativePositionPrescribedContacts D g 1 (j+1) 0 lab)) := by
  obtain ⟨d, hd, hMesh⟩ := selectedNativeQuadraticMesh_tendsto_of_kinetic P
  refine ⟨d, hd, ?_⟩
  intro i g hg D c Q j V k hK w axis lab ζ J S A hError
  let l := comap Subtype.val atTop (α := S)
  let K := nativePositionKineticContacts D g (j+1) 0 lab
  let a := match axis with
    | none => 0
    | some i => if i = 0 then -Complex.I * k else ((w : ℤ) : ℂ) * k
  have hIndex : Tendsto (Subtype.val : S → ℝ) l atTop := tendsto_comap
  have hNative : Tendsto (fun L : S => ζ⁻¹ * nativePositionQuadraticMeshRead c L.val w axis (V L.val))
      l (𝓝 (ζ⁻¹ * a)) := ((hMesh i g hg (j+1) hK w axis).comp hIndex).const_mul _
  have hJ : J ≠ 0 := by
    dsimp only [J]
    split
    · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Q.sqrtDisc_pos.ne') Complex.I_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (mul_pos (packet7InitialRadius_half_pos D) Q.sqrtDisc_pos).ne'
  have hz := nativeStepRatio_succ_eq_of_tendsto D g j hK
  have hΔ : (Q.sqrtDisc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Q.sqrtDisc_pos.ne'
  have hNorm : ζ⁻¹ * a = J * K := by
    rcases axis with _ | axis
    · simp [a, K, lab, nativePositionKineticContacts]
    · fin_cases axis <;> rcases Int.units_eq_one_or w with rfl | rfl <;>
        simp [a, J, K, lab, nativePositionKineticContacts, nativePositionLocalPairColors,
          hz, ζ, Q, Nat.add_comm 1 j] <;>
        field_simp [show ((packet7C3Parameters D).sqrtDisc : ℂ) ≠ 0 from hΔ] <;>
        ring_nf <;> norm_num [Complex.I_sq]
  have hAmp : Tendsto (fun L : S => J * A L) l (𝓝 (J * K)) := by
    rw [← hNorm, ← sub_zero (ζ⁻¹ * a)]
    exact (hNative.sub hError).congr (fun _ => sub_sub_cancel _ _)
  have hLimit : Tendsto A l (𝓝 K) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hJ, one_mul] using hAmp.const_mul J⁻¹
  change Tendsto (fun L : S => A L - K) l (𝓝 0)
  simpa only [sub_self] using hLimit.sub (tendsto_const_nhds (x := K))

end TiltedIsing.Impl.Reference.Packet7R1
