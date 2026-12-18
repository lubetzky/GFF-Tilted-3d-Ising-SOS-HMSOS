-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceZeroTransferKernel
public import TiltedIsing.Impl.RG.RouteBReferenceZeroTransferMass
public import TiltedIsing.Impl.RG.RouteBReferenceSingletonSectorMass
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
import TiltedIsing.Impl.RG.RouteBReferenceRootedColourMass

/-! # The zero-transfer lattice kernel from the marked disc mass -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- An absolutely summable marked disc at the origin constructs the
zero-transfer kernel, including its ordinary sampled norm bound. -/
theorem routeB_zeroTransferKernel_exists_of_discMass
    {p : Fin 2 → ℝ × ℝ} (U : SourceWord → Raw) (e : Fin 3)
    (hU : PhysicalT2SourceCovariant p U) (hLaw : SourceLaw (fun u => U [u.1]))
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hDisc : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U [(0,e)] z.1 z.2.1 z.2.2‖) :
    ∃ J : JetKernel p, J.FiniteAt κ ρ s ∧
      ∀ n a x, HasSum (fun t : Pt => U [(selectedPatchFourierCoord t,e)] n a x)
        (J.value n a x) := by
  classical
  have hAbs (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      Summable (fun t : Pt => ‖U [physicalT2ShiftEdge t (0,e)] n a x‖) := by
    by_cases hn : 2 ≤ n
    · obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k+2 := ⟨n-2, by omega⟩
      let F (t : Pt) := (a, fun i => x i - t)
      have hF : Function.Injective F := by
        intro t u h
        have he := congrArg (fun v : (Fin (k+2) → JetLeg) × (Fin (k+2) → Pt) => v.2 0) h
        change x 0 - t = x 0 - u at he
        calc
          t = x 0 - (x 0 - t) := by abel
          _ = x 0 - (x 0 - u) := congrArg (x 0 - ·) he
          _ = u := by abel
      have hSum := (hDisc.sigma_factor (k+2)).comp_injective hF
      let C := ((ρ * Real.sqrt s)^(k+2) / ((k+2).factorial : ℝ)) *
        s ^ jetWordOrder a * (s^2)⁻¹
      have hC : 0 < C := by unfold C; positivity
      apply (hSum.mul_left C⁻¹).of_nonneg_of_le (fun _ => norm_nonneg _) fun t => ?_
      have hCov := hU.norm_translate t [(0,e)] (k+2) a (fun i => x i - t)
      simp only [List.map_cons, List.map_nil, sub_add_cancel] at hCov
      rw [hCov]
      change ‖U [(0,e)] (k+2) a (F t).2‖ ≤ C⁻¹ *
        (hmsosSampledSourceDiscWeight κ ρ s 0 ⟨k+2,F t⟩ * ‖U [(0,e)] (k+2) a (F t).2‖)
      have hPrice : C ≤ hmsosSampledSourceDiscWeight κ ρ s 0 ⟨k+2,F t⟩ := by
        have hWeight : 1 ≤ jetPositionWeight κ s (Fin.cons 0 (F t).2) := by
          unfold jetPositionWeight
          apply Real.one_le_exp_iff.mpr
          exact mul_nonneg hκ (Real.sqrt_nonneg _)
        simpa only [C, hmsosSampledSourceDiscWeight, sourceAnchoredAreaWeight, mul_assoc]
          using le_mul_of_one_le_right hC.le hWeight
      rw [← mul_assoc]
      apply le_mul_of_one_le_left (norm_nonneg _)
      calc
        1 = C⁻¹ * C := (inv_mul_cancel₀ hC.ne').symm
        _ ≤ C⁻¹ * hmsosSampledSourceDiscWeight κ ρ s 0 ⟨k+2,F t⟩ :=
          mul_le_mul_of_nonneg_left hPrice (inv_nonneg.mpr hC.le)
    · refine (summable_zero : Summable (fun _ : Pt => (0 : ℝ))).congr fun t => ?_
      have hz : U [physicalT2ShiftEdge t (0,e)] n a x = 0 :=
        (hLaw (physicalT2ShiftEdge t (0,e), []) n a x).2 (fun h => hn h.1)
      rw [hz, norm_zero]
  obtain ⟨J, hJ⟩ := routeB_zeroTransferKernel_exists_of_covariance U (0,e) hU hLaw hAbs
  have hRead (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      HasSum (fun t : Pt => U [(selectedPatchFourierCoord t,e)] n a x) (J.value n a x) := by
    simpa only [physicalT2ShiftEdge, zero_add] using hJ n a x
  have hSector := routeB_singletonCorrectionSector_summable_of_discMass U hU e hρ.le hs hDisc
  have hBound := routeB_zeroTransferKernel_normAt_le_of_sectorMass U J e hκ hρ.le hs
    (fun n a x => hRead (n+2) a x.val) hSector
  exact ⟨J, hBound.trans_lt ENNReal.ofReal_lt_top, hRead⟩

/-- One zero-transfer kernel serves every signed lattice diagonal
colour at this shell. Its construction depends on the incoming
singleton, before the connected order and colour are chosen. -/
theorem routeB_diagonalColours_zeroTransfer_of_originDiscMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) (e : Fin 3)
    (hU : PhysicalT2SourceCovariant p U) (hLaw : SourceLaw (fun u => U [u.1]))
    {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    (V : JetKernel p) (hOrd : U [] = V.value) (hV : V.FiniteAt κ ρ s)
    (hDisc : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U [(0,e)] z.1 z.2.1 z.2.2‖) :
    ∃ J : JetKernel p, J.FiniteAt κ ρ s ∧
      (∀ n a x, HasSum (fun t : Pt => U [(selectedPatchFourierCoord t,e)] n a x)
        (J.value n a x)) ∧
      ∀ r (d : JetKernelOneStepColorDatum (r+1)), d.external = 2 →
        ∀ (root : Fin (r+1)) (i : Fin 2),
          let a : Fin 2 → JetLeg :=
            fun l => (![jetBlackLabel i, jetWhiteLabel i] l, JetMultiIndex.zero)
          let row (y : Fin 2 → Pt) :=
            sourceRGRawColorContraction g (r+1) d
              (fun v => if v = root then U [(0,e)] else U [])
              2 a (fun l => y l + anchor (0,e))
          Summable (fun y => ‖row y‖) →
          (∑' y, row y) =
            ∑' u : Pt, sourceRGRawColorContraction g (r+1) d
              (Function.update (fun _ => U []) root J.value) 2 a ![0,u] := by
  obtain ⟨J, hJ, hRead⟩ := routeB_zeroTransferKernel_exists_of_discMass U e hU hLaw
    G.kappa_nonneg hρ G.scale_pos hDisc
  refine ⟨J, hJ, hRead, ?_⟩
  intro r d hd root i a row hRow
  apply routeB_diagonalColor_tsum_eq_zeroTransfer_of_discMass g d hd G hs hρ U hU J V
    hOrd hV root (0,e) i hDisc ?_ hRow
  intro n b y
  have h := (Equiv.neg Pt).hasSum_iff.mpr (hRead n b y)
  simpa only [Function.comp_def, Equiv.neg_apply, physicalT2ShiftEdge, zero_add] using h

end TiltedIsing.Impl.RG.Packet3
