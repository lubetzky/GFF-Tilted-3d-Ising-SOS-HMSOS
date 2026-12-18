-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceScalarDisplacementMass
import all TiltedIsing.Impl.RG.RouteBProjectedPairCommonWeights
import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySectorMass
import TiltedIsing.Impl.RG.RouteBReferenceSingletonSectorMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceWeightedDisc
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialEnvelope

/-! # Vacuum displacement mass at the shared marked weights -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The smaller reserve common to the ordinary, singleton and pair sectors
pays the joint vacuum BBF sum over all relative source positions. -/
theorem packet8RouteB_vacuumDisplacements_of_commonWeights
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ₁ κ₂ b₁ b₂ s Ci Cg Cp x : ℝ}
    (G : JetKernelTreeShellControl g (min κ₁ κ₂) s Ci Cg)
    (hPoint : ∀ a b : JetLeg × Pt,
      ‖g.value a b‖ * jetKernelOneStepLineWeight (min κ₁ κ₂) s (a.2 - b.2) ≤
        Cp * s ^ (1 + (a.1.2.order + b.1.2.order)))
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hCp : 0 ≤ Cp)
    (hb₁ : 8 * Real.sqrt Cg ≤ b₁) (hb₂ : 8 * Real.sqrt Cg ≤ b₂)
    (hSmall : 2 * max (Cp / Cg) (Ci / Cg) * x < 1)
    (U : SourceWord → Raw) (hCov : PhysicalT2SourceCovariant p U) (W : JetKernel p)
    (hEmpty : U [] = W.value) (hFinite : W.FiniteAt κ₁ b₁ s)
    (hOrd : (W.normAt κ₁ b₁ s).toReal < x)
    (hSingleton : ∀ t : Fin 3, Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ₁ b₁ s 0 z * ‖U [(0,t)] z.1 z.2.1 z.2.2‖))
    (hPair : ∀ c : Fin 2 → Fin 3, Summable (correctionSectorRow U c κ₂ b₂ s))
    (i t : Fin 3) :
    Summable (fun z : Pt × BulkVacuumRowIndex 2 =>
      ‖bulkVacuumBBFRow g U [(0,i),(-z.1,t)] z.2‖) := by
  let k := min κ₁ κ₂
  let b := min b₁ b₂
  have hk : 0 < k := lt_min hκ₁ hκ₂
  have hb : 8 * Real.sqrt Cg ≤ b := le_min hb₁ hb₂
  have hbPos : 0 < b := (mul_pos (by norm_num) (Real.sqrt_pos_of_pos G.gram_pos)).trans_le hb
  have hMono := item4_normAt_le_of_weights W (min_le_left κ₁ κ₂) hbPos.le
    (min_le_left b₁ b₂) G.scale_pos
  have hMass := routeB_ordinaryCorrectionSector_mass_of_finiteAt W U hEmpty hbPos.le G.scale_pos
    (hMono.trans_lt hFinite)
  have hOrd' : (∑' y, correctionSectorRow U (Fin.elim0 : Fin 0 → Fin 3) k b s y) < x := by
    rw [hMass.2]
    exact (ENNReal.toReal_mono hFinite.ne hMono).trans_lt hOrd
  have hSectors {m : ℕ} (hm : m ≤ 2) (typ : Fin m → Fin 3) :
      Summable (correctionSectorRow U typ k b s) := by
    interval_cases m
    · have he : typ = Fin.elim0 := Subsingleton.elim _ _
      simpa only [he] using hMass.1
    · have he : typ = fun _ => typ 0 := funext fun i => congrArg typ (Subsingleton.elim i 0)
      rw [he]
      apply routeB_singletonCorrectionSector_summable_of_discMass U hCov (typ 0) hbPos.le G.scale_pos
      refine (hSingleton (typ 0)).of_nonneg_of_le (fun z => ?_) (fun z => ?_)
      · unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
        positivity [G.scale_pos]
      · exact mul_le_mul_of_nonneg_right
          (singletonDiscWeight_le_of_smallerWeights (min_le_left _ _) hbPos.le
            (min_le_left _ _) G.scale_pos z) (norm_nonneg _)
    · refine (hPair typ).of_nonneg_of_le (fun z => ?_) (fun z => ?_)
      · unfold correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
        positivity [G.scale_pos]
      · exact pairSectorRow_le_of_smallerWeights U typ (min_le_right _ _) hbPos.le
          (min_le_right _ _) G.scale_pos z
  exact routeB_bulkVacuumDisplacementRows_summable_of_rawSectors g U hk G hPoint hCp hbPos hb
    (fun u t n a z => hCov.norm_translate t u n a z) hSectors hOrd' hSmall i t

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
