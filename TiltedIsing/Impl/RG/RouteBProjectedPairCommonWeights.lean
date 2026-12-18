-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedPairSectorRoots
public import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySectorMass
public import TiltedIsing.Impl.RG.RouteBReferenceSingletonSectorMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CanonicalPaths

/-! # A common choice of weights for the outgoing pair root sum -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

private theorem pairSectorRow_le_of_smallerWeights
    (U : SourceWord → Raw) (c : Fin 2 → Fin 3) {κ κ' b b' s : ℝ}
    (hκ : κ ≤ κ') (hb : 0 ≤ b) (hbb : b ≤ b') (hs : 0 < s)
    (z : Σ n, CorrectionPositiveWord n 2) :
    correctionSectorRow U c κ b s z ≤ correctionSectorRow U c κ' b' s z := by
  have hb' : 0 ≤ b' := hb.trans hbb
  unfold correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
  dsimp only
  gcongr

private theorem singletonDiscWeight_le_of_smallerWeights {κ κ' b b' s : ℝ}
    (hκ : κ ≤ κ') (hb : 0 ≤ b) (hbb : b ≤ b') (hs : 0 < s)
    (z : HmsosSampledSourceCoefficient) :
    hmsosSampledSourceDiscWeight κ b s 0 z ≤ hmsosSampledSourceDiscWeight κ' b' s 0 z := by
  have hb' : 0 ≤ b' := hb.trans hbb
  unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
  gcongr

/-- Take the smaller rate and degree weight of the causal ordinary and
singleton disc and the counted pair envelope. The pair root sum uses this
common choice, which still retains the Gram degree floor. -/
theorem packet8RouteB_orderedPair_relativeRoots_of_commonWeights
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ₁ κ₂ b₁ b₂ s Ci Cg Cp x : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) (min κ₁ κ₂) s Ci Cg Cp)
    (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hCi : 0 ≤ Ci) (hCg : 0 < Cg)
    (hb₁ : 8 * Real.sqrt Cg ≤ b₁) (hb₂ : 8 * Real.sqrt Cg ≤ b₂)
    (hSmall : 2 * (Ci / Cg) * x < 1)
    (U : SourceWord → Raw) (hCov : PhysicalT2SourceCovariant p U) (W : JetKernel p)
    (hEmpty : U [] = W.value) (hFinite : W.FiniteAt κ₁ b₁ s)
    (hOrd : (W.normAt κ₁ b₁ s).toReal < x)
    (hSingleton : ∀ t : Fin 3, Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ₁ b₁ s 0 z * ‖U [(0,t)] z.1 z.2.1 z.2.2‖))
    (hPair : ∀ c : Fin 2 → Fin 3, Summable (correctionSectorRow U c κ₂ b₂ s))
    (c : Fin 2 → Fin 3) (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    Summable (fun z : Pt × (OrderedFieldRoot × (Fin (n + 2) → Pt)) =>
      ‖orderedFieldRoot g U [(0,c 0),(z.1,c 1)] z.2.1 (n + 2) a z.2.2‖) := by
  let k := min κ₁ κ₂
  let b := min b₁ b₂
  have hk : 0 ≤ k := le_min hκ₁ hκ₂
  have hb : 8 * Real.sqrt Cg ≤ b := le_min hb₁ hb₂
  have hbPos : 0 < b := (mul_pos (by norm_num) (Real.sqrt_pos_of_pos hCg)).trans_le hb
  have hGram : Real.sqrt Cg / b ≤ 1 / 8 := (div_le_iff₀ hbPos).mpr (by linarith)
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
  exact packet8RouteB_orderedPair_relativeRoots_of_smallOrdinary G hk hCi hCg hbPos
    hGram hSmall U hCov hSectors hOrd' c n a

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
