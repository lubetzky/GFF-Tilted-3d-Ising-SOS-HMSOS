-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.RouteBCalibrationRootWeights
import TiltedIsing.Impl.RG.RouteBCalibrationPhysicalRoots
import TiltedIsing.Impl.RG.RouteBReferenceBBFReserve
import TiltedIsing.Impl.RG.RouteBProjectedPredecessors
import TiltedIsing.Impl.RG.CoefficientRgSourceMergerChannel
import TiltedIsing.Impl.RG.RouteBCalibrationPreparedMass

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3
open scoped ENNReal NNReal

private theorem uniformVacuumBBFMass_of_commonWeights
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
    {m : ℕ}
    (hHigher : ∀ {l : ℕ}, 2 ≤ l → l ≤ m + 1 → ∀ col : Fin l → Fin 3,
      Summable (correctionSectorRow U col κ₂ b₂ s))
    :
    ∃ C : ℝ, ∀ e : Fin (m + 1) → CoefficientRgEdge,
      let row (u : BulkVacuumRowIndex (List.ofFn e).length) :=
        ‖bulkVacuumBBFRow g U (List.ofFn e) u‖
      Summable row ∧ (∑' u, row u) ≤ C := by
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
  have hSectors {l : ℕ} (hl : l ≤ m + 1) (typ : Fin l → Fin 3) :
      Summable (correctionSectorRow U typ k b s) := by
    by_cases h0 : l = 0
    · subst l
      have he : typ = Fin.elim0 := Subsingleton.elim _ _
      simpa only [he] using hMass.1
    · by_cases h1 : l = 1
      · subst l
        have he : typ = fun _ => typ 0 := funext fun i => congrArg typ (Subsingleton.elim i 0)
        rw [he]
        apply routeB_singletonCorrectionSector_summable_of_discMass U hCov (typ 0) hbPos.le G.scale_pos
        refine (hSingleton (typ 0)).of_nonneg_of_le (fun z => ?_) (fun z => ?_)
        · unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
          positivity [G.scale_pos]
        · exact mul_le_mul_of_nonneg_right
            (singletonDiscWeight_le_of_smallerWeights (min_le_left _ _) hbPos.le
              (min_le_left _ _) G.scale_pos z) (norm_nonneg _)
      · refine (hHigher (by omega) hl typ).of_nonneg_of_le (fun z => ?_) (fun z => ?_)
        · unfold correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
          positivity [G.scale_pos]
        · exact higherSectorRow_le_of_smallerWeights U typ (min_le_right _ _) hbPos.le
            (min_le_right _ _) G.scale_pos z
  exact packet9RouteB_bulkVacuumBBFMass_of_boundedSectors G hCi hCg hbPos
    hGram hSmall U m hCov.norm_translate hSectors hOrd'

private theorem physicalVacuumBBFMass_of_selectedDisc_and_higherSectors
    {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {a c K₀ : P188.Pos} {σ : ℝ≥0} (hCorr : P188.Corrected T a c K₀ σ) (hσ : 0 < σ)
    (C : JetFlowConstants) {B M K cPlanar Cp q : ℝ}
    (hPlanar : 0 < cPlanar) (hDegree : 50 * Real.sqrt cPlanar ≤ C.ρ)
    (hMd : 0 ≤ M * d) (hSize : M * d < q) (hReserve : 2 * (C.c₁ / cPlanar) * q < 1)
    (hFlow : Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)
    (hDisc : Packet8SelectedRunningDisc T C)
    {κSrc bSrc : ℝ} (hκSrc : 0 ≤ κSrc) (hbSrc : 8 * Real.sqrt cPlanar ≤ bSrc)
    (j m : ℕ) :
    let Y := packet8NativeRunYPhysical T
    ∀ X ∈ ({Y, Y.withoutLocalMass} : Set (Item5PrescribedExpansion
        (physicalKernelChart (movingNativeChart T.outer) false))),
      let U := X.toPrimitive.sourcePrepared j
      (∀ {l : ℕ}, 2 ≤ l → l ≤ m + 1 → ∀ col : Fin l → Fin 3,
        Summable (correctionSectorRow U col κSrc bSrc (infraredScale T.native.shell j))) →
      ∃ C : ℝ, ∀ e : Fin (m + 1) → CoefficientRgEdge,
        let row (u : BulkVacuumRowIndex (List.ofFn e).length) :=
          ‖bulkVacuumBBFRow (X.toPrimitive.paired j) U (List.ofFn e) u‖
        Summable row ∧ (∑' u, row u) ≤ C := by
  intro Y X hX U hHigher
  let A := movingNativeChart T.outer
  let W := PhysicalT2BulkHistory.input A T.compensated j
  let s := infraredScale T.native.shell j
  let g := X.toPrimitive.paired j
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  have hSmall : C.c₁ / cPlanar * (M * d) ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left hSize.le (div_nonneg C.c₁_pos.le hPlanar.le)
    linarith only [h, hReserve]
  obtain ⟨κ, hκ, hκC, hOne⟩ := packet8RouteBProjected_singletonDisc_both_of_selected T hT hCorr hσ
    C hPlanar hDegree hMd hSmall hFlow hDisc
  have hOne' := fun t => hOne hκ le_rfl X hX t j
  obtain ⟨_, _, _, _, hShell, hPoint, hOrd⟩ := hFlow
  have hNorm : W.normAt κ C.ρ s ≤ ENNReal.ofReal (M*d) :=
    (W.normAt_le_of_spatialWeight_le hs.le hκC).trans (hOrd j).1
  have hFinite : W.FiniteAt κ C.ρ s := hNorm.trans_lt ENNReal.ofReal_lt_top
  have hOrd' : (W.normAt κ C.ρ s).toReal < q := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm
    rw [ENNReal.toReal_ofReal hMd] at h
    exact h.trans_lt hSize
  have hPhysicalPair := (p8YPhysical_state_of_isMatched T hT j).2
  have hPhysicalOrd := (p8YPhysical_preparedOrdinary_and_divisor_of_isMatched T hT j).1
  have hBoth : g = sourceRGPairing T.native T.shells j ∧ U [] = W.value ∧
      PhysicalT2SourceCovariant T.native.shell.p U := by
    obtain ⟨hFull,hProjected⟩ := packet8RouteBProjected_physicalPreparedCovariant T hT j
    rcases (show X = Y ∨ X = Y.withoutLocalMass by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hX) with rfl | rfl
    · exact ⟨hPhysicalPair, hPhysicalOrd, hFull⟩
    · exact ⟨(Y.withoutLocalMass_ordinaryInputs j).1.trans hPhysicalPair,
        (Y.withoutLocalMass_ordinaryInputs j).2.trans hPhysicalOrd, hProjected⟩
  let k := min κ κSrc
  have hk : 0 ≤ k := le_min hκ.le hκSrc
  have hkC : k ≤ C.κ := (min_le_left κ κSrc).trans hκC
  obtain ⟨G⟩ : Nonempty (JetKernelTreeShellControl g k s C.c₁ cPlanar) := by
    rw [hBoth.1]
    obtain ⟨⟨_, ⟨G⟩⟩, _⟩ := hShell j
    exact coefficientRgReferenceTreeControl_of_smallerWeight G hk hkC
  have hG : SourceMergerRowBounds (sourceRGRescaledPairing g s) k s C.c₁ cPlanar Cp := by
    apply SourceMergerRowBounds.ofRescaled G
    intro l m
    have hTrans := g.translate (-m.2) l m
    simp only [add_neg_cancel, ← sub_eq_add_neg] at hTrans
    rw [← hTrans, hBoth.1]
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (hPoint j l.1 m.1 (l.2 - m.2))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hkC (Real.sqrt_nonneg _))
  exact uniformVacuumBBFMass_of_commonWeights hG hκ.le hκSrc C.c₁_pos.le hPlanar
    (by linarith only [hDegree, Real.sqrt_nonneg cPlanar]) hbSrc hReserve U hBoth.2.2 W hBoth.2.1
    hFinite hOrd' hOne' hHigher

/-- The field-pinned sector bound also controls the sum with the first
source pinned. The field position is recovered from that source's offset. -/
private theorem sourcePinned_positionMass_of_sector
    {p : Fin 2 → ℝ × ℝ} (U : SourceWord → Raw) (hCov : PhysicalT2SourceCovariant p U)
    {κ b s : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s)
    {m : ℕ} (c : Fin (m + 1) → Fin 3)
    (hSector : Summable (correctionSectorRow U c κ b s))
    (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    Summable (fun q : (Fin m → Pt) × (Fin (n + 2) → Pt) =>
      ‖U (List.ofFn (fun i => (Fin.cons (α := fun _ => Pt) 0 q.1 i,c i))) (n + 2) a q.2‖) := by
  let I := (Fin m → Pt) × (Fin (n + 2) → Pt)
  let J := CorrectionPositiveWord n (m + 1)
  let pin (q : I) := q.2 0
  let positions (q : I) := Fin.cons (α := fun _ => Pt) 0 q.1
  let pack (q : I) : J :=
    (⟨fun i => (a i,q.2 i - pin q), sub_self _⟩,
      fun j => selectedPatchFourierCoord (positions q j) - pin q)
  have hPack : Function.Injective pack := by
    intro u v h
    have hPin : pin u = pin v := by
      simpa [pack, positions, selectedPatchFourierCoord] using congrArg (fun z : J => z.2 0) h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have he := congrArg (fun z : J => z.2 i.succ) h
      change selectedPatchFourierCoord (u.1 i) - pin u =
        selectedPatchFourierCoord (v.1 i) - pin v at he
      rw [hPin] at he
      exact Prod.ext (by simpa [selectedPatchFourierCoord] using congrArg Prod.fst (sub_left_injective he))
        (by simpa [selectedPatchFourierCoord] using congrArg Prod.snd (sub_left_injective he))
    · have he := congrArg (fun z : J => (z.1.val i).2) h
      change u.2 i - pin u = v.2 i - pin v at he
      rw [hPin] at he
      exact sub_left_injective he
  let f (q : I) : ℝ := ‖U (List.ofFn (fun i => (positions q i,c i))) (n + 2) a q.2‖
  let price : ℝ := (b ^ (n + 2) * s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2)) *
    (s ^ jetWordOrder a / (n + 2).factorial)
  have hPrice : 0 < price := by dsimp [price]; positivity
  have hI : Function.Injective (fun q : I => (⟨n,pack q⟩ : Σ k, CorrectionPositiveWord k (m + 1))) :=
    fun u v h => hPack (Sigma.mk.inj h).2.eq
  change Summable f
  apply (summable_mul_left_iff hPrice.ne').mp
  refine (hSector.comp_injective hI).of_nonneg_of_le (fun q => mul_nonneg hPrice.le (norm_nonneg _)) ?_
  intro q
  let w : SourceWord := List.ofFn (fun i => (positions q i,c i))
  let shift (e : CoefficientRgEdge) : CoefficientRgEdge :=
    (e.1 + selectedPatchFourierCoord (-pin q),e.2)
  have hw : List.ofFn (fun i => (selectedPatchFourierCoord ((pack q).2 i),c i)) =
      w.map shift := by
    rw [show w = _ from rfl, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    apply Prod.ext
    · change selectedPatchFourierCoord (selectedPatchFourierCoord (positions q i) - pin q) = _
      ext <;> simp [selectedPatchFourierCoord, shift, sub_eq_add_neg, add_comm]
    · rfl
  have hx : Prod.snd ∘ (pack q).1.val = fun i => q.2 i + -pin q :=
    funext fun i => sub_eq_add_neg _ _
  change price * f q ≤ correctionSectorRow U c κ b s ⟨n,pack q⟩
  unfold correctionSectorRow correctionRelativeSourceMass
  dsimp only
  rw [hw, hx]
  change price * f q ≤
    (b ^ (n + 2) * s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2)) *
      (correctionRetainedWordWeight κ s (pack q) *
        ‖U (w.map (physicalT2ShiftEdge (-pin q))) (n + 2) a (fun i => q.2 i + -pin q)‖)
  rw [hCov.norm_translate (-pin q) w (n + 2) a q.2]
  change price * f q ≤
    (b ^ (n + 2) * s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2)) *
      (correctionRetainedWordWeight κ s (pack q) * f q)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold correctionRetainedWordWeight
  dsimp only [pack, price]
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _)))) (by positivity)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
