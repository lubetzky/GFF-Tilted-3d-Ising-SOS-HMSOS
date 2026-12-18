-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8InitialTaylor
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVCorrectionWordBound
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVCorrectionEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2PacketTranslation
import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Weak51
open scoped ENNReal NNReal Topology

local instance partitionSelectedUVCorrectionFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The selected correction shell bounds the ordered scalar coefficients
uniformly before the receiver and the source labels. -/
theorem s8Stopped_uvCorrection_of_receiverGuards_and_markedBudget
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {a : ℝ} {pressure : {x : ℝ // 0 < x}}
    (hShort : S8SelectedShortCaps S a pressure.val) (hG : S8SelectedReceiverGuards S pressure)
    {σ : NNReal} (hσ : 0 < σ) {B : ℝ≥0∞} (hB : B < ⊤)
    (hMarked : ∀ᶠ β : ℝ in atTop, ∀ {N : ℕ} (p : S8SelectorPoint S N β),
      firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree σ ≤ B) :
    ∃ C > (0 : ℝ), ∀ᶠ β : ℝ in atTop, ∀ {N : ℕ} (p : S8SelectorPoint S N β)
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β)) (critical : SourceCriticalCoordinates),
    let T := p.toNativeTrajectory hm critical
    ∀ {m : ℕ}, 0 < m → ∀ e : Fin m → CoefficientRgEdge,
      ‖connectedScalar (sourceRGShellPairing T.outer (Weak51.movingNativeCorrectionSymbol T.outer))
        (fun | [] => T.outerInput.value
             | f :: fs => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (f, fs))
        (List.ofFn e)‖ ≤ C ^ m := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hNumerical, _⟩ := hShort.analytic
  obtain ⟨Ci, Cg, Cp, hCi, hCg, hGram, hShell⟩ := hG.correctionShell
  have hρ : 0 < S.ρ := (by norm_num : (0 : ℝ) < 2).trans_le S.rho
  let s := S.s.val
  let b := 2 * S.ρ * Real.sqrt s / min 1 S.markDegree.val
  have hb : b < 1 := hNumerical.activities.2.2.2.1
  let η := S.A.val - 2 * S.κ.val * Real.sqrt s
  have hη : 0 < η := sub_pos.mpr hG.spatialMargin
  let lam := Ci / Cg
  have hlam : 0 ≤ lam := div_nonneg hCi.le hCg.le
  let x₀ := 1 / (4 * (lam + 1))
  let q := x₀ / 2
  have hx₀ : 0 < x₀ := by dsimp [x₀]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hqx : q < x₀ := by dsimp [q]; linarith
  have hSmall : 2 * lam * x₀ < 1 := by
    dsimp only [x₀]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith
  let Cs := 4 * B.toReal * (s^2)⁻¹ / (1-b)
  have hCs : 0 ≤ Cs := div_nonneg (by positivity) (sub_nonneg.mpr hb.le)
  let D := (σ : ℝ)⁻¹
  have hD : 0 < D := inv_pos.mpr (by exact_mod_cast hσ)
  let t := min 1 (min (1/(6*D)) ((x₀-q)/(6*D*(Cs+1))))
  have ht : 0 < t := lt_min one_pos (lt_min (by positivity) (div_pos (sub_pos.mpr hqx) (by positivity)))
  let L := 2 / t
  let part (n : ℕ) := (n.factorial : ℝ) * (s^2 / S.ρ^n) * (x₀ + (2 : ℝ)^n * x₀ / (1-2*lam*x₀))
  let A := 1 + max (s^2*x₀ / (1-2*lam*x₀)) (max (part 2) (part 4))
  let c := 16 * (1 + 4 / η^2 + 24 / η^4) * (s^2)⁻¹ + (6 * S.ρ^2 + S.ρ^4) * S.Y
  have hExp : Tendsto (fun β : ℝ => Real.exp (-S.cd.val * β ^ (2/5 : ℝ))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/5)).const_mul_atTop S.cd.property)
    simpa only [Function.comp_def, neg_mul] using h
  have hCold : Tendsto (fun β : ℝ => c * coefficientRgMovingScale S.Cd S.cd β) atTop (𝓝 0) := by
    simpa only [coefficientRgMovingScale, Real.rpow_eq_pow, mul_zero] using
      (tendsto_const_nhds (x := c)).mul ((tendsto_const_nhds (x := S.Cd.val)).mul hExp)
  refine ⟨max 1 A * L, mul_pos (one_pos.trans_le (le_max_left ..)) (div_pos (by norm_num) ht), ?_⟩
  filter_upwards [(tendsto_order.mp hCold).2 q hq, hMarked] with β hCold hMarked
  intro N p hm critical T m hmpos e
  have hd : 0 ≤ coefficientRgMovingScale S.Cd S.cd β := mul_nonneg S.Cd.property.le (Real.exp_nonneg _)
  have hScale : infraredScale T.outer.shell 0 = s := T.outerScale_zero_eq
  have hOuter := T.outerInput_norm_le_of_markedZero S.κ hη hρ.le hG.degree_le hd hG.scale_le_one
    (show 2 * S.κ.val * Real.sqrt s + η ≤ S.A.val by dsimp only [η]; linarith) p.tuned
  have hNorm : T.outerInput.normAt S.κ S.ρ (infraredScale T.outer.shell 0) ≤ ENNReal.ofReal q :=
    hOuter.trans (ENNReal.ofReal_le_ofReal hCold.le)
  have hV := hNorm.trans_lt ENNReal.ofReal_lt_top
  have hSpace : S.κ.val * Real.sqrt (infraredScale T.outer.shell 0) ≤ S.A.val := by
    rw [hScale]
    linarith only [hG.spatialMargin, mul_nonneg S.κ.property.le (Real.sqrt_nonneg s)]
  let g := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
  let V : SourceWord → Raw := fun e => match e with
    | [] => T.outerInput.value
    | b :: bs => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (b, bs)
  have hMarked' : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ ≤ B := hMarked p
  have hTranslate := physicalT2_packetMarked_translate p.cert S.P p.i p.y p.sites
  obtain ⟨⟨G⟩, hPoint⟩ := hShell p.i p.y
  have hSectors {n : ℕ} (typ : Fin n → Fin 3) :
      Summable (correctionSectorRow V typ S.κ S.ρ s) := by
    rw [← hScale]
    exact allWord_outerSector_summable_of_outerCaps T.outer T.outerInput T.bulk S.A S.markDegree
      σ hσ B hB hMarked' S.κ.property.le hρ (hScale.symm ▸ hG.scale_le_one) hSpace hV (hScale.symm ▸ hb) typ
  have hOrd : (∑' z, correctionSectorRow V (Fin.elim0 : Fin 0 → Fin 3) S.κ S.ρ s z) ≤ q := by
    rw [← hScale]
    have hOrdEq : (∑' z, correctionSectorRow V (Fin.elim0 : Fin 0 → Fin 3) S.κ S.ρ
        (infraredScale T.outer.shell 0) z) =
        (T.outerInput.normAt S.κ S.ρ (infraredScale T.outer.shell 0)).toReal :=
      (physicalT2_ordinarySector_of_normAt T.outerInput S.κ hρ.le G.scale_pos hV).2
    rw [hOrdEq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm).trans_eq (ENNReal.toReal_ofReal hq.le)
  have hMass {n : ℕ} (hn : 0 < n) (typ : Fin n → Fin 3) :
      (∑' z, correctionSectorRow V typ S.κ S.ρ s z) ≤ Cs * D^n := by
    have h := physicalT3_nativeUV_rawMarkedSector_le_of_outerCaps T.outer T.outerInput T.bulk
      S.A S.markDegree σ hσ B hB hMarked' S.κ.property.le hρ
      (hScale.symm ▸ hG.scale_le_one) hSpace hV (hScale.symm ▸ hb) hn typ
    rw [hScale] at h
    exact h
  have hMassInput := vacuumPlanar_absoluteOuterInput_norm_translate T.outer T.outerInput
    T.bulk hTranslate S.A S.markDegree σ hσ (hMarked'.trans_lt hB)
  have hG' : SourceMergerRowBounds (sourceRGRescaledPairing g s) S.κ s Ci Cg Cp := by
    rw [← hScale]
    exact SourceMergerRowBounds.ofRescaled G hPoint
  have hτ : Real.sqrt Cg / S.ρ ≤ 1 / 8 := by
    apply (div_le_iff₀ hρ).mpr
    linarith only [hGram, Real.sqrt_nonneg Cg]
  obtain ⟨_, hL, hEnvelope, _⟩ := allWord_planarEnvelope_mass_le_of_relativeSectors
    hG' S.κ.property.le hCi.le hCg hρ hτ hSmall hqx hCs hD V hMassInput
    (fun typ => hSectors typ) hOrd (fun hn typ => hMass hn typ)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
  refine (physicalT3_nativeUV_connectedScalar_le_of_correctionEnvelope hEnvelope
    (fun _ _ _ _ => le_rfl) p.T e).trans ?_
  rw [mul_pow]
  have hA : max 1 A ≤ (max 1 A) ^ (j + 1) := le_self_pow₀ (le_max_left ..) (Nat.succ_ne_zero j)
  exact mul_le_mul_of_nonneg_right ((le_max_right 1 A).trans hA) (pow_nonneg hL.le _)

end TiltedIsing.Impl.RG.Packet3

end
