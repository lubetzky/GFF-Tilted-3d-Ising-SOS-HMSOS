-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuarticCollapse
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePreparedQuarticSymbol
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuarticSeed
import TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticRemainder
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import TiltedIsing.Impl.RG.JetKernelTrimScalar
import Mathlib.Tactic

/-! # The prepared four-leg unary contour on common slow tests -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem preparedParentQuarticKernel_smul_unit (D : InfraredShellData) (l : ℕ) (w : ℂ) :
    preparedParentPrintedQuarticKernel D l w = (preparedParentPrintedQuarticKernel D l 1).smul w := by
  have h (n : ℕ) (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
      preparedParentCarryRelative (chartCellSamplingRadius D l) w n a x =
        w * preparedParentCarryRelative (chartCellSamplingRadius D l) 1 n a x := by
    rcases n with _ | _ | _ | _ | n <;>
      simp only [preparedParentCarryRelative, mul_zero]
    split_ifs <;> simp only [preparedParentCarryPairRow, mul_zero] <;> ring
  have hC : preparedParentCarryKernel (chartCellSamplingRadius D l) w =
      (preparedParentCarryKernel (chartCellSamplingRadius D l) 1).smul w := by
    unfold preparedParentCarryKernel
    rw [show preparedParentCarryRelative (chartCellSamplingRadius D l) w =
      (fun n a x => w * preparedParentCarryRelative (chartCellSamplingRadius D l) 1 n a x)
      from funext fun n => funext fun a => funext (h n a)]
    exact JetKernel.ofRelative_smul _ _ _
  apply JetKernel.ext_value
  funext n α x
  simp only [preparedParentPrintedQuarticKernel, hC, JetKernel.add, JetKernel.smul,
    jetLocalQuartic, JetKernel.onsite]
  split_ifs <;> ring

private theorem preparedParentQuarticKernel_lowForm_complex (D : InfraredShellData)
    (w : ℂ) (q : Probe 1 4) :
    (preparedParentPrintedQuarticKernel D 1 w).lowForm 2 (preparedParentCellProbe D q) =
      w * (printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
        localQuartic 1 1 1 (preparedParentChargeProbe q γ)) := by
  rw [preparedParentQuarticKernel_smul_unit, JetKernel.lowForm_smul]
  simpa only [Complex.ofReal_one] using congrArg (w * ·) (printedPrepared_localQuartic_lowForm_eq D le_rfl le_rfl le_rfl 1 q)

private theorem normalizedRawQuartic_lowForm (K : JetKernel chartCellFermi) (z : ℝ) {R : ℝ}
    (φ : JetLowFamily R 4) :
    (K.normalize (1 + (z : ℂ))).lowForm 2 φ = rescaleEven z 1 * K.lowForm 2 φ := by
  rw [← JetKernel.lowForm_smul]
  have h (a : Fin 4 → JetLeg) (x : Fin 4 → Position) :
      (K.normalize (1 + (z : ℂ))).value 4 a x = (K.smul (rescaleEven z 1)).value 4 a x := by
    change (1 + (z : ℂ))⁻¹ ^ 2 * _ = rescaleEven z 1 * _
    simp [rescaleEven, inv_pow, Complex.ofReal_add]
  simp only [JetKernel.lowForm, show 2 + 2 = 4 by decide, h]

/-- The signed four-leg fibre below the valence of a unary bare contour
equals the full printed placement fibre after its quartic subtraction.
The common test includes both starts and the ordered factorial. -/
theorem printedPreparedShellOneBareFibre_hasSum_lowerPreparedQuartic (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (e : BareEndpoint), 1 < e.degree → ∀ (q : Probe 1 4),
      let S := printedPreparedShellOneSeed D a z
      let τ : ShellTree 0 := ⟨0, fun _ => e⟩
      let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
      HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
        (S.term i.val).lowForm 2 (preparedParentCellProbe D q))
        (printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
          ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
            (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) 1 γ)) := by
  obtain ⟨r₀, hr₀, hRaw⟩ := printedPreparedBare_sum_lowerSector_printedFast D
  obtain ⟨r₁, hr₁, hCollapse⟩ := printedPreparedBare_unaryQuartic_collapse D
  obtain ⟨κ, b, hκ, hb, hSeed⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨A, r₂, _, hr₂, hSeed⟩ := hSeed κ b hκ le_rfl le_rfl
  refine ⟨min r₀ (min r₁ r₂), lt_min hr₀ (lt_min hr₁ hr₂), ?_⟩
  intro a z ha hz e he q S τ past
  let t := infraredScale D 1
  let s := infraredScale D 0
  let φ := preparedParentCellProbe D q
  let K (i : PrintedPreparedBareUnarySector e 1) :=
    ((printedPreparedTopOutput D a).term (.inr (.inl (i.val,e)))).normalize (1 + (z : ℂ))
  let F := topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) 1
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hK (i : PrintedPreparedBareUnarySector e 1) : (K i).FiniteAt κ b t := by
    have h := (hSeed a z (ha.trans_le (le_trans (min_le_right _ _) (min_le_right _ _))) hz).1
      (.inr (.inl (i.val, e)))
    have hKn : wickJoinedNormAt (K i) κ b t ≤ (wickJoinedReweight (K i) κ s).pretrimNorm κ b s := by
      rw [show t = s / 2 from infraredScale_succ D 0]
      exact wickJoinedNormAt_half_le_reweight_pretrim (K i) κ b s hκ.le hs
    exact (wickNormAt_le_joinedNormAt (K i) κ b t hκ.le ht.le).trans_lt (hKn.trans_lt h)
  have hprepare (i : PrintedPreparedBareUnarySector e 1) :
      (printedPreparedReceivingRepresentative D 1 (K i)).lowForm 2 φ =
        (K i).lowForm 2 φ +
          (preparedParentPrintedQuarticKernel D 1 (-(2 * ((K i).localReadout t).quartic))).lowForm 2 φ := by
    let κ' := κ / Real.sqrt 2
    have hκ' : 0 < κ' := by dsimp [κ']; positivity
    have hrate : Real.sqrt 2 * κ' = κ := by dsimp [κ']; field_simp
    have h := preparedParentInheritedQuartic_lowForm_of_finiteAt_rate κ' hκ' D 1 le_rfl b hb
      (K i) (hrate ▸ hK i) le_rfl φ (preparedParentCellProbe_summableFirst D le_rfl q)
    have hcorr := receivingQuadratic_value_eq_zero_of_ne_two D 1 (K i) 4 (by decide)
    have hform : (printedPreparedReceivingRepresentative D 1 (K i)).lowForm 2 φ =
        (((chartTwoStartUnitCandidate D).rem 1 (K i)).add
          (preparedParentInheritedQuarticMark D 1 (K i))).lowForm 2 φ := by
      simp only [printedPreparedReceivingRepresentative, JetKernel.lowForm, JetKernel.add,
        show 2 + 2 = 4 by decide, hcorr, add_zero]
    rw [hform]
    exact h
  have h := printedPreparedShellOneBareFibre_hasSum_lowerSector D a z e 1 he q
  change HasSum _ (∑ i : PrintedPreparedBareUnarySector e 1,
    (printedPreparedReceivingRepresentative D 1 (K i)).lowForm 2 φ) at h
  let J := printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
    localQuartic 1 1 1 (preparedParentChargeProbe q γ)
  have hsum : (∑ i : PrintedPreparedBareUnarySector e 1,
      (printedPreparedReceivingRepresentative D 1 (K i)).lowForm 2 φ) =
      (∑ i, (K i).lowForm 2 φ) + (∑ i, -(2 * ((K i).localReadout t).quartic)) * J := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => (hprepare i).trans ?_
    exact congrArg ((K i).lowForm 2 φ + ·) (preparedParentQuarticKernel_lowForm_complex D _ q)
  rw [hsum] at h
  have hW : (∑ i, -(2 * ((K i).localReadout t).quartic)) = -(rescaleEven z 1 * F id 0) := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    exact congrArg Neg.neg (hCollapse a z (ha.trans_le (le_trans (min_le_right _ _) (min_le_left _ _))) e he)
  have hKraw : (∑ i, (K i).lowForm 2 φ) = rescaleEven z 1 * (printedPreparedFibreFactor 4 *
      ∑ γ : Fin 4 → Fin 4, torusPairing (preparedParentChargeProbe q γ) (F γ)) := by
    simp_rw [K, normalizedRawQuartic_lowForm, ← Finset.mul_sum]
    exact congrArg (rescaleEven z 1 * ·) (hRaw a (ha.trans_le (min_le_left _ _)) e 1 he q)
  rw [hW, hKraw] at h
  let uniquePosition : Unique (τ.Positions 0) :=
    ⟨⟨((), fun i => Fin.elim0 i)⟩, fun x => Prod.ext (Subsingleton.elim _ _)
      (funext fun i => Fin.elim0 i)⟩
  have hPair (γ : Fin 4 → Fin 4) :
      (∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
        (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) 1 γ)) =
      rescaleEven z 1 * (torusPairing (preparedParentChargeProbe q γ) (F γ) -
        F id 0 * localQuartic 1 1 1 (preparedParentChargeProbe q γ)) := by
    rw [tsum_fintype, Fintype.sum_unique]
    exact printedPreparedBare_unaryPreparedQuartic_pairing D a (bareCoordinate a) z e he _ _
  simp_rw [hPair, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  convert h using 1 <;> ring

end TiltedIsing.Impl.Reference.GMT17Printed
