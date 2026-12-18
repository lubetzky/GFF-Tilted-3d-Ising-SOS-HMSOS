-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryTrim
public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticVertex
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineFixedTrim
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedEndpoint
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLeafSupport
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedSeed
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryGap
import TiltedIsing.Impl.RG.JetKernelSymbolJets
import TiltedIsing.Impl.RG.JetKernelOriginReadoutBound
import TiltedIsing.Impl.RG.JetKernelTrimScalar
import TiltedIsing.Impl.RG.JetKernelLowFormAbsoluteAlgebra
import Mathlib.Tactic

/-! # The signed inherited onsite subtraction in the receiving norm -/

public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- One negative inherited mark, indexed by the same raw child as the
sine remainder. The incoming kernel is expressed in the field units
at which its quartic is read. -/
@[expose] noncomputable def preparedParentInheritedQuarticMark
    (D : InfraredShellData) (l : ℕ) (K : JetKernel chartCellFermi) : JetKernel chartCellFermi :=
  @JetKernel.trim chartCellSampler _ (preparedParentCarryKernel (chartCellSamplingRadius D l)
    (-(2 * (K.localReadout (infraredScale D l)).quartic))) D l

private theorem nativeTrim_value_four_eq_of_eq (D : InfraredShellData) (l : ℕ)
    (K L : JetKernel chartCellFermi) (h : K.value 4 = L.value 4) :
    (@JetKernel.trim chartCellSampler _ K D l).value 4 =
      (@JetKernel.trim chartCellSampler _ L D l).value 4 := by
  letI sampler : JetSamplingKernel := chartCellSampler
  have hr (a : Fin 4 → JetLeg) (z : RGAnchoredPositionTuple 3) :
      K.trimRelativeCoefficients D l 3 a z = L.trimRelativeCoefficients D l 3 a z := by
    simp only [JetKernel.trimRelativeCoefficients, JetKernel.quarticTrimCoefficient, h]
  have he (a : Fin 4 → JetLeg) (x : Fin 4 → Position) :
      jetRestoreRelative chartCellFermi (K.trimRelativeCoefficients D l) 4 a x =
        jetRestoreRelative chartCellFermi (L.trimRelativeCoefficients D l) 4 a x := by
    simp only [jetRestoreRelative, hr]
  funext a x
  change K.retainIrrelevant.value 4 a x + jetAntisymmetrize
      (jetRestoreRelative chartCellFermi (K.trimRelativeCoefficients D l)) 4 a x =
    L.retainIrrelevant.value 4 a x + jetAntisymmetrize
      (jetRestoreRelative chartCellFermi (L.trimRelativeCoefficients D l)) 4 a x
  simp only [JetKernel.retainIrrelevant, h, jetAntisymmetrize, he]

private theorem centeredQuartic_neg (c : ℂ) :
    jetLocalQuartic chartCellFermi (-c) = (jetLocalQuartic chartCellFermi c).smul (-1) := by
  apply JetKernel.ext_value
  funext n a x
  simp [jetLocalQuartic, JetKernel.onsite, JetKernel.smul]

/-- On the common quartic tests the checkerboard sine remainder plus
the negative inherited mark subtracts the full two-start printed
quartic from the same raw kernel. Both parts of the subtraction are
tested before taking the receiving norm. -/
theorem preparedParentInheritedQuartic_lowForm_of_finiteAt_rate
    (κ : ℝ) (hκ : 0 < κ) :
      ∀ (D : InfraredShellData) (l : ℕ), 1 ≤ l → ∀ (b : ℝ), 1 ≤ b →
      ∀ (K : JetKernel chartCellFermi), K.FiniteAt (Real.sqrt 2 * κ) b (infraredScale D l) →
      ∀ {R : ℝ}, R ≤ chartCellSamplingRadius D l →
      ∀ (φ : JetLowFamily R 4), φ.SummableFirst →
        let A := chartTwoStartUnitCandidate D
        let c := (K.localReadout (infraredScale D l)).quartic
        ((A.rem l K).add (preparedParentInheritedQuarticMark D l K)).lowForm 2 φ =
          K.lowForm 2 φ + (preparedParentPrintedQuarticKernel D l (-(2 * c))).lowForm 2 φ := by
  obtain ⟨κM, _, hκM, _, hMark⟩ := preparedParentCarryKernel_trim_at_receiver
  intro D l hl b hb K hK R hR φ hφ A c
  let s := infraredScale D l
  let d := chartCellSamplingRadius D l
  let w : ℂ := -(2 * c)
  let J := preparedParentCarryKernel d w
  let T := @JetKernel.trim chartCellSampler _ K D l
  let M := preparedParentInheritedQuarticMark D l K
  let L := jetLocalQuartic chartCellFermi (w / 2)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hκ' : 0 < Real.sqrt 2 * κ := by positivity
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hRπ : R ≤ Real.pi := hR.trans ((chartCellSamplingRadius_lt D l).le.trans (by linarith [Real.pi_pos]))
  obtain ⟨C₀, cap₀, _, hcap₀, hCarry⟩ := preparedParentCarryKernel_receiving_bound
  obtain ⟨cap₁, hcap₁, hTrim⟩ := chartCellSampler_trim_normAt_le
  let k := min κ (min κM (min cap₀ cap₁))
  have hk : 0 < k := lt_min hκ (lt_min hκM (lt_min hcap₀ hcap₁))
  have hkκ : k ≤ κ := min_le_left _ _
  have hkM : k ≤ κM := (min_le_right _ _).trans (min_le_left _ _)
  have hk₀ : k ≤ cap₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hk₁ : k ≤ cap₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hJfin : J.FiniteAt k b s := by
    have h := hCarry D l l hl le_rfl b w
    have hr : 0 < radius l := by unfold radius; positivity
    rw [div_self hr.ne', mul_one] at h
    have hnorm := (JetKernel.normAt_le_of_spatialWeight_le J (ρ := b) hs.le hk₀).trans h
    exact hnorm.trans_lt ENNReal.ofReal_lt_top
  have ht : (A.rem l K).value 4 = T.value 4 := by
    letI sampler : JetSamplingKernel := chartCellSampler
    have h := A.sineRem_eq_trim_sub_sineSlopes rfl l K hκ' hb hK
      (chartCellSampler_valid D l)
    rw [h]
    let P := JetKernel.finSum (fun wa : Fin 2 × Fin 2 =>
      (sineSlope chartCellFermi wa.1 wa.2).smul ((K.localReadout s).slope wa.1 wa.2))
    have hp : P.value 4 = (JetKernel.zero chartCellFermi).value 4 := by
      funext a x
      simp [P, JetKernel.finSum, JetKernel.smul, JetKernel.zero,
        fun wa : Fin 2 × Fin 2 => sineSlope_value_eq_zero_of_ne_two
          chartCellFermi wa.1 wa.2 (by decide : 4 ≠ 2) a x]
    have hv := nativeTrim_value_four_eq_of_eq D l P _ hp
    have hzero : (JetKernel.zero chartCellFermi).IsIrrelevant := by
      exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    rw [hzero.trim_eq D l] at hv
    funext a x
    change T.value 4 a x + (-1) * (@JetKernel.trim chartCellSampler _ P D l).value 4 a x = _
    rw [hv]
    simp [JetKernel.zero]
  have hMfin : M.FiniteAt k b s :=
    ((JetKernel.normAt_le_of_spatialWeight_le M (ρ := b) hs.le hkM).trans
      (hMark D l hl b hb' w).2.1).trans_lt ENNReal.ofReal_lt_top
  have hMform : M.lowForm 2 φ = J.lowForm 2 φ :=
    (hMark D l hl b hb' w).2.2 hR 2 φ hφ
  have hTfin : T.FiniteAt k b s := by
    obtain ⟨C₁, _, h₁⟩ := hTrim k hk hk₁
    have h := h₁ D (l - 1) b chartCellFermi K
    simp only [Nat.sub_add_cancel hl] at h
    refine h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact (JetKernel.normAt_le_of_spatialWeight_le K (ρ := b) hs.le
      (mul_le_mul_of_nonneg_left hkκ (Real.sqrt_nonneg _))).trans_lt hK
  have hLfin : L.FiniteAt k b s :=
    (jetLocalQuartic_normAt_le chartCellFermi (w / 2) k b s hs).trans_lt ENNReal.ofReal_lt_top
  have hT := @JetKernel.FiniteAt.trim_quartic_lowForm_subtraction chartCellSampler _ K
    _ b s R hK hκ' hb' hs D l (chartCellSampler_valid D l) hR hRπ φ hφ
  let E := JetKernel.localize chartCellFermi s (K.localReadout s)
  have hEfin : E.FiniteAt (Real.sqrt 2 * κ) b s := JetKernel.localize_finiteAt _ _ _ _ _
  change T.lowForm 2 φ = (K.add (E.smul (-1))).lowForm 2 φ at hT
  rw [hK.lowForm_add (hEfin.smul (-1)) hκ'.le hb' hs 2 φ hφ,
    JetKernel.lowForm_smul, JetKernel.localize_lowForm_quartic] at hT
  have hL : L = (jetLocalQuartic chartCellFermi c).smul (-1) := by
    dsimp only [L, w]
    rw [show -(2 * c) / 2 = -c by ring, centeredQuartic_neg]
  change ((A.rem l K).add M).lowForm 2 φ =
    K.lowForm 2 φ + (L.add J).lowForm 2 φ
  have he : ((A.rem l K).add M).lowForm 2 φ = (T.add M).lowForm 2 φ := by
    simp only [JetKernel.lowForm, JetKernel.add, ht, show 2 + 2 = 4 by decide]
  rw [he, hTfin.lowForm_add hMfin hk.le hb' hs 2 φ hφ,
    hLfin.lowForm_add hJfin hk.le hb' hs 2 φ hφ, hMform, hT, hL, JetKernel.lowForm_smul]
  ring

/-- The uniform-rate form of the quartic receiving test. -/
theorem preparedParentInheritedQuartic_lowForm_of_finiteAt :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (D : InfraredShellData) (l : ℕ), 1 ≤ l → ∀ (b : ℝ), 1 ≤ b →
      ∀ (K : JetKernel chartCellFermi), K.FiniteAt (Real.sqrt 2 * κ) b (infraredScale D l) →
      ∀ {R : ℝ}, R ≤ chartCellSamplingRadius D l →
      ∀ (φ : JetLowFamily R 4), φ.SummableFirst →
        let A := chartTwoStartUnitCandidate D
        let c := (K.localReadout (infraredScale D l)).quartic
        ((A.rem l K).add (preparedParentInheritedQuarticMark D l K)).lowForm 2 φ =
          K.lowForm 2 φ + (preparedParentPrintedQuarticKernel D l (-(2 * c))).lowForm 2 φ :=
  ⟨1, one_pos, preparedParentInheritedQuartic_lowForm_of_finiteAt_rate 1 one_pos⟩

/-- An irrelevant child carries no constant quartic coefficient to
subtract again at the next preparation. -/
theorem preparedParentInheritedQuarticMark_eq_zero_of_irrelevant
    (D : InfraredShellData) (l : ℕ) {K : JetKernel chartCellFermi}
    (hK : K.IsIrrelevant) :
    preparedParentInheritedQuarticMark D l K = JetKernel.zero chartCellFermi := by
  letI sampler : JetSamplingKernel := chartCellSampler
  have hc : (K.localReadout (infraredScale D l)).quartic = 0 :=
    hK.quartic_symbol_zero id
  have hz : preparedParentCarryKernel (chartCellSamplingRadius D l) 0 =
      JetKernel.zero chartCellFermi := by
    apply JetKernel.ofRelative_eq_zero
    intro n a x
    rcases n with _ | _ | _ | _ | n <;>
      simp [preparedParentCarryRelative, preparedParentCarryPairRow]
  have hzero : (JetKernel.zero chartCellFermi).IsIrrelevant :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  simp only [preparedParentInheritedQuarticMark, hc, mul_zero, neg_zero, hz, hzero.trim_eq]

/-- The carry part of the fixed remainder on an already irrelevant
child is unchanged. The signed inherited correction does not create
another birth along its all-slow continuation. -/
theorem preparedParentInheritedQuarticRem_eq_of_irrelevant_finiteAt
    (D : InfraredShellData) (l : ℕ) {K : JetKernel chartCellFermi} {κ b : ℝ}
    (hK : K.IsIrrelevant) (hfin : K.FiniteAt κ b (infraredScale D l)) (hκ : 0 < κ)
    (hb : 0 < b) :
    let A := chartTwoStartUnitCandidate D
    (A.rem l K).add (preparedParentInheritedQuarticMark D l K) = K := by
  intro A
  have hs : 0 < infraredScale D l := div_pos D.dStar.property (by positivity)
  have hr := A.sineRem_eq_of_irrelevant_finiteAt rfl l K hK hκ hb hs hfin
  rw [preparedParentInheritedQuarticMark_eq_zero_of_irrelevant D l hK, hr]
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.add, JetKernel.zero]

private theorem inheritedQuarticMark_zero_of_four_lt
    (D : InfraredShellData) (l : ℕ) (K : JetKernel chartCellFermi)
    (n : ℕ) (hn : 4 < n) (a : Fin n → JetLeg) (x : Fin n → Position) :
    (preparedParentInheritedQuarticMark D l K).value n a x = 0 := by
  let J := preparedParentCarryKernel (chartCellSamplingRadius D l)
    (-(2 * (K.localReadout (infraredScale D l)).quartic))
  change (@JetKernel.trim chartCellSampler _ J D l).value n a x = 0
  rw [@JetKernel.trim_value_of_degree_ne chartCellSampler _ J D l n
    (by omega) (by omega) a x]
  apply JetKernel.ofRelative_support_pred _ _ (fun {n} _ => n ≤ 4) (by intros; rfl) ?_
    n a x (by omega)
  intro q α y hq
  rcases q with _ | _ | _ | _ | q <;> simp_all [preparedParentCarryRelative]

private theorem inheritedQuarticMark_joinedMass_of_rawMass :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧ ∀ {κ : ℝ}, 0 ≤ κ → κ ≤ κ₀ →
      ∀ (D : InfraredShellData) (l : ℕ), 1 ≤ l → ∀ (b : ℝ), 1 ≤ b →
      ∀ {I : Type} (K : I → JetKernel chartCellFermi),
        let s := infraredScale D l
        (∑' i, (K i).normAt κ b s) < ⊤ →
        (∑' i, wickJoinedNormAt (preparedParentInheritedQuarticMark D l (K i)) κ b s) ≤
          ENNReal.ofReal (C * radius l) * (∑' i, (K i).normAt κ b s) := by
  obtain ⟨κ₀, C, hκ₀, hC, hBound⟩ := preparedParentCarryKernel_trim_at_receiver
  refine ⟨κ₀, 48 * C, hκ₀, by positivity, ?_⟩
  intro κ hκ hcap D l hl b hb I K s hmass
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hr : 0 ≤ radius l := by unfold radius; positivity
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  let c := ((K i).localReadout s).quartic
  let M := preparedParentInheritedQuarticMark D l (K i)
  have hfin : (K i).FiniteAt κ b s := (ENNReal.le_tsum i).trans_lt hmass
  have hcoef := hfin.localReadout_quartic_bound hκ (zero_lt_one.trans_le hb) hs
  have hmark := (hBound D l hl b (zero_lt_one.trans_le hb) (-(2 * c))).2.1
  rw [norm_neg, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hmark
  have hThin : wickJoinedNormAt M κ b s ≤ M.normAt κ b s :=
    wickJoinedNormAt_le_normAt_of_degree_le_four M κ b s hs.le
      (inheritedQuarticMark_zero_of_four_lt D l (K i))
  have hmon := JetKernel.normAt_le_of_spatialWeight_le M (ρ := b) hs.le hcap
  refine (hThin.trans (hmon.trans hmark)).trans ?_
  rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 48 * C * radius l)]
  apply ENNReal.ofReal_le_ofReal
  calc
    C * b ^ 4 * (2 * ‖c‖) * radius l = (2 * C * radius l) * (b ^ 4 * ‖c‖) := by ring
    _ ≤ (2 * C * radius l) * (24 * ((K i).normAt κ b s).toReal) :=
      mul_le_mul_of_nonneg_left hcoef (by positivity)
    _ = _ := by ring

/-- Add the localized inherited quartic correction on the same child
addresses as the sine remainders. The additional joined mass spends
one receiving radius against the raw family. -/
theorem preparedParentInheritedQuarticRem_joinedMass_of_rawMass :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧ ∀ {κ : ℝ}, 0 ≤ κ → κ ≤ κ₀ →
      ∀ (D : InfraredShellData) (l : ℕ), 1 ≤ l → ∀ (b : ℝ), 1 ≤ b →
      ∀ {I : Type} (K : I → JetKernel chartCellFermi),
        let s := infraredScale D l
        let A := chartTwoStartUnitCandidate D
        (∑' i, (K i).normAt κ b s) < ⊤ →
        (∑' i, wickJoinedNormAt ((A.rem l (K i)).add
          (preparedParentInheritedQuarticMark D l (K i))) κ b s) ≤
          (∑' i, wickJoinedNormAt (A.rem l (K i)) κ b s) +
            ENNReal.ofReal (C * radius l) * (∑' i, (K i).normAt κ b s) := by
  obtain ⟨κ₀, C, hκ₀, hC, hMass⟩ := inheritedQuarticMark_joinedMass_of_rawMass
  refine ⟨κ₀, C, hκ₀, hC, ?_⟩
  intro κ hκ hcap D l hl b hb I K s A hK
  let M := fun i => preparedParentInheritedQuarticMark D l (K i)
  let T := fun i => A.rem l (K i)
  let N (J : JetKernel chartCellFermi) := wickJoinedNormAt J κ b s
  calc
    _ ≤ ∑' i, (N (T i) + N (M i)) :=
      ENNReal.tsum_le_tsum fun i => wickJoinedNormAt_add_le (T i) (M i) κ b s
    _ ≤ _ := by
      rw [ENNReal.tsum_add]
      exact add_le_add le_rfl (hMass hκ hcap D l hl b hb K hK)

end TiltedIsing.Impl.Reference.GMT17NativeShell
