-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSelfSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchSeed

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSelfPretrim
import Mathlib.Tactic

/-! # Fresh unary entry marks through the fixed sine trim -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- An actual unary address, including its child address, Wick history,
complete label and distinguished covariance slot. -/
@[expose] noncomputable def FreshSelfMarkIndex (I : Type) : Type :=
  (z : JetKernelOneStepCanonicalSelfIndex) × I × WickMarkedRootIndex z.datum.family

/-- Signed value of an actual marked unary address in the outgoing field units. -/
@[expose] noncomputable def wickFreshSelfRoot {p : Fin 2 → ℝ × ℝ} {I : Type}
    (g dg : JetKernelOneStepPairingData p) (s : ℝ) (ζ : ℂ) (K : I → JetKernel p)
    (i : FreshSelfMarkIndex I) : JetKernel p :=
  wickMarkedRoot g dg s ζ i.1.datum.family i.1.datum.mask (fun _ => K i.2.1) i.2.2

/-- Sum fresh entry marks on canonical unary addresses, retaining each
occurrence in an arbitrary ordinary child family. -/
theorem wickFreshSelf_pretrim_sum_of_shell [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ)
    {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p} {κ b c₁ cΓ R η : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) c₁ cΓ)
    (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) (η * c₁) (η * cΓ))
    (hS : S.HasDisplacementBound R) (hT : T.HasDisplacementBound R) (hR : 0 < R) (hη : 0 < η)
    {I : Type} (K : I → JetKernel p) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ (1 / 96 : ℝ))
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1)
    (hK : ∀ i, wickJoinedNormAt (K i) κ b (infraredScale D k) < ⊤) :
    let s := infraredScale D k
    (∑' i : FreshSelfMarkIndex I,
      (wickJoinedReweight (wickFreshSelfRoot g dg s ζ K i) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (250 * η * (4 * jetKernelOneStepSelfConstant *
        (Real.sqrt ((5 / 4) * cΓ) / b) ^ 2)) * ∑' i, wickJoinedNormAt (K i) κ b s := by
  intro s
  unfold FreshSelfMarkIndex
  rw [ENNReal.tsum_sigma']
  simp_rw [ENNReal.tsum_prod']
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  refine (le_of_eq ?_).trans
    (wickMarkedSelf_pretrim_sum_of_shell D k hκ hb S T hS hT hR hη (K i) ζ hζ hreserve (hK i))
  apply tsum_congr
  intro z
  rw [tsum_fintype]
  rfl

/-- The full old-unit unary input on a prescribed positive shell.
Its two quadratic entries retain their addresses, with zero marked
contribution because a contracted unary vertex needs more than two fields. -/
@[expose] noncomputable def KernelChart.sineFreshSelfInput
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p) : KernelRoots D.p :=
  ((R.insert (D.oldLocal H)).insert ((D.kin (j + 1) (KernelChart.z H)).smul (-1))).insert
    (jetLocalQuartic D.p ((1 + KernelChart.z H) ^ 2 * (H (Fin.last (j + 1))).1.2.2))

private theorem sineFreshSelfInput_replace_quadratic
    (D : KernelChart) (hD : D.loc = .sine) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (dg : JetKernelOneStepPairingData D.p) (i : FreshSelfMarkIndex (D.sineFreshSelfInput H R).Ix) :
    let s := infraredScale D.shell (j + 1)
    let ζ := 1 + KernelChart.z H
    let Q := jetLocalQuartic D.p (ζ ^ 2 * (H (Fin.last (j + 1))).1.2.2)
    let U := (((R.insert (JetKernel.zero D.p)).insert (JetKernel.zero D.p)).insert Q)
    wickFreshSelfRoot (D.oldUnitPair H) dg s ζ (D.sineFreshSelfInput H R).term i =
      wickFreshSelfRoot (D.oldUnitPair H) dg s ζ U.term i := by
  intro s ζ Q U
  rcases i with ⟨z, a | a | a | a, o⟩
  · rfl
  · let K := (D.kin (j + 1) (KernelChart.z H)).smul (-1)
    have hK (n : ℕ) (hn : 2 < n) (l : Fin n → JetLeg) (x : Fin n → Pt) :
        K.value n l x = 0 := by
      dsimp only [K]
      rw [D.kin_sub_sine_value hD]
      simp [sineSlope_value_eq_zero_of_ne_two _ _ _ hn.ne']
    exact (wickMarkedRoot_self_eq_zero_of_quadratic z _ dg s ζ K hK o).trans
      (wickMarkedRoot_self_eq_zero_of_quadratic z _ dg s ζ (JetKernel.zero D.p) (by intros; rfl) o).symm
  · let K := D.oldLocal H
    have hK (n : ℕ) (hn : 2 < n) (l : Fin n → JetLeg) (x : Fin n → Pt) :
        K.value n l x = 0 := by
      dsimp only [K]
      rw [D.oldLocal_sine_value hD H]
      simp [jetLocalQuadratic, JetKernel.onsite, hn.ne',
        sineSlope_value_eq_zero_of_ne_two _ _ _ hn.ne']
    exact (wickMarkedRoot_self_eq_zero_of_quadratic z _ dg s ζ K hK o).trans
      (wickMarkedRoot_self_eq_zero_of_quadratic z _ dg s ζ (JetKernel.zero D.p) (by intros; rfl) o).symm
  · rfl

private theorem selfInput_joinedMass_insert {p : Fin 2 → ℝ × ℝ}
    (R : KernelRoots p) (K : JetKernel p) (κ b s : ℝ) :
    (∑' i, wickJoinedNormAt ((R.insert K).term i) κ b s) =
      wickJoinedNormAt K κ b s + ∑' i, wickJoinedNormAt (R.term i) κ b s := by
  change (∑' i : Unit ⊕ R.Ix, wickJoinedNormAt ((R.insert K).term i) κ b s) = _
  rw [ENNReal.summable.tsum_sum ENNReal.summable, tsum_fintype, Fintype.sum_unique]
  rfl

/-- The original unary marks on a positive sine shell. The two local
quadratics cost zero and the surviving local quartic is paid at its
ordinary old-unit activity. -/
theorem KernelChart.sineFreshSelf_pretrim_sum_of_joined [JetSamplingKernel]
    (D : KernelChart) (hD : D.loc = .sine) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    {dg : JetKernelOneStepPairingData D.p} {κ b c₁ cΓ radius η : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (S : JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell (j + 1)) c₁ cΓ)
    (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell (j + 1)) (η * c₁) (η * cΓ))
    (hS : S.HasDisplacementBound radius) (hT : T.HasDisplacementBound radius)
    (hr : 0 < radius) (hη : 0 < η)
    (hz : ‖KernelChart.z H‖ ≤ (1 / 96 : ℝ))
    (hreserve : 1 / Real.sqrt (2 * ‖1 + KernelChart.z H‖) +
      4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1) :
    let s := infraredScale D.shell (j + 1)
    let ζ := 1 + KernelChart.z H
    (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) →
    let U := D.sineFreshSelfInput H R
    let K := wickFreshSelfRoot (D.oldUnitPair H) dg s ζ U.term
    (∑' i, (wickJoinedReweight (K i) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (250 * η * (4 * jetKernelOneStepSelfConstant *
        (Real.sqrt ((5 / 4) * cΓ) / b) ^ 2)) *
        (ENNReal.ofReal (b ^ 4 * ‖ζ ^ 2 * (H (Fin.last (j + 1))).1.2.2‖) +
          ∑' i, wickJoinedNormAt (R.term i) κ b s) := by
  intro s ζ hR U K
  let Q := jetLocalQuartic D.p (ζ ^ 2 * (H (Fin.last (j + 1))).1.2.2)
  let Z := JetKernel.zero D.p
  let V := ((R.insert Z).insert Z).insert Q
  have hQ := wickJoinedNormAt_jetLocalQuartic_le D.p
    (ζ ^ 2 * (H (Fin.last (j + 1))).1.2.2) κ b s S.scale_pos
  have hZ : wickJoinedNormAt Z κ b s = 0 := by simp [Z, wickJoinedNormAt, JetKernel.zero]
  have hV (i : V.Ix) : wickJoinedNormAt (V.term i) κ b s < ⊤ := by
    rcases i with a | a | a | a
    · exact hQ.trans_lt ENNReal.ofReal_lt_top
    · change wickJoinedNormAt Z κ b s < ⊤
      rw [hZ]
      exact ENNReal.zero_lt_top
    · change wickJoinedNormAt Z κ b s < ⊤
      rw [hZ]
      exact ENNReal.zero_lt_top
    · exact hR a
  have hζ : ‖ζ - 1‖ ≤ (1 / 96 : ℝ) := by simpa only [ζ, add_sub_cancel_left] using hz
  have hsum := wickFreshSelf_pretrim_sum_of_shell D.shell (j + 1) hκ hb S T hS hT hr hη V.term ζ hζ hreserve hV
  change (∑' i : FreshSelfMarkIndex U.Ix,
    (wickJoinedReweight (wickFreshSelfRoot (D.oldUnitPair H) dg s ζ U.term i) κ s).pretrimNorm κ b s) ≤ _
  have he : (∑' i : FreshSelfMarkIndex U.Ix,
      (wickJoinedReweight (wickFreshSelfRoot (D.oldUnitPair H) dg s ζ U.term i) κ s).pretrimNorm κ b s) =
      ∑' i : FreshSelfMarkIndex V.Ix,
        (wickJoinedReweight (wickFreshSelfRoot (D.oldUnitPair H) dg s ζ V.term i) κ s).pretrimNorm κ b s := by
    apply tsum_congr
    intro i
    exact congrArg (fun J : JetKernel D.p => (wickJoinedReweight J κ s).pretrimNorm κ b s)
      (sineFreshSelfInput_replace_quadratic D hD H R dg i)
  rw [he]
  refine hsum.trans (mul_le_mul_right ?_ _)
  rw [show (∑' i, wickJoinedNormAt (V.term i) κ b s) =
      wickJoinedNormAt Q κ b s + ∑' i, wickJoinedNormAt (R.term i) κ b s by
    dsimp only [V]
    rw [selfInput_joinedMass_insert, selfInput_joinedMass_insert, selfInput_joinedMass_insert,
      hZ, zero_add, zero_add]]
  exact add_le_add hQ le_rfl

/-- The actual fresh unary entry marks give a fixed-trim seed as well
as the untrimmed action and local readout bounds. -/
theorem KernelChart.sineFreshSelf_seed_of_joined
    (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p),
      ∀ {dg : JetKernelOneStepPairingData D.p} {b c₁ cΓ radius η : ℝ}, 1 ≤ b →
      let s := infraredScale D.shell (j + 1)
      let t := infraredScale D.shell (j + 2)
      @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
      ∀ (S : JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
        (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ)),
      S.HasDisplacementBound radius → T.HasDisplacementBound radius →
      0 < radius → 0 < η →
      ‖KernelChart.z H‖ ≤ (1 / 96 : ℝ) →
      let ζ := 1 + KernelChart.z H
      let τ := Real.sqrt ((5 / 4) * cΓ) / b
      1 / Real.sqrt (2 * ‖ζ‖) + 4 * τ ≤ 1 →
      ∀ x : ℝ, 0 ≤ x →
      (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal x →
      let m := η * τ ^ 2 * (x + b ^ 4 * ‖ζ ^ 2 * (H (Fin.last (j + 1))).1.2.2‖)
      let U := D.sineFreshSelfInput H R
      let K := wickFreshSelfRoot (D.oldUnitPair H) dg s ζ U.term
      (∑' i, (K i).normAt κ b t) ≤ ENNReal.ofReal (C * m) ∧
      (∑' i, ENNReal.ofReal ‖jetFlowLocalEncode ((K i).localReadout t)‖) ≤ ENNReal.ofReal (C * m) ∧
      (∑' i, wickJoinedNormAt (D.rem (j + 2) (K i)) κ b t) ≤ ENNReal.ofReal (C * m) := by
  obtain ⟨cap, hcap, htrim⟩ := D.markedFamilies_readout_and_sineRem_of_pretrim hD
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨L, hL, htrim⟩ := htrim κ hκ hκcap
  have hCs : 0 < jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  let U₀ := 250 * (4 * jetKernelOneStepSelfConstant)
  refine ⟨max 1 L * U₀, by dsimp only [U₀]; positivity, ?_⟩
  intro j H R dg b c₁ cΓ radius η hb s t hvalid S T hS hT hr hη hz ζ τ hres x hx hsum m U K
  letI samplingKernel : JetSamplingKernel := D.sampler
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hR (i : R.Ix) : wickJoinedNormAt (R.term i) κ b s < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hsum.trans_lt ENNReal.ofReal_lt_top)
  have hpre := D.sineFreshSelf_pretrim_sum_of_joined hD H R hκ.le hb' S T hS hT hr hη hz hres hR
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hmass : (∑' i, (wickJoinedReweight (K i) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (U₀ * m) := by
    let q := b ^ 4 * ‖ζ ^ 2 * (H (Fin.last (j + 1))).1.2.2‖
    have hadd : ENNReal.ofReal q + (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤
        ENNReal.ofReal q + ENNReal.ofReal x := add_le_add le_rfl hsum
    refine hpre.trans ((mul_le_mul_right hadd _).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by dsimp only [q]; positivity) hx, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [U₀, m, τ, q]
    ring
  obtain ⟨ha, hl, ht⟩ := htrim b hb (j + 1) hvalid K (U₀ * m) hmass
  have hU₀ : 0 ≤ U₀ := by dsimp only [U₀]; positivity
  refine ⟨ha.trans ?_, hl.trans ?_, ht.trans ?_⟩
  · apply ENNReal.ofReal_le_ofReal
    have hOne : 1 ≤ max 1 L := le_max_left _ _
    exact le_mul_of_one_le_left (mul_nonneg hU₀ hm) hOne |>.trans_eq (mul_assoc _ _ _).symm
  all_goals
    apply ENNReal.ofReal_le_ofReal
    change L * (U₀ * m) ≤ (max 1 L * U₀) * m
    rw [mul_assoc (max 1 L) U₀ m]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hU₀ hm)

end TiltedIsing.Impl.RG.Packet3
