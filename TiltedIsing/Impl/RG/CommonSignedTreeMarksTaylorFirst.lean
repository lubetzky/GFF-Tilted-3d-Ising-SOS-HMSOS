-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksFirstSelf
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainBranchSum
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelEndpointSeed

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedContract
import TiltedIsing.Impl.RG.JetKernelLocalSupport
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutLinearity
import TiltedIsing.Impl.RG.ReferencePlanarActualSourceShell
import Mathlib.Tactic

/-! # The initial covariance marks under the fixed Taylor trim -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

private theorem wickJoinedNormAt_transport {p p' : Fin 2 → ℝ × ℝ}
    (h : p = p') (K : JetKernel p) (κ b s : ℝ) :
    wickJoinedNormAt (h ▸ K : JetKernel p') κ b s = wickJoinedNormAt K κ b s := by
  cases h
  rfl

theorem KernelChart.taylorInitialRoots_joinedMass_of_endpoint
    (D : KernelChart) (hD : D.loc = .taylor)
    (κ : {x : ℝ // 0 < x}) (b : ℝ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ConditionalRGDegreeParameter), b ≤ ε.val⁻¹ →
      ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
        (δ : ℝ), 0 ≤ δ →
        conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤ ENNReal.ofReal δ →
        let V : JetKernel D.p := hp ▸ W.toJetKernel
        let R := D.initialRoots V
        (∑' i, wickJoinedNormAt (R.term i) κ.val b (infraredScale D.shell 0)) ≤
          ENNReal.ofReal (C * δ) := by
  obtain ⟨C, hC, hseed⟩ := D.taylorInitialRoots_mass_of_endpoint hD κ b hb
  refine ⟨1 + 2 * C, by linarith, ?_⟩
  intro ε hbε W hp δ hδ hW V R
  let s := infraredScale D.shell 0
  let L := D.embed 0 (V.localReadout s)
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have hs₀ : s = D.shell.dStar.val := by simp [s, infraredScale]
  have hV : wickJoinedNormAt V κ.val b s ≤ ENNReal.ofReal δ := by
    have he : wickJoinedNormAt V κ.val b s = wickJoinedNormAt W.toJetKernel κ.val b s :=
      wickJoinedNormAt_transport hp W.toJetKernel _ _ _
    rw [he, hs₀]
    exact (wickJoinedNormAt_toJetKernel_le_endpointNorm W ε D.shell.dStar κ b (by linarith) hbε).trans hW
  have hL : L.normAt κ.val b s ≤ ENNReal.ofReal (C * δ) :=
    (ENNReal.le_tsum (f := fun i : R.Ix => (R.term i).normAt κ.val b s) false).trans
      (hseed ε hbε W hp δ hδ hW)
  have hWLoc : wickJoinedNormAt L κ.val b s ≤ ENNReal.ofReal (C * δ) := by
    refine (wickJoinedNormAt_le_normAt_of_degree_le_four L _ _ _ hs ?_).trans hL
    intro n hn a x
    by_contra hne
    have hlocal : L = JetKernel.localize D.p s (V.localReadout s) := by
      simp [L, KernelChart.embed, hD, s]
    rw [hlocal] at hne
    exact (not_le_of_gt hn) (JetKernel.localize_degree_jets D.p s (V.localReadout s) n a x hne).1
  change (∑' i : Bool, wickJoinedNormAt (if i then V.add (L.smul (-1)) else L) κ.val b s) ≤ _
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ite_false, ite_true, add_comm]
  calc
    _ ≤ wickJoinedNormAt L κ.val b s +
        (wickJoinedNormAt V κ.val b s + wickJoinedNormAt L κ.val b s) := by
      apply add_le_add_right
      simpa only [wickJoinedNormAt_neg] using wickJoinedNormAt_add_le V (L.smul (-1)) κ.val b s
    _ ≤ ENNReal.ofReal (C * δ) + (ENNReal.ofReal δ + ENNReal.ofReal (C * δ)) :=
      add_le_add hWLoc (add_le_add hV hWLoc)
    _ = _ := by
      rw [← ENNReal.ofReal_add hδ (mul_nonneg hC.le hδ),
        ← ENNReal.ofReal_add (mul_nonneg hC.le hδ) (by positivity)]
      congr 1
      ring

private theorem taylorFirstInput_joinedMass_le (D : KernelChart) (hD : D.loc = .taylor)
    (V : JetKernel D.p) (H : Hist 0) (hz : KernelChart.z H = 0) (κ b : ℝ) :
    let s := infraredScale D.shell 0
    let R := D.rootInput H (D.initialRoots V)
    (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤
      ∑' i, wickJoinedNormAt ((D.initialRoots V).term i) κ b s := by
  intro s R
  let Q := D.initialRoots V
  have hkin : (D.kin 0 0).smul (-1) = JetKernel.zero D.p := by
    apply JetKernel.ext_value
    funext n a x
    simp [KernelChart.kin, KernelChart.embed, hD, JetKernel.localize, JetKernel.add,
      JetKernel.finSum, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, JetKernel.smul,
      JetKernel.zero]
  have hnormalize : JetKernel.normalize (p := D.p) 1 = id := by
    funext K
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize]
  have hR : R = Q.insert (JetKernel.zero D.p) := by
    change (Q.insert ((D.kin 0 (KernelChart.z H)).smul (-1))).map
      (JetKernel.normalize (1 + KernelChart.z H)) = _
    rw [hz, add_zero, hkin, hnormalize]
    rfl
  rw [hR]
  change (∑' i : Unit ⊕ Q.Ix, wickJoinedNormAt
    (Sum.elim (fun _ => JetKernel.zero D.p) Q.term i) κ b s) ≤ _
  have he : (fun i : Unit ⊕ Q.Ix => wickJoinedNormAt
      (Sum.elim (fun _ => JetKernel.zero D.p) Q.term i) κ b s) =
      Sum.elim (fun _ => 0) (fun i => wickJoinedNormAt (Q.term i) κ b s) := by
    funext i
    cases i <;> simp [wickJoinedNormAt, JetKernel.zero]
  rw [he, ENNReal.summable.tsum_sum ENNReal.summable]
  change (∑' _ : Unit, (0 : ENNReal)) + (∑' i, wickJoinedNormAt (Q.term i) κ b s) ≤
    ∑' i, wickJoinedNormAt (Q.term i) κ b s
  rw [tsum_zero, zero_add]

/-- The actual prepared Taylor endpoint has joined incoming activity
bounded by the endpoint budget with spatial reserve. -/
theorem KernelChart.taylorFirst_preparedJoinedMass_of_endpoint
    (D : KernelChart) (hD : D.loc = .taylor) (κ : {x : ℝ // 0 < x}) (b : ℝ) (hb : 1 ≤ b) :
    ∃ M : ℝ, 0 < M ∧
      ∀ ε : ConditionalRGDegreeParameter, b ≤ ε.val⁻¹ →
      ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
        (δ : ℝ), 0 ≤ δ →
      let θ : {x : ℝ // 0 < x} :=
        ⟨Real.sqrt 2 * κ.val, mul_pos (Real.sqrt_pos.2 (by norm_num)) κ.property⟩
      conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
      ∀ (H : Hist 0), KernelChart.z H = 0 →
      let s := infraredScale D.shell 0
      let V : JetKernel D.p := hp ▸ W.toJetKernel
      let R := D.rootInput H (D.initialRoots V)
      (∑' i, wickJoinedNormAt (R.term i) κ.val b s) ≤ ENNReal.ofReal (M * δ) := by
  let θ : {x : ℝ // 0 < x} :=
    ⟨Real.sqrt 2 * κ.val, mul_pos (Real.sqrt_pos.2 (by norm_num)) κ.property⟩
  obtain ⟨M, hM, hseed⟩ := D.taylorInitialRoots_joinedMass_of_endpoint hD θ b hb
  refine ⟨M, hM, ?_⟩
  intro ε hbε W hp δ hδ θ' hW H hz s V R
  have hκθ : κ.val ≤ θ.val := le_mul_of_one_le_left κ.property.le (by norm_num)
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have hmono (K : JetKernel D.p) : wickJoinedNormAt K κ.val b s ≤ wickJoinedNormAt K θ.val b s := by
    unfold wickJoinedNormAt
    apply ENNReal.tsum_le_tsum
    intro n
    apply mul_le_mul_right
    apply ENNReal.tsum_le_tsum
    intro a
    apply ENNReal.tsum_le_tsum
    intro x
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have hx : 0 ≤ wickSpatialLength (wickSpatialSites s x.val) :=
      (Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκθ hx)) (pow_nonneg hs _)
  exact
    (taylorFirstInput_joinedMass_le D hD V H hz κ.val b).trans
      ((ENNReal.tsum_le_tsum (fun i => hmono ((D.initialRoots V).term i))).trans
        (hseed ε hbε W hp δ hδ hW))

/-- The trim affects the low-degree part. The high-degree mass retains
the joined spatial weight of its original coefficients. -/
theorem wickJoinedNormAt_trim_le_normAt_add_high [JetSamplingKernel] {p} (K : JetKernel p)
    (D : InfraredShellData) (k : ℕ) (κ b s : ℝ) (hs : 0 ≤ s) :
    wickJoinedNormAt (K.trim D k) κ b s ≤
      (K.trim D k).normAt κ b s + wickJoinedHighMassAt K κ b s := by
  unfold wickJoinedNormAt JetKernel.normAt JetKernel.degreeNorm wickJoinedHighMassAt
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro n
  split_ifs with hn
  · simp_rw [JetKernel.trim_value_of_degree_ne K D k (n + 2)
      (by omega : n + 2 ≠ 2) (by omega : n + 2 ≠ 4)]
    exact le_add_left le_rfl
  · rw [add_zero, ← mul_assoc]
    apply mul_le_mul_right
    apply ENNReal.tsum_le_tsum
    intro a
    rw [(K.trim D k).sectorNorm_eq_at κ s (n + 1) a 0]
    apply ENNReal.tsum_le_tsum
    intro z
    simp only [add_zero, wickSpatialLength_sites_eq_of_degree_le_four (by omega : n + 2 ≤ 4) s hs,
      ← ofReal_norm]
    rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hs _) (Real.exp_nonneg _)), mul_comm _ ‖_‖]
    exact le_rfl

/-- Pass the actual marked expansion into the raw output, local readout and fixed Taylor trim. -/
theorem KernelChart.markedFamilies_readout_and_taylorRem_of_pretrim
    (D : KernelChart) (hD : D.loc = .taylor) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b → ∀ j : ℕ,
        @JetSamplingKernel.Valid D.sampler D.shell (j + 1) →
        ∀ {I : Type} (K : I → JetKernel D.p) (m : ℝ),
        let s := infraredScale D.shell j
        let t := infraredScale D.shell (j + 1)
        (∑' i, (wickJoinedReweight (K i) κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal m →
        (∑' i, (K i).normAt κ b t) ≤ ENNReal.ofReal m ∧
        (∑' i, ENNReal.ofReal ‖jetFlowLocalEncode ((K i).localReadout t)‖) ≤ ENNReal.ofReal (C * m) ∧
        (∑' i, wickJoinedNormAt (D.rem (j + 1) (K i)) κ b t) ≤ ENNReal.ofReal (C * m) := by
  let sampler : JetSamplingKernel := D.sampler
  obtain ⟨cS, cap, hcS, hcap, htrim⟩ := JetKernel.trim_normAt_le
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C₁, C₂, hC₁, _, htrim⟩ := htrim κ hκ hκcap
  let A := 6 * cS * max C₁ C₂
  have hA : 0 < A := by
    exact mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hcS))
      (zero_lt_one.trans_le (hC₁.trans (le_max_left _ _)))
  obtain ⟨L, hL, hread⟩ := jetLocalReadout_norm_bound κ hκ
  let C := max (A + 1) L
  have hC : 0 < C := (by positivity : 0 < A + 1).trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro b hb j hvalid I K m s t hmass
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  let U (i : I) := (wickJoinedReweight (K i) κ s).pretrimNorm κ b s
  have hJ (i : I) : wickJoinedNormAt (K i) κ b t ≤ U i := by
    rw [show t = s / 2 from infraredScale_succ D.shell j]
    exact wickJoinedNormAt_half_le_reweight_pretrim _ _ _ _ hκ.le hs
  have hn (i : I) : (K i).normAt κ b t ≤ U i :=
    (wickNormAt_le_joinedNormAt _ _ _ _ hκ.le ht.le).trans (hJ i)
  have hf i : U i < ⊤ := (ENNReal.le_tsum i).trans_lt (hmass.trans_lt ENNReal.ofReal_lt_top)
  have hsum (F : I → ENNReal) (hF : ∀ i, F i ≤ ENNReal.ofReal C * U i) :
      (∑' i, F i) ≤ ENNReal.ofReal (C * m) := by
    refine (ENNReal.tsum_le_tsum hF).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hC.le]
    exact mul_le_mul_right hmass _
  refine ⟨(ENNReal.tsum_le_tsum hn).trans hmass, hsum _ ?_, hsum _ ?_⟩
  · intro i
    refine (ENNReal.ofReal_le_ofReal (jetPropagatorMark_encode_norm_le _)).trans
      ((hread D.p (K i) b t hb ht ((hn i).trans_lt (hf i))).trans ?_)
    have hb' : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
    have hcoef : L * b⁻¹ ^ 2 ≤ C := (mul_le_of_le_one_right hL.le
      (pow_le_one₀ (by positivity) hb')).trans (le_max_right _ _)
    exact mul_le_mul (ENNReal.ofReal_le_ofReal hcoef) (hn i) (by positivity) (by positivity)
  · intro i
    unfold KernelChart.rem
    rw [hD]
    have hN := (htrim D.shell j hvalid b D.p (K i)).trans
      (mul_le_mul_right (pretrimNorm_le_joinedReweight (K i) κ b s hκ.le hs.le) _)
    have hhigh := (wickJoinedHighMassAt_le_joinedNormAt (K i) κ b t).trans (hJ i)
    calc
      _ ≤ _ := wickJoinedNormAt_trim_le_normAt_add_high (K i) D.shell (j + 1) κ b t ht.le
      _ ≤ ENNReal.ofReal A * U i + U i := add_le_add hN hhigh
      _ = (ENNReal.ofReal A + 1) * U i := by rw [add_mul, one_mul]
      _ ≤ _ := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hA.le zero_le_one]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _

/-- The unary covariances at shell zero charge the original endpoint
activity. Both controls use the ordinary plain line and squared Gram
bounds. The fixed Taylor trim is applied directly to each signed term. -/
theorem KernelChart.taylorFirstSelf_seed_of_endpoint
    (D : KernelChart) (hD : D.loc = .taylor) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (κ : {x : ℝ // 0 < x}), κ.val ≤ cap →
      ∀ (b c₁ cΓ : ℝ), 1 ≤ b →
      1 / Real.sqrt 2 + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ ε : ConditionalRGDegreeParameter, b ≤ ε.val⁻¹ →
        ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
          (δ : ℝ), 0 ≤ δ →
        let θ : {x : ℝ // 0 < x} :=
          ⟨Real.sqrt 2 * κ.val, mul_pos (Real.sqrt_pos.2 (by norm_num)) κ.property⟩
        conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
        ∀ (H : Hist 0), KernelChart.z H = 0 →
        @JetSamplingKernel.Valid D.sampler D.shell 1 →
        ∀ (dg : JetKernelOneStepPairingData D.p) (η : ℝ), 0 < η →
        let s := infraredScale D.shell 0
        let t := infraredScale D.shell 1
        JetKernelTreeShellControl (D.pair H) θ.val s c₁ cΓ →
        JetKernelTreeShellControl dg θ.val s (η * c₁) (η * cΓ) →
        let V : JetKernel D.p := hp ▸ W.toJetKernel
        let R := D.rootInput H (D.initialRoots V)
        let K := wickFreshSelfRoot (D.pair H) dg s 1 R.term
        (∑' i, (K i).normAt κ.val b t) ≤ ENNReal.ofReal (C * η * δ) ∧
        (∑' i, ENNReal.ofReal ‖jetFlowLocalEncode ((K i).localReadout t)‖) ≤
          ENNReal.ofReal (C * η * δ) ∧
        (∑' i, wickJoinedNormAt (D.rem 1 (K i)) κ.val b t) ≤ ENNReal.ofReal (C * η * δ) := by
  obtain ⟨cap, hcap, htrim⟩ := D.markedFamilies_readout_and_taylorRem_of_pretrim hD
  refine ⟨cap, hcap, fun κ hκcap b c₁ cΓ hb hreserve => ?_⟩
  obtain ⟨M, hM, hseed⟩ := D.taylorFirst_preparedJoinedMass_of_endpoint hD κ b hb
  obtain ⟨L, hL, htrim⟩ := htrim κ.val κ.property hκcap
  have hCs : 0 < jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  let A := 250 * (4 * jetKernelOneStepSelfConstant) * M
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨max 1 L * A, mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hA, ?_⟩
  intro ε hbε W hp δ hδ θ' hW H hz hvalid dg η hη s t S T V R K
  letI samplingKernel : JetSamplingKernel := D.sampler
  have hline : κ.val * Real.sqrt (Real.sqrt 2) ≤ θ'.val := by
    change κ.val * Real.sqrt (Real.sqrt 2) ≤ Real.sqrt 2 * κ.val
    rw [mul_comm κ.val]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num : Real.sqrt 2 ≤ 2))
      κ.property.le
  have hrate : 0 ≤ κ.val * Real.sqrt (Real.sqrt 2) := mul_nonneg κ.property.le (Real.sqrt_nonneg _)
  obtain ⟨S'⟩ := referencePlanar_shellControl_mono S hrate hline
  obtain ⟨T'⟩ := referencePlanar_shellControl_mono T hrate hline
  obtain ⟨P, hP⟩ := plainGram_exists_with_displacement S'
  obtain ⟨Q, hQ⟩ := plainGram_exists_with_displacement T'
  have hR := hseed ε hbε W hp δ hδ hW H hz
  have hfin (i : R.Ix) : wickJoinedNormAt (R.term i) κ.val b s < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hR.trans_lt ENNReal.ofReal_lt_top)
  have hres : 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1 := by
    simpa only [norm_one, mul_one] using hreserve
  have hpre := wickFreshSelf_pretrim_sum_of_shell D.shell 0 κ.property.le
    (zero_lt_one.trans_le hb) P Q hP hQ (by norm_num) hη R.term 1 (by norm_num) hres hfin
  let τ := Real.sqrt ((5 / 4) * cΓ) / b
  have hτ₀ : 0 ≤ τ := by dsimp only [τ]; positivity
  have hτ : τ ≤ 1 := by
    change 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * τ ≤ 1 at hres
    linarith [show 0 ≤ 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) by positivity]
  let m := A * η * δ
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hmass : (∑' i, (wickJoinedReweight (K i) κ.val s).pretrimNorm κ.val b s) ≤ ENNReal.ofReal m := by
    refine hpre.trans ((mul_le_mul_right hR _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change (250 * η * (4 * jetKernelOneStepSelfConstant * τ ^ 2)) * (M * δ) ≤ _
    calc
      _ = m * τ ^ 2 := by dsimp only [m, A]; ring
      _ ≤ m := mul_le_of_le_one_right hm (pow_le_one₀ hτ₀ hτ)
  obtain ⟨ha, hr, ht⟩ := htrim b hb 0 hvalid K m hmass
  have hOne : m ≤ max 1 L * A * η * δ := by
    rw [mul_assoc (max 1 L) A, mul_assoc (max 1 L)]
    exact le_mul_of_one_le_left hm (le_max_left _ _)
  have hMore : L * m ≤ max 1 L * A * η * δ := by
    rw [mul_assoc (max 1 L) A, mul_assoc (max 1 L)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hm
  exact ⟨ha.trans (ENNReal.ofReal_le_ofReal hOne), hr.trans (ENNReal.ofReal_le_ofReal hMore),
    ht.trans (ENNReal.ofReal_le_ofReal hMore)⟩

/-- The shell-zero branching mark costs the relative covariance
activity and two ordinary endpoint activities. The actual child
addresses are those of the prepared endpoint with zero initial ratio. -/
theorem KernelChart.taylorFirstBranch_seed_of_endpoint
    (D : KernelChart) (hD : D.loc = .taylor) (c₁ cΓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (κ : {x : ℝ // 0 < x}), κ.val ≤ cap →
      ∀ b : ℝ, 1 ≤ b →
      1 / Real.sqrt 2 + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1 →
      ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
        ∀ ε : ConditionalRGDegreeParameter, ε.val ≤ ε₀ →
        ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
          (δ : ℝ), 0 ≤ δ → δ ≤ ε.val →
        let θ : {x : ℝ // 0 < x} :=
          ⟨Real.sqrt 2 * κ.val, mul_pos (Real.sqrt_pos.2 (by norm_num)) κ.property⟩
        conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
        ∀ (H : Hist 0), KernelChart.z H = 0 →
        @JetSamplingKernel.Valid D.sampler D.shell 1 →
        ∀ (dg : JetKernelOneStepPairingData D.p) (η : ℝ), 0 < η →
        let s := infraredScale D.shell 0
        let t := infraredScale D.shell 1
        JetKernelTreeShellControl (D.pair H) θ.val s c₁ cΓ →
        JetKernelTreeShellControl dg θ.val s (η * c₁) (η * cΓ) →
        let V : JetKernel D.p := hp ▸ W.toJetKernel
        let R := D.rootInput H (D.initialRoots V)
        let K (i : PlainBranchMarkIndex R.Ix) :=
          wickMarkedRoot (D.pair H) dg s 1 i.1.2.1.family i.1.2.1.mask
            (fun j => R.term (i.1.2.2 j)) i.2
        (∑' i, (K i).normAt κ.val b t) ≤ ENNReal.ofReal (C * η * δ ^ 2) ∧
        (∑' i, ENNReal.ofReal ‖jetFlowLocalEncode ((K i).localReadout t)‖) ≤
          ENNReal.ofReal (C * η * δ ^ 2) ∧
        (∑' i, wickJoinedNormAt (D.rem 1 (K i)) κ.val b t) ≤ ENNReal.ofReal (C * η * δ ^ 2) := by
  obtain ⟨cap, hcap, htrim⟩ := D.markedFamilies_readout_and_taylorRem_of_pretrim hD
  refine ⟨cap, hcap, fun κ hκcap b hb hreserve => ?_⟩
  obtain ⟨M, hM, hseed⟩ := D.taylorFirst_preparedJoinedMass_of_endpoint hD κ b hb
  obtain ⟨L, hL, htrim⟩ := htrim κ.val κ.property hκcap
  let lam := 2 * (c₁ / cΓ)
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  let A := 500 * lam * M ^ 2
  have hA : 0 < A := by dsimp only [A]; positivity
  let ε₀ := min b⁻¹ (lam * M)⁻¹
  have hb' : 0 < b := zero_lt_one.trans_le hb
  refine ⟨ε₀, max 1 L * A, lt_min (inv_pos.mpr hb') (inv_pos.mpr (mul_pos hlam hM)),
    mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hA, ?_⟩
  intro ε hε W hp δ hδ hδε θ hW H hz hvalid dg η hη s t S T V R K
  letI samplingKernel : JetSamplingKernel := D.sampler
  have hline : κ.val * Real.sqrt (Real.sqrt 2) ≤ θ.val := by
    change κ.val * Real.sqrt (Real.sqrt 2) ≤ Real.sqrt 2 * κ.val
    rw [mul_comm κ.val]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num : Real.sqrt 2 ≤ 2))
      κ.property.le
  have hrate : 0 ≤ κ.val * Real.sqrt (Real.sqrt 2) := mul_nonneg κ.property.le (Real.sqrt_nonneg _)
  obtain ⟨S'⟩ := referencePlanar_shellControl_mono S hrate hline
  obtain ⟨T'⟩ := referencePlanar_shellControl_mono T hrate hline
  have hbε : b ≤ ε.val⁻¹ := (le_inv_comm₀ hb' ε.property.1).mpr (hε.trans (min_le_left _ _))
  have hR := hseed ε hbε W hp δ hδ hW H hz
  let x := M * δ
  have hx : 0 ≤ x := mul_nonneg hM.le hδ
  have hsmall : lam * x ≤ 1 := by
    change lam * (M * δ) ≤ 1
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hδε.trans (hε.trans (min_le_right _ _))) (mul_pos hlam hM).le).trans_eq
      (mul_inv_cancel₀ (mul_pos hlam hM).ne')
  have hres : 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1 := by
    simpa only [norm_one, mul_one] using hreserve
  have htag : (∑' i : {i : R.Ix // R.initialR i = true}, wickJoinedNormAt (R.term i.val) κ.val b s) ≤
      ENNReal.ofReal x :=
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans hR
  obtain ⟨hpre, _⟩ := wickMarkedPlain_branchPretrim_sum_of_shell D.shell 0 κ.property.le hb'
    S' T' hη R 1 one_ne_zero hres x x hx hx hsmall hR htag
  let m := A * η * δ ^ 2
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hmass : (∑' i, (wickJoinedReweight (K i) κ.val s).pretrimNorm κ.val b s) ≤ ENNReal.ofReal m := by
    unfold PlainBranchMarkIndex
    rw [ENNReal.tsum_sigma']
    simp_rw [tsum_fintype (f := fun _ : WickMarkedRootIndex _ => _)]
    refine hpre.trans_eq ?_
    congr 1
    dsimp only [m, A, x, lam]
    ring
  obtain ⟨ha, hr, ht⟩ := htrim b hb 0 hvalid K m hmass
  have he : max 1 L * A * η * δ ^ 2 = max 1 L * m := by
    dsimp only [m]
    ring
  have hOne : m ≤ max 1 L * A * η * δ ^ 2 := by
    rw [he]
    exact le_mul_of_one_le_left hm (le_max_left _ _)
  have hMore : L * m ≤ max 1 L * A * η * δ ^ 2 := by
    rw [he]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hm
  exact ⟨ha.trans (ENNReal.ofReal_le_ofReal hOne), hr.trans (ENNReal.ofReal_le_ofReal hMore),
    ht.trans (ENNReal.ofReal_le_ofReal hMore)⟩

end TiltedIsing.Impl.RG.Packet3
