-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeCoefficientLift
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningEvolution
import all TiltedIsing.Impl.RG.CriticalFlowNativeRunningEvolution
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellChildSeries
import TiltedIsing.Impl.RG.FirstSourcesPowerSeries
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFieldTaylor
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWordMajorants
import Mathlib.Tactic

/-! # The native reserves `hSeries` and `hMarked`

On the native trajectory, at shell `j` and support `E`, from the two outputs of
`runningSourceFieldDifference_allScales_of_seed_and_shellBudgets` (and of
`runningSourceFieldDifference_allScales_of_geometricSeed_and_sampledCaps`) at shell `j`:
the power series of the entries of `δ_j` on the support disc `radius E`, and the
fixed-mark word budget `(∑' z, row_j(e, z)) R ^ m ≤ b_j` with `|E| · radius E ≤ R`.

* `fieldDifference_jointSeries_of_wordBudget`: the engineering-scaled entries of `δ_j`
  have one jointly summable power-series majorant on the disc of radius `r` whenever
  `|E| r ≤ R / 2` (the native analogue of
  `hmsosSampledShell_runningDegreeSeries_of_dimensionalMass`; the generic summation is
  `hmsosSampledShell_childSeries_of_fixedTupleMass`).
* `seedMarkedAllocation_of_wordBudget`: the reserve `HmsosSampledSeedMarkedAllocationAt`
  for the native seed (the proof is the canonical route
  `HmsosFiniteSourceCertificate.markedEndpointTaylorAt` followed by
  `HmsosFiniteSourceCertificate.markedAllocationAt`, with the certificate's series and
  growth replaced by the two native outputs).
* `nativeSeries_and_marked_of_allScales`: `hSeries` and `hMarked`, for every shell,
  support and lattice, from the conclusion of the all-scales theorems.
-/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Transfer Grassmann
open scoped Classical NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The engineering weight of a fixed-mark word: the fixed-mark word weight without its
outgoing spatial factor. -/
@[expose] noncomputable def wordEngineering (ρ s : ℝ) (z : SourceRGFixedMarkWord) : ℝ :=
  ρ ^ z.1.val * s ^ ((z.1.val : ℝ) / 2 - 1) * s ^ jetWordOrder (fun k => (z.2 k).1) /
    (z.1.val.factorial : ℝ)

theorem wordEngineering_pos {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (z : SourceRGFixedMarkWord) :
    0 < wordEngineering ρ s z := by
  unfold wordEngineering
  have := Real.rpow_pos_of_pos hs ((z.1.val : ℝ) / 2 - 1)
  positivity

theorem wordEngineering_le_weight {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) {m : ℕ}
    (e : Fin m → CoefficientRgEdge) (z : SourceRGFixedMarkWord) :
    wordEngineering ρ s z ≤ sourceRGFixedMarkWordWeight κ ρ s e z := by
  unfold wordEngineering sourceRGFixedMarkWordWeight
  have hW : 1 ≤ sourceRGFixedMarkOutgoingWeight κ s (fun k => (z.2 k).2) e := by
    unfold sourceRGFixedMarkOutgoingWeight
    exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  have h0 : 0 ≤ ρ ^ z.1.val * s ^ ((z.1.val : ℝ) / 2 - 1) :=
    mul_nonneg (pow_nonneg hρ.le _) (Real.rpow_nonneg hs.le _)
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h0) (by positivity)
  calc s ^ jetWordOrder (fun k => (z.2 k).1) = s ^ jetWordOrder (fun k => (z.2 k).1) * 1 :=
        (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hW (pow_nonneg hs.le _)

/-- The Taylor readout of a constant multiple of an analytic function. -/
theorem taylorReadout_const_mul {E : Finset CoefficientRgEdge} (c : ℂ)
    {f : CoefficientRgFiniteSource E → ℂ} (hf : AnalyticAt ℂ f 0) {m : ℕ} (e : Fin m → E) :
    coefficientRgSourceTaylorReadout (fun t => c * f t) e =
      c * coefficientRgSourceTaylorReadout f e := by
  have h : (fun t => c * f t) = fun t => c • f t := rfl
  rw [h]
  unfold coefficientRgSourceTaylorReadout
  rw [iteratedFDeriv_const_smul_apply' hf.contDiffAt]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- **Joint majorant of the native field difference at shell `j`.** -/
theorem fieldDifference_jointSeries_of_wordBudget (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) (E : Finset CoefficientRgEdge) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    {r : ℝ≥0} (hr : 0 < r) {R B : ℝ} (hR : 0 < R) (hPack : (E.card : ℝ) * r ≤ R / 2)
    (hSeries : ∀ z : SourceRGFixedMarkWord, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference T.native T.shells
        T.prescription T.compensated T.sourceField j t z.1.val (fun i => (z.2 i).1)
        (fun i => (z.2 i).2)) p 0 r)
    (hWord : ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable (T.runningSourceWordRow j κ ρ e) ∧
        (∑' z, T.runningSourceWordRow j κ ρ e z) * R ^ m ≤ B) :
    let s := infraredScale T.native.shell j
    let K (t : CoefficientRgFiniteSource E) (z : SourceRGFixedMarkWord) : ℂ :=
      (wordEngineering ρ s z : ℂ) * sourceRGSourceFieldDifference T.native T.shells
        T.prescription T.compensated T.sourceField j t z.1.val (fun i => (z.2 i).1)
        (fun i => (z.2 i).2)
    ∃ p : SourceRGFixedMarkWord → FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ,
      (∀ z, HasFPowerSeriesOnBall (fun t => K t z) (p z) 0 r) ∧
      Summable (fun zm : SourceRGFixedMarkWord × ℕ => ‖p zm.1 zm.2‖ * (r : ℝ) ^ zm.2) := by
  intro s K
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  let δ (t : CoefficientRgFiniteSource E) (z : SourceRGFixedMarkWord) : ℂ :=
    sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField j t
      z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)
  have hAna (z : SourceRGFixedMarkWord) : AnalyticAt ℂ (fun t => δ t z) 0 := by
    obtain ⟨p, hp⟩ := hSeries z
    exact hp.analyticAt
  have hδ0 (z : SourceRGFixedMarkWord) : δ 0 z = 0 := by
    have hz := sourceRGSourceFieldDifference_zero T.native T.shells T.prescription T.compensated
      T.sourceField (T.sourceField_zero E) j
    simp only [δ, hz]
  let B' := max B 0
  have hRate : ((E.card : ℝ) * R⁻¹) * (r : ℝ) ≤ 1 / 2 := by
    rw [mul_comm (E.card : ℝ), mul_assoc, inv_mul_le_iff₀ hR]
    linarith only [hPack]
  have hrows (z : SourceRGFixedMarkWord) : ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t => K t z) p 0 (ENNReal.ofReal (r : ℝ)) := by
    obtain ⟨p, hp⟩ := hSeries z
    rw [ENNReal.ofReal_coe_nnreal]
    exact ⟨_, hp.const_smul (c := (wordEngineering ρ s z : ℂ))⟩
  have hMass (m : ℕ) (e : Fin m → E) :
      let a (z : SourceRGFixedMarkWord) := 1 * ‖coefficientRgSourceTaylorReadout (fun t => K t z) e‖
      Summable a ∧ ∑' z, a z ≤ B' * R⁻¹ ^ m := by
    intro a
    have ha (z : SourceRGFixedMarkWord) :
        a z = wordEngineering ρ s z * ‖coefficientRgSourceTaylorReadout (fun t => δ t z) e‖ := by
      simp only [a, one_mul]
      change ‖coefficientRgSourceTaylorReadout (fun t => (wordEngineering ρ s z : ℂ) * δ t z) e‖ = _
      rw [taylorReadout_const_mul _ (hAna z), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (wordEngineering_pos hρ hs z).le]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hz (z : SourceRGFixedMarkWord) : a z = 0 := by
        rw [ha, coefficientRgSourceTaylorReadout_zero_order, hδ0, norm_zero, mul_zero]
      have ha0 : a = fun _ => 0 := funext hz
      rw [ha0]
      simp only [summable_zero, tsum_zero, pow_zero, mul_one, true_and]
      exact le_max_right _ _
    obtain ⟨hSum, hBound⟩ := hWord hm.ne' (Subtype.val ∘ e)
    have hle (z : SourceRGFixedMarkWord) :
        a z ≤ T.runningSourceWordRow j κ ρ (Subtype.val ∘ e) z := by
      rw [ha, runningSourceWordRow_eq_of_analytic T j κ ρ hm.ne' e z (hAna z)]
      exact mul_le_mul_of_nonneg_right (wordEngineering_le_weight hκ hρ hs _ z) (norm_nonneg _)
    have ha0 (z : SourceRGFixedMarkWord) : 0 ≤ a z := by
      rw [ha]
      exact mul_nonneg (wordEngineering_pos hρ hs z).le (norm_nonneg _)
    have hS : Summable a := hSum.of_nonneg_of_le ha0 hle
    refine ⟨hS, (hS.tsum_le_tsum hle hSum).trans ?_⟩
    have hRm : 0 < R ^ m := pow_pos hR m
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hRm]
    exact hBound.trans (le_max_left _ _)
  obtain ⟨hp, hS, -⟩ := hmsosSampledShell_childSeries_of_fixedTupleMass K (fun _ => 1)
    (fun _ => le_rfl) (inv_nonneg.mpr hR.le) (le_max_right B 0) (by exact_mod_cast hr) hRate
    hrows hMass
  refine ⟨fun z m => coefficientRgSourceTaylorMultilinear m
    (fun e => coefficientRgSourceTaylorReadout (fun t => K t z) e), fun z => ?_, ?_⟩
  · have h := hp z
    rwa [ENNReal.ofReal_coe_nnreal] at h
  · simpa only [one_mul] using hS

/-- The phased fibre of the native field difference over a quotient word has one jointly
summable power-series majorant on the disc of radius `r`. -/
theorem markFibre_series_of_wordBudget (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) (E : Finset CoefficientRgEdge) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    {r : ℝ≥0} (hr : 0 < r) {R B : ℝ} (hR : 0 < R) (hPack : (E.card : ℝ) * r ≤ R / 2)
    (hSeries : ∀ z : SourceRGFixedMarkWord, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference T.native T.shells
        T.prescription T.compensated T.sourceField j t z.1.val (fun i => (z.2 i).1)
        (fun i => (z.2 i).2)) p 0 r)
    (hWord : ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable (T.runningSourceWordRow j κ ρ e) ∧
        (∑' z, T.runningSourceWordRow j κ ρ e z) * R ^ m ≤ B)
    (Γ : AddSubgroup (ℤ × ℤ)) (f : {n : ℕ // 2 ≤ n}) (α : Fin f.val → JetLeg)
    (x : Fin f.val → Q[Γ]) :
    let X := {z : Fin f.val → ℤ × ℤ // ∀ i, (z i : Q[Γ]) = x i}
    ∀ (φ : X → ℂ), (∀ z, ‖φ z‖ ≤ 1) →
    ∃ p' : X → FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ,
      (∀ z, HasFPowerSeriesOnBall (fun A => (φ z * (f.val.factorial : ℂ)⁻¹) *
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField j A f.val α z.val) (p' z) 0 r) ∧
      Summable (fun zm : X × ℕ => ‖p' zm.1 zm.2‖ * (r : ℝ) ^ zm.2) := by
  intro X φ hφ
  let s := infraredScale T.native.shell j
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  obtain ⟨p, hp, hJoint⟩ := T.fieldDifference_jointSeries_of_wordBudget j E hκ hρ hr hR hPack
    hSeries hWord
  let δ (A : CoefficientRgFiniteSource E) (z : Fin f.val → ℤ × ℤ) : ℂ :=
    sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField j A
      f.val α z
  let word (z : X) : SourceRGFixedMarkWord := ⟨f, fun i => (α i, z.val i)⟩
  have hWordInj : Function.Injective word := by
    intro z z' hzz'
    apply Subtype.ext
    have hField : (fun i => (α i, z.val i)) = fun i => (α i, z'.val i) :=
      eq_of_heq (Sigma.mk.inj_iff.mp hzz').2
    exact funext fun i => congrArg Prod.snd (congrFun hField i)
  let engR : ℝ := ρ ^ f.val * s ^ ((f.val : ℝ) / 2 - 1) * s ^ jetWordOrder α /
    (f.val.factorial : ℝ)
  have hEngR (z : X) : wordEngineering ρ s (word z) = engR := rfl
  have hEngPos : 0 < engR := by
    have := Real.rpow_pos_of_pos hs ((f.val : ℝ) / 2 - 1)
    positivity
  let eng : ℂ := (engR : ℂ)
  have hEng : eng ≠ 0 := Complex.ofReal_ne_zero.mpr hEngPos.ne'
  let child (z : X) (A : CoefficientRgFiniteSource E) : ℂ :=
    (φ z * (f.val.factorial : ℂ)⁻¹) * δ A z.val
  let scalar (z : X) : ℂ := φ z * (f.val.factorial : ℂ)⁻¹ * eng⁻¹
  let p' (z : X) := scalar z • p (word z)
  have hp' (z : X) : HasFPowerSeriesOnBall (child z) (p' z) 0 r := by
    have h := (hp (word z)).const_smul (c := scalar z)
    refine h.congr fun t _ => ?_
    change scalar z * ((wordEngineering ρ s (word z) : ℂ) * δ t z.val) =
      (φ z * (f.val.factorial : ℂ)⁻¹) * δ t z.val
    rw [hEngR]
    calc scalar z * (eng * δ t z.val)
        = (φ z * (f.val.factorial : ℂ)⁻¹) * (eng⁻¹ * eng) * δ t z.val := by
          simp only [scalar]; ring
      _ = _ := by rw [inv_mul_cancel₀ hEng, mul_one]
  let cap := ‖(f.val.factorial : ℂ)⁻¹‖ * ‖eng⁻¹‖
  have hScalar (z : X) : ‖scalar z‖ ≤ cap := by
    simp only [scalar, cap]
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hφ z))
      (norm_nonneg _)
  have hAll : Summable (fun zm : X × ℕ => ‖p' zm.1 zm.2‖ * (r : ℝ) ^ zm.2) := by
    let embed (zm : X × ℕ) : SourceRGFixedMarkWord × ℕ := (word zm.1, zm.2)
    have hEmbed : Function.Injective embed := fun a b hEq =>
      Prod.ext (hWordInj (congrArg (Prod.fst : SourceRGFixedMarkWord × ℕ → _) hEq))
        (congrArg (Prod.snd : SourceRGFixedMarkWord × ℕ → ℕ) hEq)
    refine ((hJoint.comp_injective hEmbed).mul_left cap).of_nonneg_of_le
      (fun zm => mul_nonneg (norm_nonneg _) (pow_nonneg r.property _)) ?_
    intro ⟨z, m⟩
    have hP : ‖p' z m‖ ≤ cap * ‖p (word z) m‖ := by
      change ‖scalar z • p (word z) m‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hScalar z) (norm_nonneg _)
    change ‖p' z m‖ * (r : ℝ) ^ m ≤ cap * (‖p (word z) m‖ * (r : ℝ) ^ m)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hP (pow_nonneg r.property _)
  exact ⟨p', hp', hAll⟩

/-- **The native marked-allocation reserve** at shell `j` and support `E`, for every
lattice `Γ`, from the native series of `δ_j` on a disc of radius `r` with `|E| r ≤ R / 2`
and the fixed-mark word budget of shell `j`. -/
theorem seedMarkedAllocation_of_wordBudget (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) (E : Finset CoefficientRgEdge) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    {r : ℝ≥0} (hr : 0 < r) {R B : ℝ} (hR : 0 < R) (hPack : (E.card : ℝ) * r ≤ R / 2)
    (hSeries : ∀ z : SourceRGFixedMarkWord, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference T.native T.shells
        T.prescription T.compensated T.sourceField j t z.1.val (fun i => (z.2 i).1)
        (fun i => (z.2 i).2)) p 0 r)
    (hWord : ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable (T.runningSourceWordRow j κ ρ e) ∧
        (∑' z, T.runningSourceWordRow j κ ρ e z) * R ^ m ≤ B)
    (Γ : AddSubgroup (ℤ × ℤ)) :
    HmsosSampledSeedMarkedAllocationAt Γ T.native T.shells T.prescription T.compensated
      T.seed j E := by
  intro f α x X φ hφ mark
  obtain ⟨p', hp', hAll⟩ := T.markFibre_series_of_wordBudget j E hκ hρ hr hR hPack hSeries hWord
    Γ f α x φ hφ
  let δ (A : CoefficientRgFiniteSource E) (z : Fin f.val → ℤ × ℤ) : ℂ :=
    sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField j A
      f.val α z
  let child (z : X) (A : CoefficientRgFiniteSource E) : ℂ :=
    (φ z * (f.val.factorial : ℂ)⁻¹) * δ A z.val
  have hMarkSeries := firstSource_hasFPowerSeriesOnBall_tsum child p' 0 r hr hp' hAll
  have hMarkAna : AnalyticAt ℂ mark 0 := hMarkSeries.analyticAt
  refine ⟨hMarkAna, ?_⟩
  intro ordinary m e hm row
  have hAdd (c : ℂ) (G : CoefficientRgFiniteSource E → ℂ) (hG : AnalyticAt ℂ G 0) :
      coefficientRgSourceTaylorReadout (fun t => c + G t) e =
        coefficientRgSourceTaylorReadout G e := by
    have hD : iteratedFDeriv ℂ m (fun t => c + G t) 0 =
        iteratedFDeriv ℂ m (fun _ : CoefficientRgFiniteSource E => c) 0 +
          iteratedFDeriv ℂ m G 0 :=
      iteratedFDeriv_add_apply contDiffAt_const hG.contDiffAt
    unfold coefficientRgSourceTaylorReadout
    rw [hD, iteratedFDeriv_const_of_ne hm, Pi.zero_apply, zero_add]
  have hF (z : X) : coefficientRgSourceTaylorReadout (child z) e = row z := by
    obtain ⟨q, hq⟩ := hSeries ⟨f, fun i => (α i, z.val i)⟩
    have hq' : HasFPowerSeriesOnBall (fun t : CoefficientRgFiniteSource E =>
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated (T.seed E) j
          t f.val α z.val) q 0 r := hq
    let c := φ z * (f.val.factorial : ℂ)⁻¹
    let O := (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value
      f.val α z.val
    have hScaled : AnalyticAt ℂ (child z) 0 := analyticAt_const.fun_mul hq'.analyticAt
    have hc : (fun t : CoefficientRgFiniteSource E => c * (O + δ t z.val)) =
        fun t => c * O + child z t := funext fun t => mul_add _ _ _
    have hTuple := hmsosSampledShell_seedRunningChild_taylor_eq_intrinsic T.native T.shells
      T.prescription T.compensated T.seed T.seed_zero (fun hSE A => T.seed_extendTo hSE A) j
      (fun _ => True) α z.val c e hq'
    simp only [ite_true] at hTuple
    change coefficientRgSourceTaylorReadout (fun t => c * (O + δ t z.val)) e = row z at hTuple
    rw [hc, hAdd _ _ hScaled] at hTuple
    exact hTuple
  have hNorm : Summable (fun z => ‖p' z m‖) := by
    have hr' : 0 < (r : ℝ) := hr
    exact (summable_mul_right_iff (pow_ne_zero _ hr'.ne')).mp (hAll.prod_symm.prod_factor m)
  have hCoef (z : X) : coefficientRgSourceTaylorReadout (child z) e =
      (m.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin m), p' z m (fun i => Pi.single (e (σ i)) 1) :=
    congrArg ((m.factorial : ℂ)⁻¹ * ·)
      ((hp' z).iteratedFDeriv_eq_sum_of_completeSpace (fun i => Pi.single (e i) 1))
  have hEach (σ : Equiv.Perm (Fin m)) :
      Summable (fun z => ‖p' z m (fun i => Pi.single (e (σ i)) 1)‖) := by
    let v (i : Fin m) : CoefficientRgFiniteSource E := Pi.single (e (σ i)) 1
    refine (hNorm.mul_right (∏ i, ‖v i‖)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    exact fun z => (p' z m).le_opNorm v
  have hTotal : Summable (fun z => ∑ σ : Equiv.Perm (Fin m),
      ‖p' z m (fun i => Pi.single (e (σ i)) 1)‖) := summable_sum fun σ _ => hEach σ
  have hReadSum : Summable (fun z => ‖coefficientRgSourceTaylorReadout (child z) e‖) := by
    refine (hTotal.mul_left ‖(m.factorial : ℂ)⁻¹‖).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro z
    rw [hCoef z, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
  refine ⟨hReadSum.congr fun z => congrArg norm (hF z), ?_⟩
  rw [hAdd ordinary mark hMarkAna]
  exact (coefficientRgSourceTaylorReadout_tsum_of_powerSeries hr child p' hp' hAll e).trans
    (tsum_congr hF)

/-- **`hSeries` and `hMarked` from the all-scales output.** The hypothesis `hAll` is the
conclusion of `runningSourceFieldDifference_allScales_of_seed_and_shellBudgets` (with
`b j = growth ^ j * B₀`) and of
`runningSourceFieldDifference_allScales_of_geometricSeed_and_sampledCaps`. -/
theorem nativeSeries_and_marked_of_allScales (T : Packet8NativeTrajectoryAt hb hx w d)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) {R : ℝ} (hR : 0 < R)
    (radius : Finset CoefficientRgEdge → ℝ≥0) (hr : ∀ E, 0 < radius E)
    (hPack : ∀ E, (E.card : ℝ) * (radius E : ℝ) ≤ R) (b : ℕ → ℝ)
    (hAll : ∀ j, (∀ E n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
        (fun t => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField (F := E) j t n α x) p 0 (radius E)) ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow j κ ρ e) ∧
        (∑' z, T.runningSourceWordRow j κ ρ e z) * R ^ m ≤ b j)
    (j : ℕ) (E : Finset CoefficientRgEdge) (Γ : AddSubgroup (ℤ × ℤ)) :
    (∀ n α x, ∃ p R, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun A => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        (T.seed E) j A n α x) p 0 R) ∧
    HmsosSampledSeedMarkedAllocationAt Γ T.native T.shells T.prescription T.compensated
      T.seed j E := by
  obtain ⟨hSer, hWord⟩ := hAll j
  refine ⟨fun n α x => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hSer E n α x
    exact ⟨p, _, hp⟩
  have hr2 : 0 < radius E / 2 := div_pos (hr E) two_pos
  have hle : radius E / 2 ≤ radius E := by
    rw [div_le_iff₀ two_pos]
    exact le_mul_of_one_le_right (by positivity) one_le_two
  refine T.seedMarkedAllocation_of_wordBudget j E hκ hρ hr2 hR ?_ (fun z => ?_) hWord Γ
  · rw [NNReal.coe_div, NNReal.coe_two, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hPack E) zero_le_two
  · obtain ⟨p, hp⟩ := hSer E z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)
    exact ⟨p, hp.mono (ENNReal.coe_pos.mpr hr2) (ENNReal.coe_le_coe.mpr hle)⟩

/-- The phased site word of any seed vanishing at zero source vanishes at zero source. -/
theorem _root_.TiltedIsing.Impl.RG.hmsosSampledShell_seedSiteWord_zero
    (Γ : AddSubgroup (ℤ × ℤ)) (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (h0 : ∀ E, δ₀ E 0 = fun _ _ _ => 0) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ)
    {E : Finset CoefficientRgEdge} {d : ℕ} (q : HmsosSampledShellAbsoluteWord Γ d) :
    hmsosSampledShell_seedSiteWord Γ D g H V δ₀ τ j (0 : CoefficientRgFiniteSource E) q = 0 := by
  unfold hmsosSampledShell_seedSiteWord hmsosSampledShell_absolutePeriodization
  simp [sourceRGSourceFieldDifference_zero D g H V (δ₀ E) (h0 E) j]

/-- **The native phased site word has a power series on the disc of radius `r`**, from
the same native series and word budget. -/
theorem seedSiteWord_series_of_wordBudget (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) (E : Finset CoefficientRgEdge) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    {r : ℝ≥0} (hr : 0 < r) {R B : ℝ} (hR : 0 < R) (hPack : (E.card : ℝ) * r ≤ R / 2)
    (hSeries : ∀ z : SourceRGFixedMarkWord, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference T.native T.shells
        T.prescription T.compensated T.sourceField j t z.1.val (fun i => (z.2 i).1)
        (fun i => (z.2 i).2)) p 0 r)
    (hWord : ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable (T.runningSourceWordRow j κ ρ e) ∧
        (∑' z, T.runningSourceWordRow j κ ρ e z) * R ^ m ≤ B)
    (Γ : AddSubgroup (ℤ × ℤ)) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1) {d : ℕ}
    (q : HmsosSampledShellAbsoluteWord Γ d) :
    ∃ p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ,
      HasFPowerSeriesOnBall (fun A : CoefficientRgFiniteSource E =>
        hmsosSampledShell_seedSiteWord Γ T.native T.shells T.prescription T.compensated T.seed
          (finiteVolumeBBFFlavorTwist T.native.shell.p θ) j A q) p 0 r := by
  let τ := finiteVolumeBBFFlavorTwist T.native.shell.p θ
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one T.native.shell.p θ hθ
  let n := 2 * (q.1.val + 1)
  have hn : 2 ≤ n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  let α (i : Fin n) := (q.2 i).1
  let x (i : Fin n) := (q.2 i).2
  let χ (l : JetLeg) := if l.1.val % 2 = 0 then (τ (infraredLabelFlavor l.1))⁻¹
    else τ (infraredLabelFlavor l.1)
  let phase (z : Fin n → ℤ × ℤ) := ∏ l, χ (α l) (z l)
  have hPhase (z : {z : Fin n → ℤ × ℤ // ∀ i, (z i : Q[Γ]) = x i}) : ‖phase z.val‖ ≤ 1 := by
    unfold phase
    rw [norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro l _
    unfold χ
    split
    · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
    · rw [hτ]
  obtain ⟨p', hp', hAll⟩ := T.markFibre_series_of_wordBudget j E hκ hρ hr hR hPack hSeries hWord
    Γ ⟨n, hn⟩ α x (fun z => phase z.val) hPhase
  refine ⟨_, (firstSource_hasFPowerSeriesOnBall_tsum _ p' 0 r hr hp' hAll).congr
    fun A _ => ?_⟩
  beta_reduce
  unfold hmsosSampledShell_seedSiteWord hmsosSampledShell_absolutePeriodization
  rw [← tsum_mul_left]
  exact tsum_congr fun z => by
    change (phase z.val * (n.factorial : ℂ)⁻¹) *
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField j A n α z.val =
      (n.factorial : ℂ)⁻¹ * (sourceRGSourceFieldDifference T.native T.shells T.prescription
        T.compensated T.sourceField j A n α z.val * phase z.val)
    ring

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

