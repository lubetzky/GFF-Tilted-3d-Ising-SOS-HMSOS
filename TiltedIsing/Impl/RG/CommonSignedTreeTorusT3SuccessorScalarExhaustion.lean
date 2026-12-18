-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorScalarArity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAnalytic
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Removing the incoming occurrence cutoff at fixed scalar arity -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Filter Grassmann
open scoped FirstSourceGaussianBanach Topology NNReal

attribute [local instance] uvExternalTopologicalAdd uvExternalBoundedSMul uvExternalContinuousSMul

private theorem scalarLog_continuous {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (d : ℕ) :
    Continuous (fun W : Algebra n => firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) W) d) := by
  let scalarLogTopologicalRing : IsTopologicalRing (Algebra n) :=
    @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance
  unfold firstSourceOrdinaryLogCoefficient
  refine continuous_finsetSum _ fun k _ => ?_
  simp only [smul_eq_mul, PowerSeries.coeff_pow, map_sub, firstSourceExternalMomentSeries,
    PowerSeries.coeff_mk]
  refine continuous_const.mul (continuous_finsetSum _ fun f _ => continuous_finsetProd _ fun i _ => ?_)
  exact (continuous_const.mul ((gaussianCovarianceFunctional C).toContinuousLinearMap.continuous.comp
    (continuous_id.pow (f i)))).sub continuous_const

/-- The finite cutoff keeps a scalar occurrence precisely when every
label of its incoming tuple belongs to the cutoff. Its balanced
choice, tree, and contraction history keep their original indices. -/
private def scalarCutoffEmbedding {n d : ℕ} {I : Type*}
    (word : I → List (Fin n × Bool)) (F : Finset I) :
    ScalarArityIndex (word ∘ (Subtype.val : ↥F → I)) (d+1) ↪ ScalarArityIndex word (d+1) where
  toFun h := ⟨Subtype.val ∘ h.1, h.2⟩
  inj' := by
    rintro ⟨p, h⟩ ⟨q, k⟩ hpq
    have hp : p = q := funext fun j => Subtype.ext (congrFun (congrArg Sigma.fst hpq) j)
    subst q
    exact congrArg (Sigma.mk p) (eq_of_heq (Sigma.mk.inj_iff.mp hpq).2)

/-- Exhaust all incoming labels at fixed current-shell order. For an
index of the form `Σ m, I m` this removes the source-order cutoff as
well as any spatial occurrence cutoff. The absolute row mass used
here is confined to the fixed arity. -/
theorem scalarArity_hasSum_of_wordHasSum {n : ℕ} {I : Type*}
    (C : Matrix (Fin n) (Fin n) ℂ) (word : I → List (Fin n × Bool))
    (c : I → ℂ) (W : Algebra n) (heven : ∀ i, Even (word i).length) (d : ℕ)
    (hW : HasSum (fun i => c i • scalarArityWord (word i)) W)
    (hAbs : Summable (fun h => ‖scalarArityRow C word c d h‖)) :
    HasSum (scalarArityRow C word c d)
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        (gaussianCovarianceFunctional C) W) d) := by
  cases d with
  | zero => simp [firstSourceOrdinaryLogCoefficient, ScalarArityIndex]
  | succ d =>
    let J := ScalarArityIndex word (d+1)
    let v := scalarArityRow C word c (d+1)
    let cutoffFintype (F : Finset I) :
        Fintype (ScalarArityIndex (word ∘ (Subtype.val : ↥F → I)) (d+1)) := by
      unfold ScalarArityIndex
      infer_instance
    let K (F : Finset I) : Finset J :=
      (@Finset.univ _ (cutoffFintype F)).map (scalarCutoffEmbedding (d := d) word F)
    have hCover (h : J) : ∀ᶠ F : Finset I in atTop, h ∈ K F := by
      classical
      filter_upwards [eventually_ge_atTop (Finset.univ.image h.1)] with F hF
      let p (i : Fin (d+1)) : ↥F := ⟨h.1 i, hF (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
      refine Finset.mem_map.mpr ⟨⟨p, h.2⟩, @Finset.mem_univ _ (cutoffFintype F) _, ?_⟩
      cases h
      rfl
    have hFinite (F : Finset I) : (∑ h ∈ K F, v h) =
        firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
          (gaussianCovarianceFunctional C) (∑ i ∈ F, c i • scalarArityWord (word i))) (d+1) := by
      let scalarCutoffFintype : Fintype (ScalarArityIndex (word ∘ (Subtype.val : ↥F → I)) (d+1)) :=
        cutoffFintype F
      have h := (scalarArity_hasSum_of_finiteWordSum C (word ∘ (Subtype.val : ↥F → I))
        (c ∘ Subtype.val) (fun i => heven i.val) (d+1)).tsum_eq
      rw [tsum_fintype] at h
      change (∑ h ∈ (@Finset.univ _ (cutoffFintype F)).map (scalarCutoffEmbedding (d := d) word F),
        v h) = _
      rw [Finset.sum_map]
      exact h.trans (congrArg
        (fun W => firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
          (gaussianCovarianceFunctional C) W) (d+1))
        (Finset.sum_coe_sort F (fun i => c i • scalarArityWord (word i))))
    have hCofinal : Tendsto K atTop atTop := by
      refine tendsto_atTop.2 fun H => ?_
      exact (eventually_all_finset H).2 fun h _ => hCover h
    have hLimit : Tendsto (fun F : Finset I => ∑ h ∈ K F, v h) atTop (𝓝 (∑' h, v h)) :=
      hAbs.of_norm.hasSum.comp hCofinal
    have hCoeff := ((scalarLog_continuous C (d+1)).tendsto W).comp hW
    have hLimit' := hLimit.congr (fun F => hFinite F)
    exact (tendsto_nhds_unique hLimit' hCoeff) ▸ hAbs.of_norm.hasSum

/-- When the incoming labelled words represent the actual prepared
interaction, the row majorant supplies its scalar connected mass.
The incoming label set is graded by source order, starting at zero. -/
theorem preparedMass_of_sourceGradedWords {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (k : ℕ) {R : ℝ} {I : ℕ → Type*}
    (word : (Σ m, I m) → List (Fin G.modes × Bool))
    (c : CoefficientRgFiniteSource E → (Σ m, I m) → ℂ)
    (heven : ∀ i, Even (word i).length) :
    let C := physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1
    ScalarArityEnvelope (fun X h => scalarArityRow C word (c X) h.1 h.2) R →
    (∀ X, ‖X‖ ≤ R → HasSum (fun i => c X i • scalarArityWord (word i))
      (preparedInteraction G A V Z k X)) →
    ∀ X, ‖X‖ ≤ R → ScalarConnectedMass G A V Z k X := by
  intro C hEnvelope hInput
  let row (X : CoefficientRgFiniteSource E) (h : Σ d, ScalarArityIndex word d) :=
    scalarArityRow C word (c X) h.1 h.2
  apply preparedMass_of_rows G A V Z k row hEnvelope
  intro X hX d
  obtain ⟨b, hb, hBound⟩ := hEnvelope
  have h := hb.of_nonneg_of_le (fun h => norm_nonneg (row X h)) (hBound X hX)
  have hd := ((summable_sigma_of_nonneg (f := fun h => ‖row X h‖) (fun h => norm_nonneg _)).mp h).1 d
  exact scalarArity_hasSum_of_wordHasSum C word (c X) _ heven d (hInput X hX) hd

/-- The sum of the full scalar rows minus its zero-source value is
the analytic based logarithm of the physical augmentation ratio. -/
theorem basedLog_rowSum_of_rows {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (k : ℕ) {R : ℝ} (hR : 0 < R) {I : ℕ → Type*}
    (v : CoefficientRgFiniteSource E → (Σ d, I d) → ℂ)
    (hZ : ∀ X, AnalyticAt ℂ Z X)
    (hEven : ∀ X, ‖X‖ ≤ R → GrassmannEven (Z X))
    (hVac : ∀ X, ‖X‖ ≤ R → grassmannScalarPart G.modes (moment G A V Z k X) ≠ 0)
    (hCont : ∀ h, ContinuousOn (fun X => v X h) (Metric.ball 0 R))
    (hEnvelope : ScalarArityEnvelope v R)
    (hRows : ∀ X, ‖X‖ ≤ R → ∀ d, HasSum (fun i : I d => v X ⟨d,i⟩)
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        (gaussianCovarianceFunctional (physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1))
        (preparedInteraction G A V Z k X)) d)) :
    let C (X : CoefficientRgFiniteSource E) := ∑' h, v X h
    AnalyticOnNhd ℂ (fun X => C X - C 0) (Metric.ball 0 R) ∧
      (∀ X, ‖X‖ ≤ R → Complex.exp (C X - C 0) =
        augmentationRatio G A V Z k X / augmentationRatio G A V Z k 0) := by
  intro C
  obtain ⟨b, hb, hBound⟩ := hEnvelope
  let u := augmentationRatio G A V Z k
  have hn {X : CoefficientRgFiniteSource E} (hX : X ∈ Metric.ball 0 R) : ‖X‖ ≤ R :=
    le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hX)
  have hu (X : CoefficientRgFiniteSource E) (hX : ‖X‖ ≤ R) : u X = Complex.exp (C X) :=
    augmentationRatio_eq_exp_rowSum_of_rows G A V Z k (v X) X (hEven X hX) (hVac X hX)
      (hb.of_nonneg_of_le (fun _ => norm_nonneg _) (hBound X hX)) (hRows X hX)
  have hC : ContinuousOn C (Metric.ball 0 R) :=
    continuousOn_tsum hCont hb (fun h X hX => hBound X (hn hX) h)
  refine ⟨?_, fun X hX => ?_⟩
  · intro X hX
    have hU : AnalyticAt ℂ u X := by
      let aug := grassmannScalarPart G.modes
      have hM (j : ℕ) : AnalyticAt ℂ (fun Y => aug (moment G A V Z j Y)) X :=
        (aug.toContinuousLinearMap.analyticAt _).comp (moment_analyticAt G A V (hZ X) j)
      exact (hM (k+1)).div (hM k) (hVac X (hn hX))
    have hUne : u X ≠ 0 := fun hz => Complex.exp_ne_zero _ ((hu X (hn hX)).symm.trans hz)
    have hLog : AnalyticAt ℂ (fun Y => Complex.log (u Y / u X)) X :=
      (hU.div_const (c := u X)).clog (by simp [div_self hUne])
    have hN := Metric.isOpen_ball.mem_nhds hX
    have hCa := (hC X hX).continuousAt hN
    have hIm : ContinuousAt (fun Y => (C Y - C X).im) X :=
      Complex.continuous_im.continuousAt.comp (hCa.sub continuousAt_const)
    have hlo : ∀ᶠ Y in 𝓝 X, -Real.pi < (C Y - C X).im :=
      continuousAt_const.eventually_lt hIm (by simpa using neg_lt_zero.mpr Real.pi_pos)
    have hhi : ∀ᶠ Y in 𝓝 X, (C Y - C X).im < Real.pi :=
      hIm.eventually_lt continuousAt_const (by simpa using Real.pi_pos)
    have hLocal : (fun Y => Complex.log (u Y / u X)) =ᶠ[𝓝 X] fun Y => C Y - C X := by
      filter_upwards [hN, hlo, hhi] with Y hY hl hh
      rw [hu Y (hn hY), hu X (hn hX), ← Complex.exp_sub, Complex.log_exp hl hh.le]
    exact ((hLog.congr hLocal).add (analyticAt_const (v := C X - C 0))).congr
      (Eventually.of_forall fun Y => by dsimp; ring)
  · rw [Complex.exp_sub, ← hu X hX, ← hu 0 (by simpa using hR.le)]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
