-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowWindingProbeLimit
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import Mathlib.Tactic

/-! # Comparing the critical readout using the actual finite interaction

§5.4.1 [`sec:infrared-scales`]; Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]. A coefficient probe of the finite
connected class is exactly a probe of the normalized Grassmann integral.
Two estimates against this common coefficient suffice at every queried
prefix, even when the grid omits the origin.
-/

public section
open Filter
open scoped Topology
namespace TiltedIsing.Impl.RG
open Grassmann

/-- The normalized winding error also identifies the value at the origin.
Thus a translated reciprocal grid needs only the nonzero probes. -/
theorem criticalSlope_eq_of_approximateProbes
    {f g : ℝ → ℂ} (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝[≠] 0))
    (he : Tendsto (fun N => ‖f (u N) - g (u N)‖ / |u N|) atTop (𝓝 0)) :
    deriv f 0 = deriv g 0 := by
  have huv : Tendsto u atTop (𝓝 0) := hu.mono_right inf_le_left
  have hF : Tendsto f (𝓝 0) (𝓝 (f 0)) := hf.continuousAt
  have hG : Tendsto g (𝓝 0) (𝓝 (g 0)) := hg.continuousAt
  have hn := ((hF.comp huv).sub (hG.comp huv)).norm
  have he' := he.mul huv.abs
  have hn' : Tendsto (fun N => ‖f (u N) - g (u N)‖) atTop (𝓝 0) := by
    simp only [zero_mul] at he'
    apply he'.congr'
    have hnz : ∀ᶠ N in atTop, u N ≠ 0 :=
      hu.eventually (self_mem_nhdsWithin : {x : ℝ | x ≠ 0} ∈ 𝓝[≠] 0)
    filter_upwards [hnz] with N hN
    exact div_mul_cancel₀ _ (abs_ne_zero.mpr hN)
  have hzero : f 0 = g 0 :=
    sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hn hn'))
  exact criticalSlope_eq_of_approximateFiniteMomentumProbes hf hg u hu hzero he

private theorem criticalSlope_eq_of_commonFiniteProbe
    {f g : ℝ → ℂ} (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝[≠] 0))
    (actual : ℕ → ℂ)
    (hactual : Tendsto (fun N => ‖f (u N) - actual N‖ / |u N|) atTop (𝓝 0))
    (hcanonical : Tendsto (fun N => ‖g (u N) - actual N‖ / |u N|) atTop (𝓝 0)) :
    deriv f 0 = deriv g 0 := by
  apply criticalSlope_eq_of_approximateProbes hf hg u hu
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    (by simpa only [zero_add] using hactual.add hcanonical)
  filter_upwards with N
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  simpa only [norm_sub_rev (actual N) (g (u N))] using
    norm_sub_le_norm_sub_add_norm_sub (f (u N)) (actual N) (g (u N))

/-- Equality of the finite probes and qualitative convergence at their
moving momenta do not suffice to identify the bulk slopes. -/
theorem criticalSlope_ne_possible_of_qualitativeProbes :
    ∃ (f g : ℝ → ℂ) (u : ℕ → ℝ) (read : ℕ → ℂ),
      DifferentiableAt ℝ f 0 ∧ DifferentiableAt ℝ g 0 ∧
      Tendsto u atTop (𝓝[≠] 0) ∧
      Tendsto (fun N => f (u N) - read N) atTop (𝓝 0) ∧
      Tendsto (fun N => g (u N) - read N) atTop (𝓝 0) ∧
      deriv f 0 ≠ deriv g 0 := by
  let u : ℕ → ℝ := fun N => ((N : ℝ) + 1)⁻¹
  have hu : Tendsto u atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
      tendsto_natCast_atTop_atTop)
  have hu' : Tendsto u atTop (𝓝[≠] 0) := by
    apply tendsto_inf.mpr
    refine ⟨hu, tendsto_principal.mpr (Eventually.of_forall fun N => ?_)⟩
    exact (inv_pos.mpr (by positivity : 0 < (N : ℝ) + 1)).ne'
  have hF : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 :=
    Complex.ofRealCLM.hasDerivAt
  have hG : HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 0 := hasDerivAt_const _ _
  refine ⟨_, _, u, fun _ => 0, hF.differentiableAt, hG.differentiableAt, hu', ?_, ?_, ?_⟩
  · simpa only [sub_zero, Complex.ofReal_zero, Function.comp_def] using
      (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp hu
  · simpa only [sub_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  · rw [hF.deriv, hG.deriv]
    exact one_ne_zero

/-- Compare two bulk symbols with coefficient probes of the actual finite
normalized partition history and its finite canonical class, respectively.
Neither estimate refers to a lift of the finite interaction to the lattice.
The last retention map at the queried prefix is taken in the unrescaled
output fields when this result is used for scalar absorption. -/
theorem criticalSlope_eq_of_actualFiniteVolumeProbes
    {d : ℕ → ℕ}
    (P ξ ψ : ∀ N, ℕ → GeneratorSpace (d N) →ₗ[ℂ] GeneratorSpace (d N))
    (C : ∀ N, ℕ → Matrix (Fin (d N)) (Fin (d N)) ℂ)
    (A : ∀ N, ℕ → Algebra (d N)) (hA : ∀ N j, IsNilpotent (A N j))
    (Z₀ : ∀ N, Algebra (d N)) (j : ℕ) (read : ∀ N, Algebra (d N) → ℂ)
    {f g : ℝ → ℂ} (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝[≠] 0)) :
    let actual := fun N => read N (ExteriorAlgebra.map (P N j)
      (finiteVolumeConnectedInteraction (finiteVolumeNormalizedPartitionHistory
        (C N) (fun k => (ξ N k).comp (P N k)) (fun k => (ψ N k).comp (P N k))
        (A N) (Z₀ N) j)))
    let canonical := fun N => read N (finiteVolumeModeClassPolynomial (P N j)
      (finiteVolumeModeClassConnected (P N j)
        (finiteVolumeModeClassHistory (P N) (ξ N) (ψ N) (C N) (A N) (hA N)
          (Quotient.mk _ (Z₀ N)) j)))
    Tendsto (fun N => ‖f (u N) - actual N‖ / |u N|) atTop (𝓝 0) →
    Tendsto (fun N => ‖g (u N) - canonical N‖ / |u N|) atTop (𝓝 0) →
    deriv f 0 = deriv g 0 := by
  intro actual canonical hactual hcanonical
  have hclass (N : ℕ) : canonical N = actual N :=
    finiteVolumeModeClassHistory_readout_eq_actual (P N) (ξ N) (ψ N)
      (C N) (A N) (hA N) (Z₀ N) j (read N)
  apply criticalSlope_eq_of_commonFiniteProbe hf hg u hu actual hactual
  simpa only [hclass] using hcanonical

/-- For the running reference model the finite probes can use the actual
diagonal shell multiplier and the unrestricted Gaussian expectation.
The retained-field map incorporates precisely the previous scalar ratios.
The terminal output is unrescaled, as required by §5.4.1 [`sec:infrared-scales`]. -/
theorem criticalSlope_eq_of_adaptedReferenceProbes
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℝ) (j : ℕ)
    {n : ℕ → ℕ} (w : ∀ N, Fin (n N) → Fin 2)
    (q : ∀ N, Fin (n N) → ℝ × ℝ)
    (A : ∀ N, ℕ → Algebra (n N)) (hA : ∀ N k, IsNilpotent (A N k))
    (read : ∀ N, Algebra (n N) → ℂ)
    {f g : ℝ → ℂ} (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝[≠] 0)) :
    let a := fun (k : ℕ) (_ : Fin 2) x =>
      1 + (z k : ℂ) * (adaptedInfraredCutoff D k x : ℂ)
    let Z := fun k => (criticalCumulativeNormalization z (k - 1) : ℂ)
    let c := fun k => (1 + z k : ℂ)
    let τ := fun k => if k < j then ((Real.sqrt (1 + z (k + 1)))⁻¹ : ℝ) else 1
    let P := fun N k => finiteVolumeActiveModeProjection (finiteVolumeAdaptedActiveModes D k (q N))
    let C := fun N k => Matrix.diagonal (fun i => jetWickAdaptedRunningMultiplier D k (w N i)
      (a k (w N i)) (Z k) (c k) true (q N i))
    let ψ := fun N k => (τ k : ℂ) • P N (k + 1)
    let ξ := fun (_ : ℕ) (_ : ℕ) => LinearMap.id
    let actual := fun N => read N (ExteriorAlgebra.map (P N (j + 1))
      (finiteVolumeConnectedInteraction (finiteVolumeNormalizedPartitionHistory
        (C N) (ξ N) (ψ N) (A N) 1 (j + 1))))
    let canonical := fun N => read N (finiteVolumeModeClassPolynomial (P N (j + 1))
      (finiteVolumeModeClassConnected (P N (j + 1))
        (finiteVolumeModeClassHistory (P N) (ξ N) (ψ N) (C N) (A N) (hA N)
          (Quotient.mk _ 1) (j + 1))))
    Tendsto (fun N => ‖f (u N) - actual N‖ / |u N|) atTop (𝓝 0) →
    Tendsto (fun N => ‖g (u N) - canonical N‖ / |u N|) atTop (𝓝 0) →
    deriv f 0 = deriv g 0 := by
  intro a Z c τ P C ψ ξ actual canonical hactual hcanonical
  have hclass (N : ℕ) : canonical N = actual N := by
    dsimp only [canonical, actual]
    rw [finiteVolumeAdaptedModeClassHistory_eq_actual D (w N) (q N) a Z c
      (fun k => (τ k : ℂ)) true (A N) (hA N) 1 (j + 1)]
    rfl
  apply criticalSlope_eq_of_commonFiniteProbe hf hg u hu actual hactual
  simpa only [hclass] using hcanonical

/-- The diagonal quadratic symbol on the adapted slow fields. The
extension outside the adapted region only lets us use a full-space germ. -/
@[expose] noncomputable def criticalQuadraticClassSymbol
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U : SourceRGAction D j)
    (w : Fin 2) (q : ℝ × ℝ) : ℂ := by
  classical
  exact if h : momentumNorm (D.A q) ≤ 2 * infraredScale D.shell j then
    Quotient.liftOn U
      (fun K => K.symbol 1 (jetQuadraticLabels w) (fun _ => q))
      (fun _ _ hKL => hKL 1 _ _ ⟨fun _ => h, (jetPhysicalCarrier_quadratic w _ le_rfl).2⟩)
    else 0

/-- The coordinate line through zero of the class-invariant quadratic symbol. -/
@[expose] noncomputable def criticalQuadraticClassLine
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U : SourceRGAction D j)
    (w a : Fin 2) (t : ℝ) : ℂ :=
  criticalQuadraticClassSymbol D j U w (t • jetMomentumBasis a)

/-- Close to zero, a representative evaluates the class line. Hence
differentiating the class line recovers the class's local slope. -/
theorem criticalQuadraticClassLine_deriv
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U : SourceRGAction D j) (w a : Fin 2) :
    deriv (criticalQuadraticClassLine D j U w a) 0 = U.localPart.slope w a := by
  induction U using Quotient.inductionOn with
  | _ K =>
    have hs : 0 < 2 * infraredScale D.shell j :=
      mul_pos (by norm_num) (div_pos D.shell.dStar.property (by positivity))
    have hc : Continuous (fun t : ℝ => momentumNorm (D.A (t • jetMomentumBasis a))) :=
      (by fun_prop [momentumNorm] : Continuous momentumNorm).comp
        (D.A.continuous.comp (by fun_prop))
    have ht : ∀ᶠ t : ℝ in 𝓝 0,
        momentumNorm (D.A (t • jetMomentumBasis a)) < 2 * infraredScale D.shell j :=
      hc.continuousAt.eventually_lt continuousAt_const (by simpa [momentumNorm] using hs)
    have he : criticalQuadraticClassLine D j (Quotient.mk _ K) w a =ᶠ[𝓝 0]
        (fun t : ℝ => K.symbol 1 (jetQuadraticLabels w) (fun _ => t • jetMomentumBasis a)) :=
      ht.mono (fun _ h => by simp only [criticalQuadraticClassLine, criticalQuadraticClassSymbol, dif_pos h.le,
        Quotient.liftOn_mk])
    exact he.deriv_eq

/-- A planar differential of the class-invariant quadratic symbol
gives its local slope when evaluated on a coordinate basis vector. -/
theorem criticalQuadraticClassSymbol_fderiv_basis
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U : SourceRGAction D j) (w a : Fin 2)
    {F : (ℝ × ℝ) →L[ℝ] ℂ}
    (hF : HasFDerivAt (criticalQuadraticClassSymbol D j U w) F 0) :
    F (jetMomentumBasis a) = U.localPart.slope w a := by
  have hp : HasDerivAt (fun t : ℝ => t • jetMomentumBasis a) (jetMomentumBasis a) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (jetMomentumBasis a)
  have h := hF.comp_hasDerivAt_of_eq 0 hp (zero_smul ℝ _).symm
  exact h.deriv.symm.trans (criticalQuadraticClassLine_deriv D j U w a)

/-- The finite comparison at every positive admissible prefix suffices
for the normalization induction. Prefix zero is handled by the exact
kernel identity, so it needs no finite-size estimate. -/
theorem sourceCriticalNormalization_ratio_of_actualFiniteVolumeProbes
    (D : AdaptedInfraredCutoffData) (l : CriticalQuarticHistory) {b : ℝ}
    (hcanonical : let S := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
      (∀ j, 0 < S.Z j) ∧ ∀ j, |S.Z (j + 1) / S.Z j - 1| ≤ b)
    (hcompare : let d := criticalHalfCutoff D
      let initial := criticalMatchingShell d (adaptedInfraredCutoff D 0) true
      let R := sourceCriticalNormalization d initial l
      ∀ j > 0, (∀ k ≤ j, |R.z k| ≤ b) →
        let f := criticalQuadraticClassLine d (j + 1)
          (criticalReferenceOutputAction d initial l R.z j) 0 0
        let g := criticalQuadraticClassLine d (j + 1)
          (Quotient.mk _ (criticalCanonicalReferenceUnrescaled D l R.z j)) 0 0
        DifferentiableAt ℝ f 0 ∧ DifferentiableAt ℝ g 0 ∧
        ∃ (u : ℕ → ℝ) (n : ℕ → ℕ)
          (P ξ ψ : ∀ N, ℕ → GeneratorSpace (n N) →ₗ[ℂ] GeneratorSpace (n N))
          (C : ∀ N, ℕ → Matrix (Fin (n N)) (Fin (n N)) ℂ)
          (A : ∀ N, ℕ → Algebra (n N)) (hA : ∀ N k, IsNilpotent (A N k))
          (read : ∀ N, Algebra (n N) → ℂ),
          Tendsto u atTop (𝓝[≠] 0) ∧
          Tendsto (fun N => ‖f (u N) - read N (ExteriorAlgebra.map (P N (j + 1))
            (finiteVolumeConnectedInteraction (finiteVolumeNormalizedPartitionHistory
              (C N) (fun k => (ξ N k).comp (P N k)) (fun k => (ψ N k).comp (P N k))
              (A N) 1 (j + 1))))‖ / |u N|) atTop (𝓝 0) ∧
          Tendsto (fun N => ‖g (u N) - read N (finiteVolumeModeClassPolynomial (P N (j + 1))
            (finiteVolumeModeClassConnected (P N (j + 1))
              (finiteVolumeModeClassHistory (P N) (ξ N) (ψ N) (C N) (A N) (hA N)
                (Quotient.mk _ 1) (j + 1))))‖ / |u N|) atTop (𝓝 0)) :
    let d := criticalHalfCutoff D
    let initial := criticalMatchingShell d (adaptedInfraredCutoff D 0) true
    let R := sourceCriticalNormalization d initial l
    (∀ j, 0 < R.Z j) ∧ ∀ j, |R.Z (j + 1) / R.Z j - 1| ≤ b := by
  apply sourceCriticalNormalization_ratio_of_canonical_and_prefix_readouts D l _ hcanonical
  dsimp only
  intro j hj
  cases j with
  | zero => rw [criticalReferenceUnrescaled_zero_eq_canonical]; rfl
  | succ k =>
    obtain ⟨hf, hg, u, n, P, ξ, ψ, C, A, hA, read, hu, hactual, hsampled⟩ :=
      hcompare (k + 1) (Nat.zero_lt_succ k) hj
    have h := criticalSlope_eq_of_actualFiniteVolumeProbes P ξ ψ C A hA (fun _ => 1)
      (k + 1 + 1) read hf hg u hu hactual hsampled
    rw [criticalQuadraticClassLine_deriv, criticalQuadraticClassLine_deriv] at h
    change (((criticalReferenceOutputAction (criticalHalfCutoff D) _ l _ _).localPart.slope 0 0) /
      linearDispersion D.shell 0 (jetMomentumBasis 0)).re = _
    rw [h]
    rfl

end TiltedIsing.Impl.RG
