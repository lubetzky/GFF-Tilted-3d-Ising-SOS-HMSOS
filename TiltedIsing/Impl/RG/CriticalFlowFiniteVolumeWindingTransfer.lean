-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowFiniteVolumeProbeComparison
public import TiltedIsing.Impl.RG.CriticalFlowWindingProbeLimit
import Mathlib.Tactic

/-! # Finite winding bounds and critical-flow scalar slopes

§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. Use the same finite mode
coefficients for the actual and canonical calculations, and apply the
winding estimate before taking the divided difference.
-/

public section
open Filter
open scoped Topology
namespace TiltedIsing.Impl.RG
open Grassmann

/-- The exceptional-pattern size reserve can use the same rate as the
regular winding reserve for all sufficiently large tori. -/
theorem finiteVolumeWinding_max_eq_of_size_reserve
    {N a s c : ℝ} (hN : 0 ≤ N) (ha : 0 < a) (hc : 0 ≤ c)
    (hsize : s ≤ a ^ 2 * N) :
    max (Real.exp (-c * Real.sqrt (N * s))) (Real.exp (-c * (a * N))) =
      Real.exp (-c * Real.sqrt (N * s)) := by
  apply max_eq_left
  apply Real.exp_le_exp.mpr
  have hsq : N * s ≤ (a * N) ^ 2 := by
    calc
      _ ≤ N * (a ^ 2 * N) := mul_le_mul_of_nonneg_left hsize hN
      _ = _ := by ring
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (mul_nonneg ha.le hN)] at h
  exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hc)

/-- Two stretched-exponential probe estimates at one fixed admissible
prefix identify the bulk slopes. The finite reads use the same
covariance, correction and retained-field map on both sides. -/
theorem criticalSlope_eq_of_actualFiniteVolumeWindingBounds
    {d : ℕ → ℕ}
    (P ξ ψ : ∀ N, ℕ → GeneratorSpace (d N) →ₗ[ℂ] GeneratorSpace (d N))
    (C : ∀ N, ℕ → Matrix (Fin (d N)) (Fin (d N)) ℂ)
    (A : ∀ N, ℕ → Algebra (d N)) (hA : ∀ N j, IsNilpotent (A N j))
    (Z₀ : ∀ N, Algebra (d N)) (j : ℕ) (read : ∀ N, Algebra (d N) → ℂ)
    {f g : ℝ → ℂ} (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝[≠] 0))
    {b c s Bf Bg : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 0 < s)
    (hspace : ∀ᶠ N : ℕ in atTop, b / ((N : ℝ) + 1) ≤ |u N|) :
    let actual := fun N => read N (ExteriorAlgebra.map (P N j)
      (finiteVolumeConnectedInteraction (finiteVolumeNormalizedPartitionHistory
        (C N) (fun k => (ξ N k).comp (P N k)) (fun k => (ψ N k).comp (P N k))
        (A N) (Z₀ N) j)))
    let canonical := fun N => read N (finiteVolumeModeClassPolynomial (P N j)
      (finiteVolumeModeClassConnected (P N j)
        (finiteVolumeModeClassHistory (P N) (ξ N) (ψ N) (C N) (A N) (hA N)
          (Quotient.mk _ (Z₀ N)) j)))
    (∀ᶠ N : ℕ in atTop, ‖f (u N) - actual N‖ ≤
      Bf * Real.exp (-c * Real.sqrt (((N : ℝ) + 1) * s))) →
    (∀ᶠ N : ℕ in atTop, ‖g (u N) - canonical N‖ ≤
      Bg * Real.exp (-c * Real.sqrt (((N : ℝ) + 1) * s))) →
    deriv f 0 = deriv g 0 := by
  intro actual canonical hactual hcanonical
  exact criticalSlope_eq_of_actualFiniteVolumeProbes P ξ ψ C A hA Z₀ j read hf hg u hu
    (criticalFiniteProbe_tendsto_normalizedError_of_winding u (f ∘ u) actual hb hc hs hspace hactual)
    (criticalFiniteProbe_tendsto_normalizedError_of_winding u (g ∘ u) canonical hb hc hs hspace hcanonical)

/-- The kinetic scalar obtained from finite active-field classes. Two
nearby momentum samples give the difference quotient, so this readout
also applies when zero momentum is absent from the shifted grid. -/
@[expose] noncomputable def criticalFiniteClassScalar
    (D : AdaptedInfraredCutoffData) {d : ℕ → ℕ}
    (P : ∀ N, GeneratorSpace (d N) →ₗ[ℂ] GeneratorSpace (d N))
    (X : ∀ N, FiniteVolumeModeClass (P N))
    (read : ∀ N, Bool → Algebra (d N) → ℂ) (u : ℕ → ℝ) : ℝ :=
  let s := Filter.limUnder atTop (fun N =>
    (u N)⁻¹ • (read N true (finiteVolumeModeClassPolynomial (P N) (X N)) -
      read N false (finiteVolumeModeClassPolynomial (P N) (X N))))
  (s / linearDispersion D.shell 0 (jetMomentumBasis 0)).re

/-- The unrescaled reference output at the chosen finite prefix uses
the same coefficient limit whether computed by the class recursion or
by the normalized Grassmann integration. The retained-field projection
and both coefficient probes are shared by the two constructions. -/
theorem criticalFiniteClassScalar_eq_actual_history
    (D : AdaptedInfraredCutoffData) {d : ℕ → ℕ}
    (P ξ ψ : ∀ N, ℕ → GeneratorSpace (d N) →ₗ[ℂ] GeneratorSpace (d N))
    (C : ∀ N, ℕ → Matrix (Fin (d N)) (Fin (d N)) ℂ)
    (A : ∀ N, ℕ → Algebra (d N)) (hA : ∀ N j, IsNilpotent (A N j))
    (Z₀ : ∀ N, Algebra (d N)) (j : ℕ)
    (read : ∀ N, Bool → Algebra (d N) → ℂ) (u : ℕ → ℝ) :
    criticalFiniteClassScalar D (fun N => P N j)
      (fun N => finiteVolumeModeClassConnected (P N j) (finiteVolumeModeClassHistory
        (P N) (ξ N) (ψ N) (C N) (A N) (hA N) (Quotient.mk _ (Z₀ N)) j)) read u =
    criticalFiniteClassScalar D (fun N => P N j)
      (fun N => Quotient.mk _ (finiteVolumeConnectedInteraction (finiteVolumeNormalizedPartitionHistory
        (C N) (fun k => (ξ N k).comp (P N k)) (fun k => (ψ N k).comp (P N k))
        (A N) (Z₀ N) j))) read u := by
  congr 1
  funext N
  exact finiteVolumeModeClassHistory_connected_eq_actual (P N) (ξ N) (ψ N) (C N) (A N)
    (hA N) (Z₀ N) j

/-- The common finite class readout converges to the bulk kinetic scalar
when both sampled momenta have a winding estimate against a
differentiable representative. The sample points may approach zero
off the coordinate axis, while their difference is along the axis. -/
theorem criticalFiniteClassScalar_eq_of_winding
    (D : AdaptedInfraredCutoffData) {d : ℕ → ℕ}
    (P : ∀ N, GeneratorSpace (d N) →ₗ[ℂ] GeneratorSpace (d N))
    (X : ∀ N, FiniteVolumeModeClass (P N))
    (read : ∀ N, Bool → Algebra (d N) → ℂ)
    (q r : ℕ → ℝ × ℝ) (u : ℕ → ℝ)
    (hq : Tendsto q atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0))
    (hdir : ∀ᶠ N in atTop, q N - r N = u N • jetMomentumBasis 0)
    {f : ℝ × ℝ → ℂ} {F : (ℝ × ℝ) →L[ℝ] ℂ} (hf : HasStrictFDerivAt f F 0)
    {b c s B₁ B₂ : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 0 < s)
    (hspace : ∀ᶠ N : ℕ in atTop, b / ((N : ℝ) + 1) ≤ |u N|)
    (h₁ : ∀ᶠ N in atTop,
      ‖read N true (finiteVolumeModeClassPolynomial (P N) (X N)) - f (q N)‖ ≤
        B₁ * Real.exp (-c * Real.sqrt (((N : ℝ) + 1) * s)))
    (h₂ : ∀ᶠ N in atTop,
      ‖read N false (finiteVolumeModeClassPolynomial (P N) (X N)) - f (r N)‖ ≤
        B₂ * Real.exp (-c * Real.sqrt (((N : ℝ) + 1) * s))) :
    criticalFiniteClassScalar D P X read u =
      (F (jetMomentumBasis 0) / linearDispersion D.shell 0 (jetMomentumBasis 0)).re := by
  let g₁ := fun N => read N true (finiteVolumeModeClassPolynomial (P N) (X N))
  let g₂ := fun N => read N false (finiteVolumeModeClassPolynomial (P N) (X N))
  let e := jetMomentumBasis 0
  have he : ‖e‖ = 1 := by norm_num [e, jetMomentumBasis, Prod.norm_def]
  have hnz : ∀ᶠ N in atTop, u N ≠ 0 := hspace.mono fun N hN =>
    abs_ne_zero.mp (ne_of_gt ((div_pos hb (by positivity)).trans_le hN))
  have hnorm : ∀ᶠ N in atTop, ‖q N - r N‖ = |u N| :=
    hdir.mono (fun _ hN => by rw [hN, norm_smul, he, mul_one, Real.norm_eq_abs])
  have hlittle := ((hf.isLittleO.comp_tendsto (hq.prodMk_nhds hr)).norm_left).norm_right
  have hnonzero : ∀ᶠ N in atTop, ‖q N - r N‖ ≠ 0 := by
    filter_upwards [hnorm, hnz] with N hN hzN
    rw [hN]
    exact abs_ne_zero.mpr hzN
  have hratio := (Asymptotics.isLittleO_iff_tendsto' (f := fun N => ‖f (q N) - f (r N) -
      F (q N - r N)‖) (g := fun N => ‖q N - r N‖)
      (hnonzero.mono fun _ hN h => (hN h).elim)).mp hlittle
  have hbulk : Tendsto (fun N => (u N)⁻¹ • (f (q N) - f (r N))) atTop (𝓝 (F e)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply hratio.congr'
    filter_upwards [hdir, hnorm, hnz] with N hdN hmN hzN
    have hF : (u N)⁻¹ • F (q N - r N) = F e := by
      rw [hdN, map_smul, smul_smul, inv_mul_cancel₀ hzN, one_smul]
    rw [hmN, ← hF, ← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, div_eq_inv_mul]
  have hb₁ := criticalFiniteProbe_tendsto_normalizedError_of_winding u g₁ (f ∘ q)
    hb hc hs hspace h₁
  have hb₂ := criticalFiniteProbe_tendsto_normalizedError_of_winding u g₂ (f ∘ r)
    hb hc hs hspace h₂
  have hnormalized (g g' : ℕ → ℂ)
      (h : Tendsto (fun N => ‖g N - g' N‖ / |u N|) atTop (𝓝 0)) :
      Tendsto (fun N => (u N)⁻¹ • (g N - g' N)) atTop (𝓝 (0 : ℂ)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero, norm_smul, norm_inv, Real.norm_eq_abs, div_eq_inv_mul] using h
  have hlim : Tendsto (fun N => (u N)⁻¹ • (g₁ N - g₂ N)) atTop (𝓝 (F e)) := by
    have ht := ((hnormalized g₁ (f ∘ q) hb₁).sub
      (hnormalized g₂ (f ∘ r) hb₂)).add hbulk
    simp only [sub_zero, zero_add] at ht
    apply ht.congr
    intro N
    simp only [Function.comp_apply, smul_sub]
    abel
  unfold criticalFiniteClassScalar
  rw [hlim.limUnder_eq]

/-- The two bulk action classes have the same kinetic scalar if both
are approximated, at the two probe momenta, by the same finite class.
The bulk-jet subtraction and the chart bounds enter through the
winding estimates for the class readouts. -/
theorem criticalReferenceActionScalar_eq_of_sharedFiniteClassWinding
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U V : SourceRGAction D (j + 1))
    {d : ℕ → ℕ} (P : ∀ N, GeneratorSpace (d N) →ₗ[ℂ] GeneratorSpace (d N))
    (X : ∀ N, FiniteVolumeModeClass (P N))
    (read : ∀ N, Bool → Algebra (d N) → ℂ)
    (q r : ℕ → ℝ × ℝ) (u : ℕ → ℝ)
    (hq : Tendsto q atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0))
    (hdir : ∀ᶠ N in atTop, q N - r N = u N • jetMomentumBasis 0)
    {F G : (ℝ × ℝ) →L[ℝ] ℂ}
    (hF : HasStrictFDerivAt (criticalQuadraticClassSymbol D (j + 1) U 0) F 0)
    (hG : HasStrictFDerivAt (criticalQuadraticClassSymbol D (j + 1) V 0) G 0)
    {b c s B₁ B₂ : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 0 < s)
    (hspace : ∀ᶠ N : ℕ in atTop, b / ((N : ℝ) + 1) ≤ |u N|) :
    let obs := fun N i => read N i (finiteVolumeModeClassPolynomial (P N) (X N))
    let bound := fun N => Real.exp (-c * Real.sqrt (((N : ℝ) + 1) * s))
    let close := fun (W : SourceRGAction D (j + 1)) B =>
      (∀ᶠ N in atTop, ‖obs N true - criticalQuadraticClassSymbol D (j + 1) W 0 (q N)‖ ≤
        B * bound N) ∧
      (∀ᶠ N in atTop, ‖obs N false - criticalQuadraticClassSymbol D (j + 1) W 0 (r N)‖ ≤
        B * bound N)
    close U B₁ → close V B₂ →
    criticalReferenceActionScalar D j U = criticalReferenceActionScalar D j V := by
  intro obs bound close hU hV
  have h₁ := criticalFiniteClassScalar_eq_of_winding D P X read q r u hq hr hdir
    hF hb hc hs hspace hU.1 hU.2
  have h₂ := criticalFiniteClassScalar_eq_of_winding D P X read q r u hq hr hdir
    hG hb hc hs hspace hV.1 hV.2
  rw [criticalQuadraticClassSymbol_fderiv_basis D (j + 1) U 0 0 hF.hasFDerivAt] at h₁
  rw [criticalQuadraticClassSymbol_fderiv_basis D (j + 1) V 0 0 hG.hasFDerivAt] at h₂
  exact h₁.symm.trans h₂

end TiltedIsing.Impl.RG
