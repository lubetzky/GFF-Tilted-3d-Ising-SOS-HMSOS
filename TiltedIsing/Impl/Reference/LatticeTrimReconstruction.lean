-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeConnectedReconstruction
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticeScaledRow
public import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingPhase
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # Exact reconstruction of bounded-arity signed trim rows -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem hasSum_productRows {A : Type*} {n : ℕ}
    (F : Fin n → A → ℂ) (c : Fin n → ℂ)
    (hF : ∀ i, Summable fun a => ‖F i a‖) (hc : ∀ i, HasSum (F i) (c i)) :
    (Summable fun y : Fin n → A => ‖∏ i, F i (y i)‖) ∧
      HasSum (fun y : Fin n → A => ∏ i, F i (y i)) (∏ i, c i) := by
  induction n with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, norm_one]
      exact ⟨Summable.of_finite, by
        simpa using (hasSum_fintype (fun _ : Fin 0 → A => (1 : ℂ)))⟩
  | succ n ih =>
      let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
      let G (y : Fin n → A) := ∏ i, F i.succ (y i)
      obtain ⟨hG, hSum⟩ := ih (fun i => F i.succ) (fun i => c i.succ)
        (fun i => hF i.succ) (fun i => hc i.succ)
      have he (p : A × (Fin n → A)) : (∏ i, F i (e p i)) = F 0 p.1 * G p.2 := by
        rw [Fin.prod_univ_succ]
        rfl
      have hs : Summable (fun y : Fin (n+1) → A => ‖∏ i, F i (y i)‖) := by
        rw [← e.summable_iff]
        change Summable (fun p : A × (Fin n → A) => ‖∏ i, F i (e p i)‖)
        simp only [he]
        exact (hF 0).mul_norm hG
      refine ⟨hs, hs.of_norm.hasSum_iff.mpr ?_⟩
      rw [← e.tsum_eq]
      simp only [he, Fin.prod_univ_succ]
      rw [← tsum_mul_tsum_of_summable_norm (hF 0) hG, (hc 0).tsum_eq, hSum.tsum_eq]

/-- The unpinned signed row gives the same product of outgoing
Fourier tests. Every occurrence stays at its ordered address. -/
theorem hasSum_nativeJetF54Row_planeWaves {I : Type*} [Fintype I]
    (G : AdaptedInfraredCutoffData) (j : ℕ) (q : I → ℝ × ℝ)
    (hq : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius G j)
    (U : VectorMeasure (I → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    let k := (jetF54SamplingKernel G).kernel G.shell j
    let F (x : I → ℝ × ℝ) := ∏ i, o4WardSamplingPhase (q i) (x i)
    HasSum (fun z : I → ℤ × ℤ => F (rgIntegerDisplacement ∘ z) *
      ∫ᵛ x, (∏ i, k (x i - rgIntegerDisplacement (z i))) ∂[ContinuousLinearMap.mul ℝ ℂ; U])
      (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; U]) := by
  classical
  intro k F
  obtain ⟨B, hB, H⟩ := o4Ward_f54Sampling_row_bound
  have hk : Continuous k := (jetF54SamplingKernel G).continuous G.shell j
  have hrow (x : ℝ × ℝ) : (∑' z, ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ B := (H G j).1 x
  refine hasSum_nativeJetReconstructRow_of_test rgIntegerDisplacement
    (fun _ x z => k (x - rgIntegerDisplacement z))
    (fun _ z => hk.measurable.comp (measurable_id.sub_const _))
    (fun _ => B.toNNReal) (fun _ x => by simpa only [ENNReal.coe_toNNReal hB] using hrow x)
    U F 1 (fun y => by rw [← ofReal_norm, show ‖F y‖ = 1 by
      simp [F, norm_prod, o4WardSamplingPhase_norm]]; simp) ?_
  intro x
  let A (i : I) (z : ℤ × ℤ) :=
    k (x i - rgIntegerDisplacement z) * o4WardSamplingPhase (q i) (rgIntegerDisplacement z)
  have hnorm (i : I) : Summable fun z => ‖A i z‖ := by
    apply Summable.of_enorm
    simpa only [A, norm_mul, o4WardSamplingPhase_norm, mul_one, ← ofReal_norm,
      Real.norm_of_nonneg (norm_nonneg _)] using ne_top_of_le_ne_top hB (hrow (x i))
  let e := Fintype.equivFin I
  have h := (hasSum_productRows (fun i => A (e.symm i))
    (fun i => o4WardSamplingPhase (q (e.symm i)) (x (e.symm i)))
    (fun i => hnorm (e.symm i))
    (fun i => o4Ward_f54Sampling_planeWave G j _ _ (hq (e.symm i)))).2
  rw [← (Equiv.piCongrLeft' (fun _ : Fin (Fintype.card I) => ℤ × ℤ) e.symm).hasSum_iff]
  convert h using 1
  · funext z
    simp only [F, Function.comp_apply, ← Finset.prod_mul_distrib]
    rw [← e.symm.prod_comp]
    apply Finset.prod_congr rfl
    intro i _
    simp [A, Equiv.piCongrLeft', mul_comm]
  · exact (e.symm.prod_comp (fun i => o4WardSamplingPhase (q i) (x i))).symm

/-- The reconstruction of a bounded-arity trim row in physical
positions preserves the degree and spatial weights up to a single
constant. It uses the original integer sites and retains all derivative
labels. Here the spatial radius is the physical scale of the sampler. -/
theorem exists_nativeJetF54Row_trimMass_bound :
    ∃ (B : ℝ≥0) (κ₀ : ℝ), 0 < κ₀ ∧
      ∀ (G : AdaptedInfraredCutoffData) (j : ℕ) {f m : ℕ}
        [Nonempty (Fin f ⊕ Fin m)], f + m ≤ 4 →
        ∀ (T κ ρ s : ℝ) [Fact (0 < infraredScale G.shell j * T)], 0 ≤ κ → κ ≤ κ₀ →
        ∀ (dirs : Fin f → List (Fin 2)) (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ),
          let r := infraredScale G.shell j
          let k := (jetF54SamplingKernel G).kernel G.shell j
          let V := nativeJetReconstructRow rgIntegerDisplacement
            (fun _ x z => k (x - rgIntegerDisplacement z)) U
          nativeJetMass T κ ρ s r dirs V ≤ (B : ℝ≥0∞)^4 * nativeJetMass T κ ρ s r dirs U := by
  obtain ⟨C, hC, κ₀, hκ₀, H⟩ := nativeUVC3_f54ScaledRow_bound
  let B := max 1 C.toNNReal
  refine ⟨B, κ₀, hκ₀, ?_⟩
  intro G j f m _ hf T κ ρ s _ hκ hκcap dirs U r k V
  have hk : Continuous k := (jetF54SamplingKernel G).continuous G.shell j
  refine nativeJetReconstructRow_trimMass_le_of_bound hf T κ ρ s r hκ dirs rgIntegerDisplacement
    _ (fun _ z => hk.measurable.comp (measurable_id.sub_const _)) B (le_max_left _ _) ?_ U
  intro i x
  exact (H G j κ hκ hκcap x).trans (by
    rw [← ENNReal.coe_toNNReal hC]
    exact_mod_cast le_max_right (1 : ℝ≥0) C.toNNReal)

/-- Correct the sampler by keeping the value at a chosen lattice site
exactly and using only on the difference from that site. The
correction preserves every plane wave on the same plateau. -/
@[expose] noncomputable def nativeJetSiteCorrectedSampler
    (G : AdaptedInfraredCutoffData) (j : ℕ)
    (chooseSite : (ℝ × ℝ) → ℤ × ℤ) (x : ℝ × ℝ) (z : ℤ × ℤ) : ℂ :=
  let k := (jetF54SamplingKernel G).kernel G.shell j
  (if z = chooseSite x then 1 else 0) +
    (k (x - rgIntegerDisplacement z) -
      k (rgIntegerDisplacement (chooseSite x) - rgIntegerDisplacement z))

/-- The exact signed phase identity for the site-corrected sampler. -/
theorem hasSum_nativeJetSiteCorrectedSampler_planeWave
    (G : AdaptedInfraredCutoffData) (j : ℕ) (chooseSite : (ℝ × ℝ) → ℤ × ℤ)
    (x q : ℝ × ℝ) (hq : ‖q‖ ≤ jetEnlargedSamplingRadius G j) :
    HasSum (fun z => nativeJetSiteCorrectedSampler G j chooseSite x z *
      o4WardSamplingPhase q (rgIntegerDisplacement z)) (o4WardSamplingPhase q x) := by
  classical
  let k := (jetF54SamplingKernel G).kernel G.shell j
  let v := chooseSite x
  let e (z : ℤ × ℤ) := o4WardSamplingPhase q (rgIntegerDisplacement z)
  have hc : HasSum (fun z : ℤ × ℤ => if z = v then e v else 0) (e v) :=
    hasSum_ite_eq _ _
  have hd := (o4Ward_f54Sampling_planeWave G j x q hq).sub
    (o4Ward_f54Sampling_planeWave G j (rgIntegerDisplacement v) q hq)
  convert hc.add hd using 1
  · funext z
    change ((if z = v then 1 else 0) +
      (k (x - rgIntegerDisplacement z) - k (rgIntegerDisplacement v - rgIntegerDisplacement z))) * e z =
        (if z = v then e v else 0) +
          (k (x - rgIntegerDisplacement z) * e z -
            k (rgIntegerDisplacement v - rgIntegerDisplacement z) * e z)
    split_ifs with hz
    · subst z
      ring
    · ring
  · dsimp only [e]
    abel

/-- The corrected row costs one lattice edge and the absolute mass of
the sampling difference. This separates the quantitative smallness
needed for a connected step from exactness on the plateau. -/
theorem nativeJetSiteCorrectedSampler_weight_le_of_difference
    (G : AdaptedInfraredCutoffData) (j : ℕ) (chooseSite : (ℝ × ℝ) → ℤ × ℤ)
    (x : ℝ × ℝ) (r κ : ℝ) (D : ℝ≥0∞)
    (hdiff : let k := (jetF54SamplingKernel G).kernel G.shell j
      (∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
        (r • x) (r • rgIntegerDisplacement z)) *
          ‖k (x - rgIntegerDisplacement z) -
             k (rgIntegerDisplacement (chooseSite x) - rgIntegerDisplacement z)‖ₑ) ≤ D) :
    (∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
      (r • x) (r • rgIntegerDisplacement z)) *
        ‖nativeJetSiteCorrectedSampler G j chooseSite x z‖ₑ) ≤
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
        (r • x) (r • rgIntegerDisplacement (chooseSite x))) + D := by
  classical
  let k := (jetF54SamplingKernel G).kernel G.shell j
  let v := chooseSite x
  let W (z : ℤ × ℤ) :=
    ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) (r • rgIntegerDisplacement z))
  let d (z : ℤ × ℤ) := k (x - rgIntegerDisplacement z) -
    k (rgIntegerDisplacement v - rgIntegerDisplacement z)
  calc
    _ ≤ (∑' z : ℤ × ℤ, ((if z = v then W v else 0) + W z * ‖d z‖ₑ)) := by
      apply ENNReal.tsum_le_tsum
      intro z
      refine (mul_le_mul' le_rfl (enorm_add_le (if z = v then 1 else 0) (d z))).trans_eq ?_
      rw [mul_add]
      by_cases hz : z = v
      · subst z
        simp [W]
      · simp [hz, W]
    _ ≤ _ := by
      rw [ENNReal.tsum_add, tsum_ite_eq]
      exact add_le_add_right hdiff _

/-- The sampler has a uniform weighted row bound in the square
chart when its scaled position change has bounded norm. -/
theorem exists_nativeJetF54Row_chartWeight_bound :
    ∃ (B : ℝ≥0∞) (κ₀ : ℝ), B ≠ ⊤ ∧ 0 < κ₀ ∧
      ∀ (G : AdaptedInfraredCutoffData) (j : ℕ)
        (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) {A r : ℝ}, 1 ≤ A →
        (∀ x, ‖r • e x‖ ≤ A * ‖infraredScale G.shell j • x‖) →
        ∀ κ : ℝ, 0 ≤ κ → Real.sqrt A * κ ≤ κ₀ → ∀ x : ℝ × ℝ,
          let k := (jetF54SamplingKernel G).kernel G.shell j
          (∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
            (r • x) (r • e (rgIntegerDisplacement z))) *
              ‖k (e.symm x - rgIntegerDisplacement z)‖ₑ) ≤ ENNReal.ofReal (A^2)*B := by
  obtain ⟨B, hB, κ₀, hκ₀, H⟩ := nativeUVC3_f54ScaledRow_bound
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro G j e A r hA hScale κ hκ hκcap x k
  have hEdge (x y : ℝ × ℝ) :
      referenceUV_steinerEdgeWeight κ (r • e x) (r • e y) ≤
        A^2 * referenceUV_steinerEdgeWeight (Real.sqrt A * κ)
          (infraredScale G.shell j • x) (infraredScale G.shell j • y) := by
    let v := dist (infraredScale G.shell j • x) (infraredScale G.shell j • y)
    have hv : 0 ≤ v := dist_nonneg
    have hd : dist (r • e x) (r • e y) ≤ A * v := by
      rw [dist_eq_norm, ← smul_sub, ← map_sub]
      simpa only [v, dist_eq_norm, ← smul_sub] using hScale (x-y)
    unfold referenceUV_steinerEdgeWeight
    change _ ≤ A^2 * ((1+v)^2 * Real.exp (2 * (Real.sqrt A * κ) * Real.sqrt v))
    have hPoly := pow_le_pow_left₀ (show 0 ≤ 1 + dist (r • e x) (r • e y) by positivity)
      (show 1 + dist (r • e x) (r • e y) ≤ A*(1+v) by linarith) 2
    have hExp : Real.exp (2*κ*Real.sqrt (dist (r • e x) (r • e y))) ≤
        Real.exp (2*(Real.sqrt A*κ)*Real.sqrt v) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (show 0 ≤ 2*κ by positivity)
      rw [Real.sqrt_mul (zero_le_one.trans hA)] at h
      linarith only [h, show 2*κ*(Real.sqrt A*Real.sqrt v) =
        2*(Real.sqrt A*κ)*Real.sqrt v by ring]
    refine (mul_le_mul hPoly hExp (Real.exp_nonneg _) (by positivity)).trans_eq ?_
    ring
  let y := e.symm x
  change (∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
      (r • x) (r • e (rgIntegerDisplacement z))) *
        ‖k (e.symm x - rgIntegerDisplacement z)‖ₑ) ≤ _
  rw [← e.apply_symm_apply x]
  simp only [e.symm_apply_apply]
  calc
    _ ≤ ∑' z, ENNReal.ofReal (A^2) *
        (ENNReal.ofReal (referenceUV_steinerEdgeWeight (Real.sqrt A * κ)
          (infraredScale G.shell j • y) (infraredScale G.shell j • rgIntegerDisplacement z)) *
          ‖k (y - rgIntegerDisplacement z)‖ₑ) := by
      apply ENNReal.tsum_le_tsum
      intro z
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hEdge y _)) le_rfl
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (H G j _ (by positivity) hκcap y)

/-- A uniform bound on the scaled chart displacement transfers the
physical row estimate to the square comparison chart. The weight
on both sides of the resulting trim estimate is the same square weight. -/
theorem exists_nativeJetF54Row_chartTrimMass_bound :
    ∃ (B : ℝ≥0∞) (κ₀ : ℝ), B ≠ ⊤ ∧ 0 < κ₀ ∧
      ∀ (G : AdaptedInfraredCutoffData) (j : ℕ)
        (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) {A r : ℝ}, 1 ≤ A →
        (∀ x, ‖r • e x‖ ≤ A * ‖infraredScale G.shell j • x‖) →
        ∀ {f m : ℕ} [Nonempty (Fin f ⊕ Fin m)], f + m ≤ 4 →
        ∀ (T κ ρ s : ℝ) [Fact (0 < r*T)], 0 ≤ κ → Real.sqrt A * κ ≤ κ₀ →
        ∀ (dirs : Fin f → List (Fin 2)) (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ),
          let k := (jetF54SamplingKernel G).kernel G.shell j
          let V := nativeJetReconstructRow (e ∘ rgIntegerDisplacement)
            (fun _ x z => k (e.symm x - rgIntegerDisplacement z)) U
          nativeJetMass T κ ρ s r dirs V ≤
            (max 1 (ENNReal.ofReal (A^2)*B))^4 * nativeJetMass T κ ρ s r dirs U := by
  obtain ⟨B, κ₀, hB, hκ₀, H⟩ := exists_nativeJetF54Row_chartWeight_bound
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro G j e A r hA hScale f m _ hf T κ ρ s _ hκ hκcap dirs U k V
  let C := max 1 (ENNReal.ofReal (A^2)*B)
  have hC : C ≠ ⊤ := (max_lt_iff.mpr
    ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB.lt_top⟩).ne
  have hC₁ : 1 ≤ C.toNNReal := by
    exact_mod_cast (show (1 : ℝ≥0∞) ≤ (C.toNNReal : ℝ≥0∞) by
      rw [ENNReal.coe_toNNReal hC]; exact le_max_left _ _)
  have hk : Continuous k := (jetF54SamplingKernel G).continuous G.shell j
  have hMass := nativeJetReconstructRow_trimMass_le_of_bound hf T κ ρ s r hκ dirs
    (e ∘ rgIntegerDisplacement) (fun _ x z => k (e.symm x - rgIntegerDisplacement z))
    (fun _ z => hk.measurable.comp (e.symm.continuous.measurable.sub_const _)) C.toNNReal hC₁
  refine (hMass (fun _ x => ?_) U).trans_eq ?_
  · rw [ENNReal.coe_toNNReal hC]
    exact (H G j e hA hScale κ hκ hκcap x).trans (le_max_right _ _)
  · rw [ENNReal.coe_toNNReal hC]

/-- Product tests reconstructed on each individual occurrence are exact
on the signed measure carried by the original lattice addresses. -/
theorem nativeJetReconstructRow_pair_of_productTests {I : Type*} [Fintype I]
    (site : ℤ × ℤ → ℝ × ℝ) (P : I → (ℝ × ℝ) → ℤ × ℤ → ℂ)
    (hP : ∀ i z, Measurable (fun x => P i x z)) (B : I → ℝ≥0)
    (hrow : ∀ i x, (∑' z, ‖P i x z‖ₑ) ≤ B i)
    (F : I → (ℝ × ℝ) → ℂ) (hF : ∀ i, Measurable (F i))
    (hNorm : ∀ i x, ‖F i x‖ = 1)
    (hTest : ∀ i x, HasSum (fun z => P i x z * F i (site z)) (F i x))
    (U : VectorMeasure (I → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    (∫ᵛ x, (∏ i, F i (x i)) ∂[ContinuousLinearMap.mul ℝ ℂ; nativeJetReconstructRow site P U]) =
      ∫ᵛ x, (∏ i, F i (x i)) ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  classical
  apply nativeJetReconstructRow_pair_of_test site P hP B hrow U
    (fun x => ∏ i, F i (x i))
    (Finset.measurable_prod _ fun i _ => (hF i).comp (measurable_pi_apply i)) 1
  · intro x
    rw [← ofReal_norm, norm_prod]
    simp only [hNorm, Finset.prod_const_one, ENNReal.ofReal_one, ENNReal.coe_one, le_refl]
  · intro x
    let A (i : I) (z : ℤ × ℤ) := P i (x i) z * F i (site z)
    have hnorm (i : I) : Summable fun z => ‖A i z‖ := by
      apply Summable.of_enorm
      simpa only [A, norm_mul, hNorm, mul_one, ← ofReal_norm,
        Real.norm_of_nonneg (norm_nonneg _)] using
        ne_top_of_le_ne_top ENNReal.coe_ne_top (hrow i (x i))
    let e := Fintype.equivFin I
    have h := (hasSum_productRows (fun i => A (e.symm i))
      (fun i => F (e.symm i) (x (e.symm i)))
      (fun i => hnorm (e.symm i)) (fun i => hTest (e.symm i) (x (e.symm i)))).2
    rw [← (Equiv.piCongrLeft' (fun _ : Fin (Fintype.card I) => ℤ × ℤ) e.symm).hasSum_iff]
    convert h using 1
    · funext z
      simp only [Function.comp_apply, ← Finset.prod_mul_distrib]
      rw [← e.symm.prod_comp]
      apply Finset.prod_congr rfl
      intro i _
      simp [A, Equiv.piCongrLeft', mul_comm]
    · exact (e.symm.prod_comp (fun i => F i (x i))).symm

end TiltedIsing.Impl.Reference.Packet7R1
