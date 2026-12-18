-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusLatticeCoefficient
public import TiltedIsing.Impl.RG.ReferenceUVTorusStretchSteiner
public import TiltedIsing.Impl.RG.ReferenceUVTorusEndpointLimit
public import TiltedIsing.Impl.RG.ReferenceUVTorusHigherSourceAnalytic
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum
import Mathlib.Tactic

/-! # The source-free reference endpoint in lattice units

The adapted-unit endpoint of the reference bounds (side `L ≥ 1`,
scale `0`) is transported to lattice units (side `λ L`, `λ = 2^t`,
reference scale `-t`) by `referenceUV_torusCoefficient_lattice`: the
limiting coefficients are `λ^{f/2-2}` times the pushforwards under
`y ↦ λ y`, and the Steiner weight at exponent `κ/√λ` on the stretched
torus costs `λ²` against the weight at `κ` (`referenceUV_torusSteinerWeight_stretch_le`).
Hence a fermion leg costs `√λ` more, and nothing else changes.
-/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

/-- The reference potential in lattice units: `λ^{-2} v(·/λ)` on the torus of side
`λ L`, `λ = 2^t`. -/
@[expose] noncomputable def referenceUV_latticePotential (L : ℝ) (hL : 0 < L) (t : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) : ReferenceUVSquareTorus ((2 : ℝ) ^ t * L) → ℂ :=
  referenceUV_dilatedPotential L hL (t : ℤ) v

private theorem vmap_sub' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : VectorMeasure X ℂ) (f : X → Y) : (μ - ν).map f = μ.map f - ν.map f :=
  map_sub (VectorMeasure.mapGm (M := ℂ) f) μ ν

/-- Weighted variation of a scaled stretched measure. -/
theorem referenceTorus_stretch_weighted_le {f : ℕ} [NeZero f]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (t : ℕ) [Fact (0 < (2 : ℝ) ^ t * L)]
    (κ : ℝ) (hκ : 0 ≤ κ) (c : ℝ) (hc : 0 ≤ c) (X : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    (∫⁻ x, referenceUV_torusSteinerWeight ((2 : ℝ) ^ t * L) (κ / Real.sqrt ((2 : ℝ) ^ t)) x
        ∂((c : ℂ) • X.map (fun y => (2 : ℝ) ^ t • y)).variation) ≤
      ENNReal.ofReal (c * ((2 : ℝ) ^ t) ^ 2) *
        ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂X.variation := by
  haveI : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl 0⟩
  have hs : 0 < Real.sqrt ((2 : ℝ) ^ t) := Real.sqrt_pos.mpr (by positivity)
  have hE : Measurable (fun y : (Fin f ⊕ Fin 0) → ℝ × ℝ => (2 : ℝ) ^ t • y) :=
    measurable_const_smul _
  have hw := referenceUV_torusSteinerWeight_measurable (I := Fin f ⊕ Fin 0)
    ((2 : ℝ) ^ t * L) (κ / Real.sqrt ((2 : ℝ) ^ t))
  rw [VectorMeasure.variation_smul, lintegral_smul_measure]
  have hn : ((‖(c : ℂ)‖₊ : NNReal) : ℝ≥0∞) = ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc]
  rw [ENNReal.smul_def, smul_eq_mul, hn, ENNReal.ofReal_mul hc, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  calc _ ≤ ∫⁻ x, referenceUV_torusSteinerWeight ((2 : ℝ) ^ t * L) (κ / Real.sqrt ((2 : ℝ) ^ t)) x
        ∂(X.variation.map fun y => (2 : ℝ) ^ t • y) :=
        lintegral_mono' VectorMeasure.variation_map_le le_rfl
    _ = ∫⁻ y, referenceUV_torusSteinerWeight ((2 : ℝ) ^ t * L) (κ / Real.sqrt ((2 : ℝ) ^ t))
        ((2 : ℝ) ^ t • y) ∂X.variation := lintegral_map hw hE
    _ ≤ ∫⁻ y, ENNReal.ofReal (((2 : ℝ) ^ t) ^ 2) * referenceUV_torusSteinerWeight L κ y
        ∂X.variation := by
      apply lintegral_mono
      intro y
      have H := referenceUV_torusSteinerWeight_stretch_le L hL t (κ / Real.sqrt ((2 : ℝ) ^ t))
        (div_nonneg hκ hs.le) y
      rwa [mul_div_cancel₀ κ hs.ne'] at H
    _ = _ := lintegral_const_mul _ (referenceUV_torusSteinerWeight_measurable L κ)

/-- `λ^{f/2-2} λ² = √λ^f` for even `f`. -/
theorem referenceUV_latticeFactor_mul_sq {f : ℕ} (hf : Even f) (t : ℕ) :
    referenceUV_latticeFactor t f * ((2 : ℝ) ^ t) ^ 2 = Real.sqrt ((2 : ℝ) ^ t) ^ f := by
  obtain ⟨m, rfl⟩ := hf
  unfold referenceUV_latticeFactor
  have hm : (m + m) / 2 = m := by omega
  rw [hm, ← two_mul, pow_mul, Real.sq_sqrt (by positivity)]
  field_simp

/-- **The lattice-unit source-free endpoint.** Under the reference-bound
hypotheses in adapted units (side `L`, scale `0`), the lattice-unit reference
coefficients (side `λ L`, `λ = 2^t`, reference scale `-t`) have limiting
measures with the Steiner bound at exponent `κ/√λ`, at the price `√λ` per
fermion leg: the summed weighted variation is at most `A τ (1-τ)⁻¹ (1-b)⁻¹`
with `b = 4 a √λ ε`, the same `A`, `τ` as in adapted units. -/
theorem referenceTorus_latticeEndpoint_evaluate
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (t : ℕ) [Fact (0 < (2 : ℝ) ^ t * L)]
    (hL' : 0 < (2 : ℝ) ^ t * L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (Bv : ℝ) (hBv : ∀ z, ‖v z‖ ≤ Bv)
    (κ ε ρ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hAbs : ∀ N : ℕ, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ 0)
      (referenceUV_torusSteinerInputMass L hL v N 0 N κ (referenceUV_fermionFugacity ε 0)) ≤ B)
    (hΔ : ∀ N : ℕ,
      referenceUV_torusNormalizedCutoffDifference L hL (N+1) 0 (N+1) N v κ ε ρ γ ≤
        2*B*(3/4 : ℝ≥0∞)^N)
    (g : ℂ) (a : ℝ≥0∞) (hg : ‖g‖ₑ*γ⁻¹ < 1)
    (ha : 4*(a*ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ t)))*ENNReal.ofReal ε < 1) :
    let κL := κ / Real.sqrt ((2 : ℝ) ^ t)
    let sq := ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ t))
    ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
        let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
        let W := referenceUV_torusCoefficient (r := r+1) ((2 : ℝ) ^ t * L) hL'
          (referenceUV_latticePotential L hL t v) (Fin.elim0 : Fin 0 → Bool) α N (-(t : ℤ)) N j
        (∫⁻ x, referenceUV_torusSteinerWeight ((2 : ℝ) ^ t * L) κL x ∂(μ f α r-W).variation) ≤
          sq^f*((2*B*((ENNReal.ofReal ε)^f*(γ⁻¹)^(r+1)))*(3/4 : ℝ≥0∞)^N*
            (1-3/4 : ℝ≥0∞)⁻¹)) ∧
      (∀ (n : ℕ) (α : Fin (n + 2) → Bool × Bool) (r : ℕ), Even (n + 2) →
        ∀ᵐ x ∂(μ (n + 2) α r).variation, x (Sum.inl 0) = 0) ∧
      ∃ hs : ∀ (f : ℕ) (α : Fin f → Bool × Bool),
          (∑' r, (g^(r+1) • μ f α r).variation univ) ≠ ⊤,
        let A := B+2*B*(1-3/4 : ℝ≥0∞)⁻¹
        let τ := ‖g‖ₑ*γ⁻¹
        let b := 4*(a*sq)*ENNReal.ofReal ε
        (∑' f, a^f*∑ α : Fin f → Bool × Bool,
          ∫⁻ x, referenceUV_torusSteinerWeight ((2 : ℝ) ^ t * L) κL x
          ∂(referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hs f α)).variation) ≤
            A*τ*(1-τ)⁻¹*(1-b)⁻¹ := by
  classical
  intro κL sq
  let A := B+2*B*(1-3/4 : ℝ≥0∞)⁻¹
  let τ := ‖g‖ₑ*γ⁻¹
  let e := ENNReal.ofReal ε
  let u (f r : ℕ) := e^f*(γ⁻¹)^(r+1)
  let w (f : ℕ) := referenceUV_torusSteinerWeight (I := Fin f ⊕ Fin 0) ((2 : ℝ) ^ t * L) κL
  let E (f : ℕ) := fun y : (Fin f ⊕ Fin 0) → ℝ × ℝ => (2 : ℝ) ^ t • y
  have hτ : τ ≠ ⊤ := ne_top_of_lt (hg.trans_le le_top)
  have hgap : (3/4 : ℝ≥0∞) < 1 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  have hAt : A ≠ ⊤ := by
    have hi : (1-3/4 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [ne_of_gt (tsub_pos_iff_lt.mpr hgap)]
    exact ENNReal.add_ne_top.mpr ⟨hBt, ENNReal.mul_ne_top (by finiteness) hi⟩
  let χ : Fin 0 → Bool := Fin.elim0
  have hInv (f r : ℕ) : (γ^(r+1)*(ENNReal.ofReal ρ)^0*(ENNReal.ofReal ε⁻¹)^f)⁻¹ = u f r := by
    have he : (ENNReal.ofReal ε⁻¹)⁻¹ = e := by
      have hs : ENNReal.ofReal ε⁻¹ = e⁻¹ := ENNReal.ofReal_inv_of_pos hε
      rw [hs, inv_inv]
    simp only [pow_zero, mul_one]
    rw [ENNReal.mul_inv (Or.inl (pow_ne_zero _ hγ)) (Or.inl (ENNReal.pow_ne_top hγt)),
      ENNReal.inv_pow, ENNReal.inv_pow, he]
    ac_rfl
  have hsq (f : ℕ) (hf : Even f) : ENNReal.ofReal (referenceUV_latticeFactor t f *
      ((2 : ℝ) ^ t) ^ 2) = sq^f := by
    rw [referenceUV_latticeFactor_mul_sq hf, ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  have hμ (f : ℕ) (α : Fin f → Bool × Bool) (r : ℕ) :
      ∃ μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∫⁻ x, w f x ∂μ.variation) ≤ sq^f*(A*u f r) ∧
        (¬ (2 ≤ f ∧ Even f) → μ = 0) ∧
        (∀ (hf : 2 ≤ f ∧ Even f) (N : ℕ),
          let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
          let W := referenceUV_torusCoefficient (r := r+1) ((2 : ℝ) ^ t * L) hL'
            (referenceUV_latticePotential L hL t v) χ α N (-(t : ℤ)) N j
          (∫⁻ x, w f x ∂(μ-W).variation) ≤
            sq^f*((2*B*u f r)*(3/4 : ℝ≥0∞)^N*(1-3/4 : ℝ≥0∞)⁻¹)) ∧
        ∀ i : Fin f, i.val = 0 → ∀ᵐ x ∂μ.variation, x (Sum.inl i) = 0 := by
    by_cases hf : 2 ≤ f ∧ Even f
    · haveI : NeZero f := ⟨by omega⟩
      have H := referenceUV_torusEndpointCoefficient_limit hf L hL v κ ε ρ hκ hε hρ γ B hγ hγt
        hBt hAbs hΔ (r+1) χ α
      dsimp only at H
      rw [hInv] at H
      obtain ⟨μ₀, hμ₀, hStep⟩ := H
      let c := referenceUV_latticeFactor t f
      have hc := (referenceUV_latticeFactor_pos t f).le
      refine ⟨(c : ℂ) • μ₀.map (E f), ?_, fun h => (h hf).elim, fun _ N => ?_, ?_⟩
      · refine (referenceTorus_stretch_weighted_le L hL t κ hκ c hc μ₀).trans ?_
        rw [hsq f hf.2]
        exact mul_le_mul' le_rfl hμ₀
      · intro j W
        have hW : W = (c : ℂ) • (referenceUV_torusCoefficient (r := r+1) L hL v χ α N 0 N j).map
            (E f) :=
          referenceUV_torusCoefficient_lattice (by omega) hf.2 L hL t hL' v hv Bv hBv α N j
        rw [hW, ← smul_sub, ← vmap_sub']
        refine (referenceTorus_stretch_weighted_le L hL t κ hκ c hc _).trans ?_
        rw [hsq f hf.2]
        exact mul_le_mul' le_rfl (hStep N)
      · intro i hi
        obtain ⟨n, rfl⟩ : ∃ n, f = n + 2 := ⟨f - 2, by omega⟩
        have hγi : γ⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hγ
        have hi34 : (1-3/4 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
          ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_iff_lt.mpr hgap))
        have hp0 := referenceTorus_uvLimit_pinned L hL v hv κ hκ
          ((2*B*u (n+2) r)*(1-3/4 : ℝ≥0∞)⁻¹) (3/4) (by unfold u e; finiteness) hgap n α r μ₀
          (fun N => (hStep N).trans_eq (by ring))
        have hi0 : i = 0 := Fin.ext hi
        subst hi0
        have hE : Measurable (E (n + 2)) := measurable_const_smul _
        have h1 : ∀ᵐ x ∂(μ₀.variation.map (E (n + 2))), x (Sum.inl 0) = 0 := by
          rw [ae_map_iff hE.aemeasurable
            (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)]
          filter_upwards [hp0] with x hx
          simp [E, hx]
        rw [VectorMeasure.variation_smul]
        exact Measure.ae_smul_measure (ae_mono VectorMeasure.variation_map_le h1) _
    · exact ⟨0, by simp, fun _ => rfl, fun h => (hf h).elim, fun _ _ => by simp⟩
  choose μ hμ hzero hlimit hpin using hμ
  refine ⟨μ, (fun f hf α r N => hlimit f α r hf N),
    (fun n α r _ => hpin (n + 2) α r 0 rfl), ?_⟩
  have hSum (f : ℕ) (α : Fin f → Bool × Bool) :
      ∃ hs : (∑' r, (g^(r+1) • μ f α r).variation univ) ≠ ⊤,
        (∫⁻ x, w f x ∂(referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) hs).variation) ≤
          A*((sq*e)^f)*τ*(1-τ)⁻¹ := by
    let C (r : ℕ) := A*((sq*e)^f)*τ^(r+1)
    have hC : (∑' r, C r) = A*((sq*e)^f)*τ*(1-τ)⁻¹ := by
      rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro r
      unfold C
      rw [pow_succ']
      ac_rfl
    have hCf : (∑' r, C r) ≠ ⊤ := by
      rw [hC, ← ENNReal.tsum_geometric]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hAt
        (by unfold e sq; finiteness)) hτ) (tsum_geometric_lt_top.mpr hg).ne
    have H (r : ℕ) : (∫⁻ x, w f x ∂(g^(r+1) • μ f α r).variation) ≤ C r := by
      rw [VectorMeasure.variation_smul, lintegral_smul_measure]
      change ‖g^(r+1)‖ₑ*(∫⁻ x, w f x ∂(μ f α r).variation) ≤ C r
      refine (mul_le_mul' le_rfl (hμ f α r)).trans_eq ?_
      unfold C u τ
      simp only [enorm_pow, mul_pow]
      ring
    by_cases hf : Nonempty (Fin f ⊕ Fin 0)
    · letI := hf
      obtain ⟨hs, h⟩ := referenceUV_weightedCoefficient_series (fun r => g^(r+1) • μ f α r) (w f)
        (referenceUV_torusSteinerWeight_one_le ((2 : ℝ) ^ t * L) κL
          (div_nonneg hκ (Real.sqrt_nonneg _))) C hCf H
      exact ⟨hs, h.trans_eq hC⟩
    · have h0 (r : ℕ) : μ f α r = 0 := by
        refine hzero f α r (fun h => hf ?_)
        exact ⟨.inl ⟨0, by omega⟩⟩
      have hs : (∑' r, (g^(r+1) • μ f α r).variation univ) ≠ ⊤ := by simp [h0]
      refine ⟨hs, ?_⟩
      have hz : referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) hs = 0 := by
        ext s hS
        simp [referenceUV_sumCoefficients, h0]
      simp [hz]
  choose hs hS using hSum
  refine ⟨hs, ?_⟩
  let b := 4*(a*sq)*e
  calc
    _ ≤ ∑' f, a^f*∑ _α : Fin f → Bool × Bool, A*(sq*e)^f*τ*(1-τ)⁻¹ :=
      ENNReal.tsum_le_tsum fun f => mul_le_mul' le_rfl (Finset.sum_le_sum fun α _ => hS f α)
    _ = ∑' f, (A*τ*(1-τ)⁻¹)*b^f := by
      apply tsum_congr
      intro f
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool, Nat.reduceMul, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      unfold b
      simp only [mul_pow]
      ring
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

end TiltedIsing.Impl.RG
