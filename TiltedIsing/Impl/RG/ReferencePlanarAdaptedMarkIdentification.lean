-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedOrderNormalization
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedGaussianMultiplier
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusMarkKernelSymmetry
public import TiltedIsing.Impl.RG.ReferencePlanarWidthEndpointUniform
public import TiltedIsing.Impl.RG.ReferencePlanarWidthCommonCoefficients

/-! # Adapted reference coefficient identification

The marks have width `s / √Δ` in the unit frame. The finite-band
ordered coefficient below is the pushforward of the physical selected measures;
the factorial normalization is the same as in the width family. This is an
intermediate identification, which does not by itself identify the UV mark.
-/

public section
open MeasureTheory
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Classical

/-- Finite-band ordered physical coefficient transported to the unit frame. -/
@[expose] noncomputable def referencePlanar_adaptedOrderedCoefficient {r q f : ℕ}
    (s Δ : ℝ) (h : ℤ) (n : ℕ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin q) (D : AdaptedInfraredCutoffData) (c : Bool → ℂ) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹) •
    ∑ t ∈ Finset.univ.filter (fun t : {t // t ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bareRetainedWord χ t = α),
      ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite t j)).withDensityᵥ
        (fun x => referencePlanar_barePotential
          (fun z => referencePlanar_widthPotential (s / Real.sqrt Δ) (D.A (s⁻¹ • z))) x *
          (referencePlanar_bareSelection χ t j).bandLogDensity
            (fun ω z => c ω * referencePlanar_spatialBand h n ω (D.A (s⁻¹ • z))) x)).map
        (fun x => referenceUV_reanchor j
          (fun i => D.A (s⁻¹ • x (referenceUV_bareOutputSite t i))))

/-- The fixed-order physical coefficient has the explicit chiral and pinned
Jacobian factors. -/
theorem referencePlanar_adaptedOrderedCoefficient_eq {r q f : ℕ}
    [Nonempty (Fin (r+q))] (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin q) (D : AdaptedInfraredCutoffData) (c : Bool → ℂ)
    (hc : ∀ ω, c ω ≠ 0) :
    referencePlanar_adaptedOrderedCoefficient (r := r) s Δ h n χ α j D c =
      ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*r+q-1)) •
      ((((c false * c true)^r * ∏ i, c (χ i)) /
        (∏ i, if (α i).2 then c (α i).1 else 1)) •
      referencePlanar_widthOrderedCoefficient (r := r) (s / Real.sqrt Δ) χ α h n j) := by
  unfold referencePlanar_adaptedOrderedCoefficient referencePlanar_widthOrderedCoefficient
  rw [referencePlanar_physicalWidth_orderedSum_by_order s Δ hs hΔ M h n hh hM χ α j D c hc]
  rw [smul_comm (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹)
    (((c false * c true)^r * ∏ i, c (χ i)) /
      (∏ i, if (α i).2 then c (α i).1 else 1)),
    smul_comm (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹)
      ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*r+q-1)),
    smul_comm (((c false * c true)^r * ∏ i, c (χ i)) /
      (∏ i, if (α i).2 then c (α i).1 else 1))
      ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*r+q-1))]

/-- The alternating and source-symmetric transported finite-band coefficient. -/
@[expose] noncomputable def referencePlanar_adaptedCoefficient {r q f : ℕ}
    (s Δ : ℝ) (h : ℤ) (n : ℕ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin q) (D : AdaptedInfraredCutoffData) (c : Bool → ℂ) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeCoefficient
    (fun χ' α' j' => referencePlanar_adaptedOrderedCoefficient (r := r)
      s Δ h n χ' α' j' D c) χ α j

/-- The fixed-band identification survives the fermion and source projections;
the word-dependent factors are retained inside the projection. -/
theorem referencePlanar_adaptedCoefficient_eq {r q f : ℕ}
    [Nonempty (Fin (r+q))] (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin q) (D : AdaptedInfraredCutoffData) (c : Bool → ℂ)
    (hc : ∀ ω, c ω ≠ 0) :
    referencePlanar_adaptedCoefficient (r := r) s Δ h n χ α j D c =
      referenceUV_symmetrizeCoefficient
        (fun χ' α' j' =>
          ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*r+q-1)) •
          ((((c false * c true)^r * ∏ i, c (χ' i)) /
            (∏ i, if (α' i).2 then c (α' i).1 else 1)) •
          referencePlanar_widthOrderedCoefficient (r := r) (s / Real.sqrt Δ) χ' α' h n j'))
        χ α j := by
  unfold referencePlanar_adaptedCoefficient
  congr 1
  funext χ' α' j'
  exact referencePlanar_adaptedOrderedCoefficient_eq s Δ hs hΔ M h n hh hM χ' α' j' D c hc

/-- At source order zero, the pinned Jacobian and chiral factors give the
explicit coupling rescaling `g ↦ g * J² * cm * cp`. The remaining prefactor
is independent of the coupling order; retained-leg factors are handled
separately by the projection. -/
theorem referencePlanar_adaptedCoupling_order_factor (J cm cp g : ℂ) (n : ℕ) :
    g ^ (n+1) * J ^ (2*(n+1)-1) * (cm * cp) ^ (n+1) =
      (J * g * (cm * cp)) * (g * J^2 * (cm * cp)) ^ n := by
  have he : 2*(n+1)-1 = 1+2*n := by omega
  rw [he]
  simp only [pow_add, pow_one, pow_mul, pow_succ, mul_pow]
  ring

/-- The retained chiral factor is unchanged by the two projections' label
permutations. -/
theorem referencePlanar_chiralFactor_perm {f q : ℕ} (r : ℕ)
    (c : Bool → ℂ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :
    ((c false * c true)^r * ∏ i, c ((χ ∘ t.symm) i)) /
        (∏ i, if ((α ∘ p.symm) i).2 then c ((α ∘ p.symm) i).1 else 1) =
      ((c false * c true)^r * ∏ i, c (χ i)) /
        (∏ i, if (α i).2 then c (α i).1 else 1) := by
  have ht := Equiv.prod_comp t.symm (fun i => c (χ i))
  have hp := Equiv.prod_comp p.symm (fun i => if (α i).2 then c (α i).1 else 1)
  simpa only [Function.comp_def] using congrArg₂ (fun x y : ℂ =>
    ((c false * c true)^r * x) / y) ht hp

/-- The finite-band projection has a single retained-label chiral factor in
every permutation term. -/
theorem referencePlanar_adaptedCoefficient_fixedChiral {r q f : ℕ}
    [Nonempty (Fin (r+q))] (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin q) (D : AdaptedInfraredCutoffData) (c : Bool → ℂ)
    (hc : ∀ ω, c ω ≠ 0) :
    referencePlanar_adaptedCoefficient (r := r) s Δ h n χ α j D c =
      referenceUV_symmetrizeCoefficient
        (fun χ' α' j' =>
          ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*r+q-1)) •
          ((((c false * c true)^r * ∏ i, c (χ i)) /
            (∏ i, if (α i).2 then c (α i).1 else 1)) •
          referencePlanar_widthOrderedCoefficient (r := r) (s / Real.sqrt Δ) χ' α' h n j'))
        χ α j := by
  rw [referencePlanar_adaptedCoefficient_eq s Δ hs hΔ M h n hh hM χ α j D c hc]
  unfold referenceUV_symmetrizeCoefficient
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro t ht
  dsimp only
  rw [referencePlanar_chiralFactor_perm]

/-- The finite-band symmetrized coefficient transports with the explicit
Jacobian and retained chiral factors outside the projection. -/
theorem referencePlanar_adaptedCoefficient_transport {r q f : ℕ}
    [Nonempty (Fin (r+q))] (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin q) (D : AdaptedInfraredCutoffData) (c : Bool → ℂ)
    (hc : ∀ ω, c ω ≠ 0) :
    referencePlanar_adaptedCoefficient (r := r) s Δ h n χ α j D c =
      ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*r+q-1)) •
      ((((c false * c true)^r * ∏ i, c (χ i)) /
        (∏ i, if (α i).2 then c (α i).1 else 1)) •
      referencePlanar_widthCoefficient (r := r) (s / Real.sqrt Δ) χ α h n j) := by
  rw [referencePlanar_adaptedCoefficient_fixedChiral s Δ hs hΔ M h n hh hM χ α j D c hc]
  unfold referenceUV_symmetrizeCoefficient referencePlanar_widthCoefficient
  simp only [referenceUV_symmetrizeCoefficient, VectorMeasure.map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro t ht
  rw [smul_comm (p.sign : ℂ) ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*r+q-1)),
    smul_comm (((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹)
      ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*r+q-1)),
    smul_comm (p.sign : ℂ) (((c false * c true)^r * ∏ i, c (χ i)) /
      (∏ i, if (α i).2 then c (α i).1 else 1)),
    smul_comm (((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹)
      (((c false * c true)^r * ∏ i, c (χ i)) /
      (∏ i, if (α i).2 then c (α i).1 else 1))]

/-- Coupling rescaling commutes with an absolutely convergent series of
transported source-free coefficients. The fixed scalar `d` records retained
field factors; the rescaled coupling is `g * J² * cm * cp`. -/
theorem referencePlanar_adaptedCoupling_series {X : Type*} [MeasurableSpace X]
    (μ : ℕ → VectorMeasure X ℂ) (J cm cp g d : ℂ)
    (hphysical : (∑' n, (g^(n+1) • (J^(2*(n+1)-1) •
      ((cm*cp)^(n+1) • (d • μ n)))).variation Set.univ) ≠ ⊤)
    (hframe : (∑' n, ((g*J^2*(cm*cp))^n • μ n).variation Set.univ) ≠ ⊤) :
    referenceUV_sumCoefficients
      (fun n => g^(n+1) • (J^(2*(n+1)-1) • ((cm*cp)^(n+1) • (d • μ n))))
      hphysical =
    (J*g*(cm*cp)*d) • referenceUV_sumCoefficients
      (fun n => (g*J^2*(cm*cp))^n • μ n) hframe := by
  ext S hS
  simp only [referenceUV_sumCoefficients, smul_apply, smul_eq_mul]
  calc
    (∑' n, g^(n+1) * (J^(2*(n+1)-1) * ((cm*cp)^(n+1) * (d * μ n S)))) =
        ∑' n, (J*g*(cm*cp)*d) * ((g*J^2*(cm*cp))^n * μ n S) := by
          apply tsum_congr
          intro n
          have hf := referencePlanar_adaptedCoupling_order_factor J cm cp g n
          calc
            _ = (g^(n+1) * J^(2*(n+1)-1) * (cm*cp)^(n+1)) * (d * μ n S) := by ring
            _ = (J*g*(cm*cp) * (g*J^2*(cm*cp))^n) * (d * μ n S) := by rw [hf]
            _ = _ := by ring
    _ = (J*g*(cm*cp)*d) * ∑' n, ((g*J^2*(cm*cp))^n * μ n S) := tsum_mul_left

/-- The finite-band source-free coupling series is the series of the actual
adapted coefficients, with the explicit Jacobian and chiral factors. This
identification precedes the ultraviolet limit. -/
theorem referencePlanar_adaptedCoefficient_series {f : ℕ}
    (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (h : ℤ) (N : ℕ) (hh : 0 ≤ h)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0)
    (D : AdaptedInfraredCutoffData) (c : Bool → ℂ) (hc : ∀ ω, c ω ≠ 0)
    (g : ℂ)
    (hp : (∑' n, (g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
      s Δ h N Fin.elim0 α j D c).variation Set.univ) ≠ ⊤)
    (ht : (∑' n, (g^(n+1) •
      ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*(n+1)-1)) •
      (((c false * c true)^(n+1) /
        (∏ i, if (α i).2 then c (α i).1 else 1)) •
      referencePlanar_widthCoefficient (r := n+1) (s / Real.sqrt Δ)
        Fin.elim0 α h N j)).variation Set.univ) ≠ ⊤) :
    referenceUV_sumCoefficients
      (fun n => g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
        s Δ h N Fin.elim0 α j D c) hp =
    referenceUV_sumCoefficients
      (fun n => g^(n+1) •
        ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*(n+1)-1)) •
        (((c false * c true)^(n+1) /
          (∏ i, if (α i).2 then c (α i).1 else 1)) •
        referencePlanar_widthCoefficient (r := n+1) (s / Real.sqrt Δ)
          Fin.elim0 α h N j)) ht := by
  ext S hS
  simp only [referenceUV_sumCoefficients]
  apply tsum_congr
  intro n
  haveI : Nonempty (Fin (n+1+0)) := ⟨⟨0, by omega⟩⟩
  rw [referencePlanar_adaptedCoefficient_transport s Δ hs hΔ
    (h + (N : ℤ)).toNat h N hh (by omega) Fin.elim0 α j D c hc]
  simp

/-- The actual finite-band adapted series equals the unit-frame series at the
rescaled coupling, with the retained-field factor explicit. -/
theorem referencePlanar_adaptedCoefficient_rescaledSeries {f : ℕ}
    (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (h : ℤ) (N : ℕ) (hh : 0 ≤ h)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0)
    (D : AdaptedInfraredCutoffData) (c : Bool → ℂ) (hc : ∀ ω, c ω ≠ 0)
    (g : ℂ)
    (hp : (∑' n, (g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
      s Δ h N Fin.elim0 α j D c).variation Set.univ) ≠ ⊤)
    (ht : (∑' n, (g^(n+1) •
      ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*(n+1)-1)) •
      (((c false * c true)^(n+1) /
        (∏ i, if (α i).2 then c (α i).1 else 1)) •
      referencePlanar_widthCoefficient (r := n+1) (s / Real.sqrt Δ)
        Fin.elim0 α h N j)).variation Set.univ) ≠ ⊤)
    (hf : (∑' n, (((g * ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
      (c false * c true))^n) • referencePlanar_widthCoefficient (r := n+1)
      (s / Real.sqrt Δ) Fin.elim0 α h N j).variation Set.univ) ≠ ⊤) :
    referenceUV_sumCoefficients
      (fun n => g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
        s Δ h N Fin.elim0 α j D c) hp =
    (((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ) * g *
      (c false * c true) * (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹) •
      referenceUV_sumCoefficients
        (fun n => (g * ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
          (c false * c true))^n • referencePlanar_widthCoefficient (r := n+1)
            (s / Real.sqrt Δ) Fin.elim0 α h N j) hf := by
  rw [referencePlanar_adaptedCoefficient_series s Δ hs hΔ h N hh α j D c hc g hp ht]
  let J : ℂ := ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)
  let d : ℂ := (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹
  have heq : (fun n => g^(n+1) •
      ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*(n+1)-1)) •
      (((c false * c true)^(n+1) /
        (∏ i, if (α i).2 then c (α i).1 else 1)) •
      referencePlanar_widthCoefficient (r := n+1) (s / Real.sqrt Δ)
        Fin.elim0 α h N j)) =
      (fun n => g^(n+1) • (J^(2*(n+1)-1) •
        ((c false * c true)^(n+1) • (d •
          referencePlanar_widthCoefficient (r := n+1) (s / Real.sqrt Δ)
            Fin.elim0 α h N j)))) := by
    funext n
    simp only [J, d, div_eq_mul_inv, ← smul_assoc, Complex.real_smul]
    simp only [smul_eq_mul, Complex.ofReal_pow, mul_assoc]
  have ht' : (∑' n, (g^(n+1) • (J^(2*(n+1)-1) •
      ((c false * c true)^(n+1) • (d •
        referencePlanar_widthCoefficient (r := n+1) (s / Real.sqrt Δ)
          Fin.elim0 α h N j)))).variation Set.univ) ≠ ⊤ := by
    have H := congrArg (fun F => (∑' n, (F n).variation Set.univ) ≠ ⊤) heq
    exact H.mp ht
  have H := referencePlanar_adaptedCoupling_series
    (fun n => referencePlanar_widthCoefficient (r := n+1) (s / Real.sqrt Δ)
      Fin.elim0 α h N j) J (c false) (c true) g d ht' hf
  simpa only [← heq, J, d] using H

/-- A weighted cutoff estimate transports to the actual adapted coefficient.
This is the orderwise UV passage: the geometric rate is preserved, with the
explicit Jacobian and retained-field factors multiplying its constant. -/
theorem referencePlanar_adaptedCoefficient_endpointBound_of_frame
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (N : ℕ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin q) (D : AdaptedInfraredCutoffData)
    (c : Bool → ℂ) (hc : ∀ ω, c ω ≠ 0)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (weight : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℝ≥0∞) (B : ℝ≥0∞)
    (hB : (∫⁻ x, weight x ∂(μ - referencePlanar_widthCoefficient (r := r)
      (s / Real.sqrt Δ) χ α 0 N j).variation) ≤ B) :
    let J : ℝ := (s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*r+q-1)
    let z : ℂ := ((c false * c true)^r * ∏ i, c (χ i)) /
      (∏ i, if (α i).2 then c (α i).1 else 1)
    (∫⁻ x, weight x ∂(J • (z • μ) -
      referencePlanar_adaptedCoefficient (r := r) s Δ 0 N χ α j D c).variation) ≤
      ‖J‖ₑ * (‖z‖ₑ * B) := by
  intro J z
  rw [referencePlanar_adaptedCoefficient_transport s Δ hs hΔ N 0 N (by omega)
    (by omega) χ α j D c hc]
  change (∫⁻ x, weight x ∂(J • (z • μ) - J • (z •
    referencePlanar_widthCoefficient (r := r) (s / Real.sqrt Δ) χ α 0 N j)).variation) ≤ _
  rw [← smul_sub, ← smul_sub, VectorMeasure.variation_smul, lintegral_smul_measure,
    VectorMeasure.variation_smul, lintegral_smul_measure]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hB)

/-- The adapted finite-band coefficients have an orderwise UV endpoint at
positive even field degree. The endpoint is the transported fixed-width
endpoint, with width and Jacobian fixed before the cutoff is removed. -/
theorem referencePlanar_adaptedCoefficient_endpoint
    (s Δ ε : ℝ) (hs : 0 < s) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (D : AdaptedInfraredCutoffData) (c : Bool → ℂ) (hc : ∀ ω, c ω ≠ 0) :
    ∃ κ ρ γ : ℝ, ∃ B : ℝ≥0∞,
      0 < κ ∧ 0 < ρ ∧ 0 < γ ∧ B ≠ ⊤ ∧
      ∀ (f q : ℕ) (hf : 2 ≤ f ∧ Even f) (r : ℕ)
        [Nonempty (Fin (r+q))] (χ : Fin q → Bool) (α : Fin f → Bool × Bool),
      let j : Fin f ⊕ Fin q := finSumFinEquiv.symm ⟨0, by omega⟩
      let U := ((ENNReal.ofReal γ)^r * (ENNReal.ofReal ρ)^q *
        (ENNReal.ofReal ε⁻¹)^f)⁻¹
      let J : ℝ := (s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*r+q-1)
      let z : ℂ := ((c false * c true)^r * ∏ i, c (χ i)) /
        (∏ i, if (α i).2 then c (α i).1 else 1)
      ∃ μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ,
        ∀ N : ℕ, (∫⁻ x, referencePlanar_steinerWeight κ x ∂
          (μ - referencePlanar_adaptedCoefficient (r := r) s Δ 0 N χ α j D c).variation) ≤
          ‖J‖ₑ * (‖z‖ₑ * ((2 * B * U) * (3 / 4 : ℝ≥0∞)^N *
            (1 - 3 / 4 : ℝ≥0∞)⁻¹)) := by
  have hw : 0 < s / Real.sqrt Δ := div_pos hs (Real.sqrt_pos.2 hΔ)
  obtain ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, H⟩ :=
    referencePlanar_widthEndpointCoefficient_limit (s / Real.sqrt Δ) hw ε hε hsmall
  refine ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, ?_⟩
  intro f q hf r _ χ α j U J z
  obtain ⟨μ, _, hμ⟩ := H f q hf r χ α
  refine ⟨J • (z • μ), ?_⟩
  intro N
  exact referencePlanar_adaptedCoefficient_endpointBound_of_frame s Δ hs hΔ N χ α j D c hc μ
    (referencePlanar_steinerWeight κ) _ (hμ N)

/-- The transported source-free endpoint at order `n+1`.  The frame endpoint
is an input so this definition does not choose a different ultraviolet limit. -/
@[expose] noncomputable def referencePlanar_adaptedOrderEndpoint {X : Type*}
    [MeasurableSpace X] (μ : ℕ → VectorMeasure X ℂ) (J cm cp d : ℂ) (n : ℕ) :
    VectorMeasure X ℂ :=
  J^(2*(n+1)-1) • ((cm*cp)^(n+1) • (d • μ n))

/-- At the ultraviolet endpoint the order-dependent transport factors rescale
the coupling exactly as at finite cutoff. This algebraic identity leaves only
the analytic passage from finite-band series to endpoint series to prove. -/
theorem referencePlanar_adaptedEndpoint_rescaledSeries_of_summable
    {X : Type*} [MeasurableSpace X] (μ : ℕ → VectorMeasure X ℂ)
    (J cm cp g d : ℂ)
    (hp : (∑' n, (g^(n+1) •
      referencePlanar_adaptedOrderEndpoint μ J cm cp d n).variation Set.univ) ≠ ⊤)
    (hf : (∑' n, ((g*J^2*(cm*cp))^n • μ n).variation Set.univ) ≠ ⊤) :
    referenceUV_sumCoefficients
      (fun n => g^(n+1) • referencePlanar_adaptedOrderEndpoint μ J cm cp d n) hp =
    (J*g*(cm*cp)*d) • referenceUV_sumCoefficients
      (fun n => (g*J^2*(cm*cp))^n • μ n) hf := by
  exact referencePlanar_adaptedCoupling_series μ J cm cp g d hp hf

/-- An existing width-endpoint certificate transports term by term to the
adapted finite-band coefficients. Thus the same chosen endpoint family can be
used in the later coupling-series and sampling arguments. -/
theorem referencePlanar_adaptedOrderEndpoint_bound_of_width
    (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (D : AdaptedInfraredCutoffData) (c : Bool → ℂ) (hc : ∀ ω, c ω ≠ 0)
    (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool)
    (μ : ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (κ : ℝ) (B : ℕ → ℕ → ℝ≥0∞)
    (hμ : ∀ r N, (∫⁻ x, referencePlanar_steinerWeight κ x ∂
      (μ r - referencePlanar_widthCoefficient (r := r+1) (s / Real.sqrt Δ)
        Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation) ≤ B r N) :
    ∀ r N, let J : ℝ := s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|
      let z : ℂ := (c false * c true)^(r+1) /
        (∏ i, if (α i).2 then c (α i).1 else 1)
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂
        (J^(2*(r+1)-1) • (z • μ r) -
          referencePlanar_adaptedCoefficient (r := r+1) s Δ 0 N
            Fin.elim0 α (Sum.inl ⟨0, by omega⟩) D c).variation) ≤
        ‖J^(2*(r+1)-1)‖ₑ * (‖z‖ₑ * B r N) := by
  intro r N J z
  haveI : Nonempty (Fin (r+1+0)) := ⟨⟨0, by omega⟩⟩
  have H := referencePlanar_adaptedCoefficient_endpointBound_of_frame s Δ hs hΔ N
    Fin.elim0 α (Sum.inl ⟨0, by omega⟩) D c hc (μ r)
    (referencePlanar_steinerWeight κ) (B r N) (hμ r N)
  simpa [J, z] using H

/-- A single width-endpoint family, chosen before the coupling, transports to
all adapted source-free finite-band coefficients with their explicit factors. -/
theorem referencePlanar_adapted_commonOrderEndpoints
    (s Δ ε : ℝ) (hs : 0 < s) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (D : AdaptedInfraredCutoffData) (c : Bool → ℂ) (hc : ∀ ω, c ω ≠ 0) :
    ∃ κ ρ γ : ℝ, ∃ B : ℝ≥0∞,
      0 < κ ∧ 0 < ρ ∧ 0 < γ ∧ B ≠ ⊤ ∧
      ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
        let J : ℝ := s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|
        let z : ℂ := (c false * c true)^(r+1) /
          (∏ i, if (α i).2 then c (α i).1 else 1)
        let U := ((ENNReal.ofReal γ)^(r+1) * (ENNReal.ofReal ρ)^0 *
          (ENNReal.ofReal ε⁻¹)^f)⁻¹
        (∫⁻ x, referencePlanar_steinerWeight κ x ∂
          (J^(2*(r+1)-1) • (z • μ f α r) -
            referencePlanar_adaptedCoefficient (r := r+1) s Δ 0 N
              Fin.elim0 α (Sum.inl ⟨0, by omega⟩) D c).variation) ≤
          ‖J^(2*(r+1)-1)‖ₑ * (‖z‖ₑ *
            ((2 * B * U) * (3 / 4 : ℝ≥0∞)^N * (1 - 3 / 4 : ℝ≥0∞)⁻¹)) := by
  obtain ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, μ, hμ⟩ :=
    referencePlanar_width_commonCoefficients (s / Real.sqrt Δ) ε
      (div_pos hs (Real.sqrt_pos.2 hΔ)) hε hsmall
  refine ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, μ, ?_⟩
  intro f hf α r N J z U
  apply referencePlanar_adaptedOrderEndpoint_bound_of_width s Δ hs hΔ D c hc f hf α
    (μ f α) κ (fun r N => (2 * B * (((ENNReal.ofReal γ)^(r+1) *
      (ENNReal.ofReal ρ)^0 * (ENNReal.ofReal ε⁻¹)^f)⁻¹)) *
      (3 / 4 : ℝ≥0∞)^N * (1 - 3 / 4 : ℝ≥0∞)⁻¹) ?_ r N
  intro r N
  have H := hμ f hf α r N
  have hj : (finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (f + 0)) : Fin f ⊕ Fin 0) =
      Sum.inl ⟨0, by omega⟩ := finSumFinEquiv_symm_apply_castAdd ⟨0, by omega⟩
  simpa only [hj] using H

/-- If the finite-band series and the width-family series have the stated
pointwise ultraviolet limits, the finite-band transport identifies those limits.
Only the two analytic convergence statements remain; the coupling rescaling and
retained-field factor are supplied by the compiled finite-band identity. -/
theorem referencePlanar_adaptedSeries_endpointIdentification_of_limits
    {f : ℕ} (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0)
    (D : AdaptedInfraredCutoffData) (c : Bool → ℂ) (hc : ∀ ω, c ω ≠ 0)
    (g : ℂ)
    (hp : ∀ N, (∑' n, (g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
      s Δ 0 N Fin.elim0 α j D c).variation Set.univ) ≠ ⊤)
    (ht : ∀ N, (∑' n, (g^(n+1) •
      ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*(n+1)-1)) •
      (((c false * c true)^(n+1) /
        (∏ i, if (α i).2 then c (α i).1 else 1)) •
      referencePlanar_widthCoefficient (r := n+1) (s / Real.sqrt Δ)
        Fin.elim0 α 0 N j)).variation Set.univ) ≠ ⊤)
    (hf : ∀ N, (∑' n, (((g * ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
      (c false * c true))^n) • referencePlanar_widthCoefficient (r := n+1)
      (s / Real.sqrt Δ) Fin.elim0 α 0 N j).variation Set.univ) ≠ ⊤)
    (P W : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hP : ∀ S, MeasurableSet S → Filter.Tendsto
      (fun N => referenceUV_sumCoefficients
        (fun n => g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
          s Δ 0 N Fin.elim0 α j D c) (hp N) S) Filter.atTop (nhds (P S)))
    (hW : ∀ S, MeasurableSet S → Filter.Tendsto
      (fun N => referenceUV_sumCoefficients
        (fun n => (g * ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
          (c false * c true))^n • referencePlanar_widthCoefficient (r := n+1)
          (s / Real.sqrt Δ) Fin.elim0 α 0 N j) (hf N) S) Filter.atTop (nhds (W S))) :
    P = (((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ) * g *
      (c false * c true) * (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹) • W := by
  ext S hS
  have H := (hW S hS).const_mul
    (((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ) * g *
      (c false * c true) * (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹)
  apply tendsto_nhds_unique (hP S hS)
  apply H.congr'
  filter_upwards with N
  have E := referencePlanar_adaptedCoefficient_rescaledSeries s Δ hs hΔ 0 N
    (by omega) α j D c hc g (hp N) (ht N) (hf N)
  simpa only [VectorMeasure.smul_apply, smul_eq_mul] using (congrArg (fun μ => μ S) E).symm

/-- The finite-band transport itself supplies convergence of the physical
series once the frame series converges. No independent physical-series limit
is needed. -/
theorem referencePlanar_adaptedSeries_tendsto_of_frame
    {f : ℕ} (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0)
    (D : AdaptedInfraredCutoffData) (c : Bool → ℂ) (hc : ∀ ω, c ω ≠ 0)
    (g : ℂ)
    (hp : ∀ N, (∑' n, (g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
      s Δ 0 N Fin.elim0 α j D c).variation Set.univ) ≠ ⊤)
    (ht : ∀ N, (∑' n, (g^(n+1) •
      ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*(n+1)-1)) •
      (((c false * c true)^(n+1) /
        (∏ i, if (α i).2 then c (α i).1 else 1)) •
      referencePlanar_widthCoefficient (r := n+1) (s / Real.sqrt Δ)
        Fin.elim0 α 0 N j)).variation Set.univ) ≠ ⊤)
    (hf : ∀ N, (∑' n, (((g * ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
      (c false * c true))^n) • referencePlanar_widthCoefficient (r := n+1)
      (s / Real.sqrt Δ) Fin.elim0 α 0 N j).variation Set.univ) ≠ ⊤)
    (W : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hW : ∀ S, MeasurableSet S → Filter.Tendsto
      (fun N => referenceUV_sumCoefficients
        (fun n => (g * ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
          (c false * c true))^n • referencePlanar_widthCoefficient (r := n+1)
          (s / Real.sqrt Δ) Fin.elim0 α 0 N j) (hf N) S) Filter.atTop (nhds (W S))) :
    ∀ S, MeasurableSet S → Filter.Tendsto
      (fun N => referenceUV_sumCoefficients
        (fun n => g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
          s Δ 0 N Fin.elim0 α j D c) (hp N) S) Filter.atTop
      (nhds ((((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ) * g *
        (c false * c true) * (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹) * W S)) := by
  intro S hS
  have H := (hW S hS).const_mul
    (((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ) * g *
      (c false * c true) * (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹)
  apply H.congr'
  filter_upwards with N
  have E := referencePlanar_adaptedCoefficient_rescaledSeries s Δ hs hΔ 0 N
    (by omega) α j D c hc g (hp N) (ht N) (hf N)
  simpa only [VectorMeasure.smul_apply, smul_eq_mul] using (congrArg (fun μ => μ S) E).symm

/-- Summability of the physical finite-band series already implies the
summability of its transported expression, term by term. -/
theorem referencePlanar_adaptedSeries_transported_summable_of_physical
    {f : ℕ} (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0)
    (D : AdaptedInfraredCutoffData) (c : Bool → ℂ) (hc : ∀ ω, c ω ≠ 0)
    (g : ℂ) (N : ℕ)
    (hp : (∑' n, (g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
      s Δ 0 N Fin.elim0 α j D c).variation Set.univ) ≠ ⊤) :
    (∑' n, (g^(n+1) •
      ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*(n+1)-1)) •
      (((c false * c true)^(n+1) /
        (∏ i, if (α i).2 then c (α i).1 else 1)) •
      referencePlanar_widthCoefficient (r := n+1) (s / Real.sqrt Δ)
        Fin.elim0 α 0 N j)).variation Set.univ) ≠ ⊤ := by
  intro htop
  apply hp
  calc
    _ = ∑' n, (g^(n+1) •
      ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*(n+1)-1)) •
      (((c false * c true)^(n+1) /
        (∏ i, if (α i).2 then c (α i).1 else 1)) •
      referencePlanar_widthCoefficient (r := n+1) (s / Real.sqrt Δ)
        Fin.elim0 α 0 N j)).variation Set.univ := by
          apply tsum_congr
          intro n
          haveI : Nonempty (Fin (n+1+0)) := ⟨⟨0, by omega⟩⟩
          rw [referencePlanar_adaptedCoefficient_transport s Δ hs hΔ N 0 N
            (by omega) (by omega) Fin.elim0 α j D c hc]
          simp
    _ = ⊤ := by assumption

/-- UV-series convergence with the redundant transported summability discharged. -/
theorem referencePlanar_adaptedSeries_tendsto_of_frame_summable
    {f : ℕ} (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0)
    (D : AdaptedInfraredCutoffData) (c : Bool → ℂ) (hc : ∀ ω, c ω ≠ 0)
    (g : ℂ)
    (hp : ∀ N, (∑' n, (g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
      s Δ 0 N Fin.elim0 α j D c).variation Set.univ) ≠ ⊤)
    (hf : ∀ N, (∑' n, (((g * ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
      (c false * c true))^n) • referencePlanar_widthCoefficient (r := n+1)
      (s / Real.sqrt Δ) Fin.elim0 α 0 N j).variation Set.univ) ≠ ⊤)
    (W : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hW : ∀ S, MeasurableSet S → Filter.Tendsto
      (fun N => referenceUV_sumCoefficients
        (fun n => (g * ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
          (c false * c true))^n • referencePlanar_widthCoefficient (r := n+1)
          (s / Real.sqrt Δ) Fin.elim0 α 0 N j) (hf N) S) Filter.atTop (nhds (W S))) :
    ∀ S, MeasurableSet S → Filter.Tendsto
      (fun N => referenceUV_sumCoefficients
        (fun n => g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
          s Δ 0 N Fin.elim0 α j D c) (hp N) S) Filter.atTop
      (nhds ((((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ) * g *
        (c false * c true) * (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹) * W S)) := by
  apply referencePlanar_adaptedSeries_tendsto_of_frame s Δ hs hΔ α j D c hc g hp
    (fun N => referencePlanar_adaptedSeries_transported_summable_of_physical
      s Δ hs hΔ α j D c hc g N (hp N)) hf W hW

/-- The converse transfer of finite-band summability uses the same exact
coefficient identity; no separate estimate on the physical series is needed. -/
theorem referencePlanar_adaptedSeries_physical_summable_of_transported
    {f : ℕ} (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0)
    (D : AdaptedInfraredCutoffData) (c : Bool → ℂ) (hc : ∀ ω, c ω ≠ 0)
    (g : ℂ) (N : ℕ)
    (ht : (∑' n, (g^(n+1) •
      ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*(n+1)-1)) •
      (((c false * c true)^(n+1) /
        (∏ i, if (α i).2 then c (α i).1 else 1)) •
      referencePlanar_widthCoefficient (r := n+1) (s / Real.sqrt Δ)
        Fin.elim0 α 0 N j)).variation Set.univ) ≠ ⊤) :
    (∑' n, (g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
      s Δ 0 N Fin.elim0 α j D c).variation Set.univ) ≠ ⊤ := by
  intro hp
  apply ht
  rw [← hp]
  apply tsum_congr
  intro n
  haveI : Nonempty (Fin (n+1+0)) := ⟨⟨0, by omega⟩⟩
  rw [referencePlanar_adaptedCoefficient_transport s Δ hs hΔ N 0 N
    (by omega) (by omega) Fin.elim0 α j D c hc]
  simp

/-- The physical series converges using transported summability and the frame limit. -/
theorem referencePlanar_adaptedSeries_tendsto_of_transported_summable
    {f : ℕ} (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0)
    (D : AdaptedInfraredCutoffData) (c : Bool → ℂ) (hc : ∀ ω, c ω ≠ 0)
    (g : ℂ)
    (ht : ∀ N, (∑' n, (g^(n+1) •
      ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*(n+1)-1)) •
      (((c false * c true)^(n+1) /
        (∏ i, if (α i).2 then c (α i).1 else 1)) •
      referencePlanar_widthCoefficient (r := n+1) (s / Real.sqrt Δ)
        Fin.elim0 α 0 N j)).variation Set.univ) ≠ ⊤)
    (hf : ∀ N, (∑' n, (((g * ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
      (c false * c true))^n) • referencePlanar_widthCoefficient (r := n+1)
      (s / Real.sqrt Δ) Fin.elim0 α 0 N j).variation Set.univ) ≠ ⊤)
    (W : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hW : ∀ S, MeasurableSet S → Filter.Tendsto
      (fun N => referenceUV_sumCoefficients
        (fun n => (g * ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
          (c false * c true))^n • referencePlanar_widthCoefficient (r := n+1)
          (s / Real.sqrt Δ) Fin.elim0 α 0 N j) (hf N) S) Filter.atTop (nhds (W S))) :
    ∃ hp : ∀ N, (∑' n, (g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
      s Δ 0 N Fin.elim0 α j D c).variation Set.univ) ≠ ⊤,
    ∀ S, MeasurableSet S → Filter.Tendsto
      (fun N => referenceUV_sumCoefficients
        (fun n => g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
          s Δ 0 N Fin.elim0 α j D c) (hp N) S) Filter.atTop
      (nhds ((((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ) * g *
        (c false * c true) * (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹) * W S)) := by
  let hp := fun N => referencePlanar_adaptedSeries_physical_summable_of_transported
    s Δ hs hΔ α j D c hc g N (ht N)
  exact ⟨hp, referencePlanar_adaptedSeries_tendsto_of_frame_summable
    s Δ hs hΔ α j D c hc g hp hf W hW⟩

end TiltedIsing.Impl.RG
