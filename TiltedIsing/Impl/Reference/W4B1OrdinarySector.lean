-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4B1LabelAtoms
public import TiltedIsing.Impl.Reference.PlaneTrimLabel
public import TiltedIsing.Impl.Reference.SelectedCenteredInputSeries
public import TiltedIsing.Impl.Reference.C3QuarticSeedTestPairing
import Mathlib.Tactic

/-! # The ordinary sector of the plane label sum at depth zero (B1)

The plane label sum of the ordinary labels of `nativeCenteredZeroMeasure z γ Uo K`, at the degree
factor `c`, represents `(1 + z)⁻¹ ^ ((d + 2) / 2)` times the signed continuum endpoint symbol of
the endpoint `ν` that sums the orders `Uo` against the powers of `γ`, at every degree, every jet
label word and every momentum tuple.  Each label measure is a scalar multiple of one order; the
sum over the orders is the interchange of the sum with the bounded Fourier test
(`packet7C3Seed_test_hasSum`), and the permutation sum is the one of the endpoint symbol
(`endpointSymbol_physical_eq_planeFourier`). -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters

/-- A complex scalar on a finite vector measure is a scalar on the integral of a bounded
measurable function (the proof of `planeLeafReadout_smul`, for a general test function). -/
theorem integral_complex_smul_vectorMeasure {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (a : ℂ) (F : X → ℂ)
    (hF : Measurable F) (hb : ∀ x, ‖F x‖ ≤ 1) :
    ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; a • μ] =
      a * ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  set B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ with hB
  have ha : μ.Integrable (fun _ : X => a) := integrable_const a
  have hμ : μ.withDensity (fun _ => a) B = a • μ := by
    ext S hS
    rw [VectorMeasure.withDensity_apply ha, VectorMeasure.integral_const,
      VectorMeasure.restrict_apply_univ]
    simp [B, smul_eq_mul]
  rw [← hμ]
  have h := referenceUV_pair_weightedPushforward μ (fun _ => a) ha id measurable_id F hF 1 hb
  rw [VectorMeasure.map_id] at h
  rw [h]
  have hI : μ.Integrable F :=
    Integrable.of_bound (C := 1) hF.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  simp_rw [mul_comm _ a]
  exact referenceUV_pair_const_mul μ _ hI a

/-- The canonical Fourier phase of a block of `f` ordered slots, at the jet labels `β` and the
lattice momenta `p`. -/
@[expose] noncomputable def planeOrdinaryPhase (D : AdaptedInfraredCutoffData) {f : ℕ}
    (β : Fin f → Fin 4) (p : Fin f → ℝ × ℝ) (y : (Fin f ⊕ Fin 0) → ℝ × ℝ) : ℂ :=
  ∏ k, o4WardSamplingPhase ((packet7InitialRadius D / 2)⁻¹ •
    (packet7C3Parameters D).chartInv (jetLabelSign (β k) • p k)) (y (Sum.inl k))

theorem measurable_planeOrdinaryPhase (D : AdaptedInfraredCutoffData) {f : ℕ}
    (β : Fin f → Fin 4) (p : Fin f → ℝ × ℝ) :
    Measurable (planeOrdinaryPhase D β p) :=
  Finset.measurable_prod _ fun k _ =>
    (o4WardSamplingPhase_continuous _).measurable.comp
      ((measurable_pi_apply (Sum.inl k)))

theorem norm_planeOrdinaryPhase_le (D : AdaptedInfraredCutoffData) {f : ℕ}
    (β : Fin f → Fin 4) (p : Fin f → ℝ × ℝ) (y : (Fin f ⊕ Fin 0) → ℝ × ℝ) :
    ‖planeOrdinaryPhase D β p y‖ ≤ 1 := by
  simp only [planeOrdinaryPhase, norm_prod, o4WardSamplingPhase_norm, Finset.prod_const_one,
    le_refl]

section Ordinary

variable (D : AdaptedInfraredCutoffData) (z γ : ℂ)
  (Uo : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
    VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
  (K : ℤˣ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- The signed permutation sum of the plane leaf symbols of one ordinary label. -/
theorem planeLabelTerm_ordinary (d : ℕ) (hd : Even (d + 2)) (r : ℕ)
    (β' : Fin (d + 2) → Bool × Bool) (β : Fin (d + 2) → Fin 4) (p : Fin (d + 2) → ℝ × ℝ)
    (hW : IsFiniteMeasure (γ ^ (r + 1) • Uo (d + 2) (by omega) β' (r + 1)).variation) :
    planeLabelTerm D nativeCenteredZeroDegree nativeCenteredZeroColors (fun _ _ => [])
        (nativeCenteredZeroMeasure z γ Uo K) (d + 2)
        (Sum.inl ⟨⟨d + 2, by omega, hd⟩, (r, β')⟩) β p =
      ∑ π : Equiv.Perm (Fin (d + 2)), (π.sign : ℂ) *
        (if (fun x => planeColourOfLabel D (β (π x))) = β' then
          (1 + z)⁻¹ ^ ((d + 2) / 2) *
            ∫ᵛ y, planeOrdinaryPhase D (β ∘ π) (p ∘ π) y
              ∂[ContinuousLinearMap.mul ℝ ℂ; γ ^ (r + 1) • Uo (d + 2) (by omega) β' (r + 1)]
        else 0) := by
  classical
  rw [planeLabelTerm_eq_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hmeas : nativeCenteredZeroMeasure z γ Uo K
      (Sum.inl ⟨⟨d + 2, by omega, hd⟩, (r, β')⟩) =
      (1 + z)⁻¹ ^ ((d + 2) / 2) • (γ ^ (r + 1) • Uo (d + 2) (by omega) β' (r + 1)) := by
    simp only [nativeCenteredZeroMeasure, smul_smul]
    rfl
  have hh : nativeCenteredZeroDegree (Sum.inl ⟨⟨d + 2, by omega, hd⟩, (r, β')⟩ :
      NativeCenteredZeroIndex) = d + 2 := rfl
  unfold planePermLeaf planeColourLeaf
  rw [dite_eq_left hh]
  change (Equiv.Perm.sign π : ℂ) * (if (∀ x : Fin (d + 2), planeColourOfLabel D (β (π x)) = β' x) then
    planeLatticeLeaf (r := 0) (f := fun _ => d + 2) (v := 0) D
      (nativeCenteredZeroMeasure z γ Uo K (Sum.inl ⟨⟨d + 2, by omega, hd⟩, (r, β')⟩))
      (fun _ => []) (β ∘ π) (p ∘ π) else 0) = _
  by_cases hcol : (fun x => planeColourOfLabel D (β (π x))) = β'
  · have hcol' : ∀ x : Fin (d + 2), planeColourOfLabel D (β (π x)) = β' x :=
      fun x => congrFun hcol x
    rw [ite_eq_left hcol', ite_eq_left hcol]
    congr 1
    rw [hmeas]
    refine (planeLatticeLeaf_nil_eq D (f := d + 2) _ (β ∘ π) (p ∘ π)).trans ?_
    have := hW
    exact integral_complex_smul_vectorMeasure _ _ _ (measurable_planeOrdinaryPhase D (β ∘ π) (p ∘ π))
      (norm_planeOrdinaryPhase_le D (β ∘ π) (p ∘ π))
  · have hcol' : ¬ ∀ x : Fin (d + 2), planeColourOfLabel D (β (π x)) = β' x :=
      fun h => hcol (funext h)
    rw [ite_eq_right hcol', ite_eq_right hcol]

/-- **The ordinary sector of the plane label sum.**  For the orders `Uo` with summable variations
against the powers of `γ`, and the endpoint `ν` summing them with the degree factor `c`, the plane
label sum of the ordinary labels of the depth-zero seed words is
`(1 + z)⁻¹ ^ ((d + 2) / 2)` times the signed continuum endpoint symbol of the physical
coefficients of `ν`, for all jet labels and momenta (no neutrality or conservation is needed:
the vanishing sectors are those of the endpoint symbol). -/
theorem planeOrdinarySector_hasSum (c : ℕ → ℝ)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hfin : ∀ f (hf : 2 ≤ f) β,
      (∑' r : ℕ, (γ ^ (r + 1) • Uo f hf β (r + 1)).variation Set.univ) ≠ ⊤)
    (hν : ∀ f (hf : 2 ≤ f) β, ν f β = (c f : ℂ) •
      referenceUV_sumCoefficients (fun r : ℕ => γ ^ (r + 1) • Uo f hf β (r + 1)) (hfin f hf β))
    (d : ℕ) (β : Fin (d + 2) → Fin 4) (p : Fin (d + 2) → ℝ × ℝ) :
    HasSum (fun ℓ : (Σ f : {f : ℕ // 2 ≤ f ∧ Even f}, ℕ × (Fin f.val → Bool × Bool)) =>
        (c (d + 2) : ℂ) * planeLabelTerm D nativeCenteredZeroDegree nativeCenteredZeroColors
          (fun _ _ => []) (nativeCenteredZeroMeasure z γ Uo K) (d + 2) (Sum.inl ℓ) β p)
      ((1 + z)⁻¹ ^ ((d + 2) / 2) *
        o4ContinuumEndpointSymbol (packet7C3OrdinaryPhysicalCoefficients D ν) (d + 1) β p) := by
  classical
  by_cases hd : Even (d + 2)
  · -- the even sector
    have hf2 : 2 ≤ d + 2 := by omega
    have hW (r : ℕ) (β' : Fin (d + 2) → Bool × Bool) :
        IsFiniteMeasure (γ ^ (r + 1) • Uo (d + 2) hf2 β' (r + 1)).variation :=
      ⟨lt_of_le_of_lt (ENNReal.le_tsum (f := fun r : ℕ =>
        (γ ^ (r + 1) • Uo (d + 2) hf2 β' (r + 1)).variation Set.univ) r)
        (lt_top_iff_ne_top.mpr (hfin (d + 2) hf2 β'))⟩
    let F₀ : {f : ℕ // 2 ≤ f ∧ Even f} := ⟨d + 2, hf2, hd⟩
    let ι : ℕ × (Fin (d + 2) → Bool × Bool) →
        (Σ f : {f : ℕ // 2 ≤ f ∧ Even f}, ℕ × (Fin f.val → Bool × Bool)) :=
      fun x => ⟨F₀, x⟩
    have hι : Function.Injective ι := fun a b h => eq_of_heq (Sigma.mk.inj h).2
    have hsupp : ∀ ℓ ∉ Set.range ι, (c (d + 2) : ℂ) * planeLabelTerm D nativeCenteredZeroDegree
        nativeCenteredZeroColors (fun _ _ => []) (nativeCenteredZeroMeasure z γ Uo K) (d + 2)
        (Sum.inl ℓ) β p = 0 := by
      intro ℓ hℓ
      have hne : nativeCenteredZeroDegree (Sum.inl ℓ : NativeCenteredZeroIndex) ≠ d + 2 := by
        intro h
        apply hℓ
        obtain ⟨⟨f, hf⟩, x⟩ := ℓ
        have : f = d + 2 := h
        subst this
        exact ⟨x, rfl⟩
      simp [planeLabelTerm, hne]
    rw [← hι.hasSum_iff hsupp]
    let S : Equiv.Perm (Fin (d + 2)) → ℕ × (Fin (d + 2) → Bool × Bool) → ℂ := fun π x =>
      (c (d + 2) : ℂ) * ((π.sign : ℂ) * (if (fun y => planeColourOfLabel D (β (π y))) = x.2 then
        (1 + z)⁻¹ ^ ((d + 2) / 2) * ∫ᵛ y, planeOrdinaryPhase D (β ∘ π) (p ∘ π) y
          ∂[ContinuousLinearMap.mul ℝ ℂ; γ ^ (x.1 + 1) • Uo (d + 2) hf2 x.2 (x.1 + 1)] else 0))
    let a : Equiv.Perm (Fin (d + 2)) → ℂ := fun π =>
      (c (d + 2) : ℂ) * ((π.sign : ℂ) * ((1 + z)⁻¹ ^ ((d + 2) / 2) *
        ∫ᵛ y, planeOrdinaryPhase D (β ∘ π) (p ∘ π) y ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_sumCoefficients (fun r : ℕ => γ ^ (r + 1) •
            Uo (d + 2) hf2 (fun y => planeColourOfLabel D (β (π y))) (r + 1))
            (hfin (d + 2) hf2 _)]))
    have hπ : ∀ π : Equiv.Perm (Fin (d + 2)), HasSum (S π) (a π) := by
      intro π
      let β' : Fin (d + 2) → Bool × Bool := fun y => planeColourOfLabel D (β (π y))
      let g : ℕ → ℕ × (Fin (d + 2) → Bool × Bool) := fun r => (r, β')
      have hg : Function.Injective g := fun a b h => congrArg Prod.fst h
      have hgs : ∀ x ∉ Set.range g, S π x = 0 := by
        intro x hx
        have hne : (fun y => planeColourOfLabel D (β (π y))) ≠ x.2 := by
          intro h
          exact hx ⟨x.1, Prod.ext rfl h⟩
        simp only [S, ite_eq_right hne, mul_zero]
      rw [← hg.hasSum_iff hgs]
      have hMass : (∑' r : ℕ, ∫⁻ x, ‖planeOrdinaryPhase D (β ∘ π) (p ∘ π) x‖ₑ
          ∂(γ ^ (r + 1) • Uo (d + 2) hf2 β' (r + 1)).variation) ≠ ⊤ := by
        refine ne_top_of_le_ne_top (hfin (d + 2) hf2 β') (ENNReal.tsum_le_tsum fun r => ?_)
        calc _ ≤ ∫⁻ x, 1 ∂(γ ^ (r + 1) • Uo (d + 2) hf2 β' (r + 1)).variation := by
              refine lintegral_mono fun x => ?_
              rw [← ofReal_norm]
              exact (ENNReal.ofReal_le_ofReal (norm_planeOrdinaryPhase_le D _ _ x)).trans_eq
                ENNReal.ofReal_one
          _ = _ := by simp
      have htest := packet7C3Seed_test_hasSum
        (fun r : ℕ => γ ^ (r + 1) • Uo (d + 2) hf2 β' (r + 1)) (hfin (d + 2) hf2 β')
        (planeOrdinaryPhase D (β ∘ π) (p ∘ π)) (measurable_planeOrdinaryPhase D _ _) hMass
      have h2 := htest.mul_left ((c (d + 2) : ℂ) * ((π.sign : ℂ) * (1 + z)⁻¹ ^ ((d + 2) / 2)))
      have e1 : (fun r => S π (g r)) = fun r => ((c (d + 2) : ℂ) * ((π.sign : ℂ) *
          (1 + z)⁻¹ ^ ((d + 2) / 2))) * ∫ᵛ y, planeOrdinaryPhase D (β ∘ π) (p ∘ π) y
            ∂[ContinuousLinearMap.mul ℝ ℂ; γ ^ (r + 1) • Uo (d + 2) hf2 β' (r + 1)] := by
        funext r
        simp only [S, g, ite_eq_left (show (fun y => planeColourOfLabel D (β (π y))) = β' from rfl)]
        ring
      have e2 : a π = (c (d + 2) : ℂ) * ((π.sign : ℂ) * (1 + z)⁻¹ ^ ((d + 2) / 2)) *
          ∫ᵛ y, planeOrdinaryPhase D (β ∘ π) (p ∘ π) y ∂[ContinuousLinearMap.mul ℝ ℂ;
            referenceUV_sumCoefficients (fun r : ℕ => γ ^ (r + 1) • Uo (d + 2) hf2 β' (r + 1))
              (hfin (d + 2) hf2 β')] := by
        simp only [a, β']
        ring
      rw [e2]
      have e1' : S π ∘ g = _ := e1
      rw [e1']
      exact h2
    have hT : ((fun ℓ : (Σ f : {f : ℕ // 2 ≤ f ∧ Even f}, ℕ × (Fin f.val → Bool × Bool)) =>
        (c (d + 2) : ℂ) * planeLabelTerm D nativeCenteredZeroDegree nativeCenteredZeroColors
          (fun _ _ => []) (nativeCenteredZeroMeasure z γ Uo K) (d + 2) (Sum.inl ℓ) β p) ∘ ι) =
        fun x => ∑ π, S π x := by
      funext x
      simp only [Function.comp, ι]
      rw [planeLabelTerm_ordinary D z γ Uo K d hd x.1 x.2 β p (hW x.1 x.2), Finset.mul_sum]
    rw [hT]
    have hU : ∀ β'' : Fin (d + 2) → Bool × Bool, IsFiniteMeasure (ν (d + 2) β'').variation := by
      intro β''
      have := referencePlanar_endpointSeries_finite _ (hfin (d + 2) hf2 β'')
      rw [hν (d + 2) hf2 β'', VectorMeasure.variation_smul]
      infer_instance
    have hsum := hasSum_sum (fun π (_ : π ∈ Finset.univ) => hπ π)
    convert hsum using 1
    rw [endpointSymbol_physical_eq_planeFourier D ν d hd β p hU, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [a]
    rw [hν (d + 2) hf2]
    have := referencePlanar_endpointSeries_finite _ (hfin (d + 2) hf2 (fun y => planeColourOfLabel D (β (π y))))
    have key := integral_complex_smul_vectorMeasure
      (referenceUV_sumCoefficients (fun r : ℕ => γ ^ (r + 1) •
        Uo (d + 2) hf2 (fun y => planeColourOfLabel D (β (π y))) (r + 1))
        (hfin (d + 2) hf2 (fun y => planeColourOfLabel D (β (π y)))))
      (c (d + 2) : ℂ) (planeOrdinaryPhase D (β ∘ π) (p ∘ π))
      (measurable_planeOrdinaryPhase D _ _) (norm_planeOrdinaryPhase_le D _ _)
    simp only [planeOrdinaryPhase, Function.comp_apply] at key
    rw [key]
    simp only [planeOrdinaryPhase, Function.comp_apply]
    ring
  · -- the odd sector
    have hz : ∀ ℓ : (Σ f : {f : ℕ // 2 ≤ f ∧ Even f}, ℕ × (Fin f.val → Bool × Bool)),
        (c (d + 2) : ℂ) * planeLabelTerm D nativeCenteredZeroDegree nativeCenteredZeroColors
          (fun _ _ => []) (nativeCenteredZeroMeasure z γ Uo K) (d + 2) (Sum.inl ℓ) β p = 0 := by
      intro ℓ
      have hne : nativeCenteredZeroDegree (Sum.inl ℓ : NativeCenteredZeroIndex) ≠ d + 2 := by
        intro h
        exact hd (h ▸ ℓ.1.2.2)
      simp [planeLabelTerm, hne]
    rw [endpointSymbol_physical_eq_zero_of_odd D ν d hd β p, mul_zero]
    simp only [hz]
    exact hasSum_zero

end Ordinary

end TiltedIsing.Impl.Reference.Packet7R1
