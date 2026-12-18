-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedSeedExactSupport
public import TiltedIsing.Impl.Reference.W4B1OrdinarySector
public import TiltedIsing.Impl.Reference.W4SuccessorRetainedAdapter
import TiltedIsing.Impl.RG.O4ReferenceEndpointJets
import Mathlib.Tactic

/-! # The symbol of the marked read in plane coordinates

The value version of the pinned filter of `W4MarkedSeedExactSupport`: at total fermion
momentum zero, the lattice sum of the sampled value of a marked measure, with the marked leg
summed, is the Fourier integral of the measure (`markedSample_fourier`,
`markedAnchoredSum_fourier`).  Consequently the symbol of `markedUVRead G μ` at a neutral balanced
word on the shell-zero plateau is the physical factor times the signed permutation sum of the
canonical plane Fourier tests of the marked measures at the plane colours of the permuted labels
(`markedUVRead_symbol_eq_planeFourier`): the marked analogue of
`o4PretrimEndpoint_symbol_eq_of_finitePinned` and `endpointSymbol_physical_eq_planeFourier`. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The signed jet phase is the product of the Ward sampling phases of the signed momenta (the
proof of the private `s5_signedPhase_product`). -/
theorem markedSignedPhase_product {n : ℕ} (α : Fin n → Fin 4)
    (q : Fin n → ℝ × ℝ) (x : Fin n → ℤ × ℤ) :
    jetSymbolPhase α q x =
      ∏ i, o4WardSamplingPhase (jetLabelSign (α i) • q i) (rgIntegerDisplacement (x i)) := by
  rw [jetSymbolPhase, Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  unfold o4WardSamplingPhase momentumPairing
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  congr 2
  rw [← Complex.ofReal_mul]
  congr 1
  ring

/-- **The pinned filter at the marked slot, value version.**  At total fermion momentum zero the
lattice sum over the fermion positions of the sampled value, with the pinned marked leg at the
origin, is the Fourier integral of the measure. -/
theorem markedSample_fourier
    (D : AdaptedInfraredCutoffData) (n : ℕ) (Q : Fin (n + 1) → ℝ × ℝ)
    (hq : ∀ i, ‖Q i‖ ≤ jetEnlargedSamplingRadius D 0) (hzero : (∑ i, Q i) = 0)
    (μ : VectorMeasure (Fin (n + 2) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u (Fin.last (n + 1)) = 0) :
    let k := (jetF54SamplingKernel D).kernel D.shell 0
    let R (z : Fin (n + 1) → ℤ × ℤ) := referencePlanar_sampledValue k μ (Fin.snoc z 0) *
      ∏ i, o4WardSamplingPhase (Q i) (rgIntegerDisplacement (z i))
    Summable R ∧ (∑' z, R z) =
      ∫ᵛ u, (∏ i : Fin (n + 1), o4WardSamplingPhase (Q i) (u (Fin.castSucc i)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro k R
  obtain ⟨hfin, hp0⟩ := markedRotate_pinned μ hpin
  let q : Fin (n + 2) → ℝ × ℝ := Fin.cons 0 Q
  have hq0 : 0 ≤ jetEnlargedSamplingRadius D 0 :=
    (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D 0).1.le
  have hqq : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius D 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [q] using hq0
    · simpa [q] using hq j
  have hsum : (∑ i, q i) = 0 := by
    simp [q, Fin.sum_univ_succ, hzero]
  have := hfin
  obtain ⟨hF, hSum⟩ := o4Ward_f54Sampling_pinned_fourier D 0 (n + 1) q hqq hsum
    (μ.map (markedRotate (n + 1))) hp0
  let e := referencePlanar_anchoredEquiv (n + 1)
  let F (y : RGAnchoredPositionTuple (n + 1)) :=
    referencePlanar_sampledValue k (μ.map (markedRotate (n + 1))) y.val *
      ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
  have hR (z : Fin (n + 1) → ℤ × ℤ) : R z = F (e z) := by
    have hv : (e z).val = Fin.cons 0 z := rfl
    simp only [F, R, hv, referencePlanar_sampledValue_markedRotate_cons, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, q]
    simp [o4WardSamplingPhase, momentumPairing, rgIntegerDisplacement]
  have hRF : R = F ∘ e := funext hR
  refine ⟨?_, ?_⟩
  · rw [hRF]
    exact e.summable_iff.mpr hF
  · rw [hRF]
    refine (e.tsum_eq F).trans (hSum.trans ?_)
    rw [VectorMeasure.integral_map_equiv]
    congr 1
    funext u
    rw [Fin.prod_univ_succ]
    simp only [markedRotate_apply, q, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
    have h0 : o4WardSamplingPhase (0 : ℝ × ℝ) (u ((finRotate (n + 1 + 1)).symm 0)) = 1 := by
      simp [o4WardSamplingPhase, momentumPairing]
    rw [h0, one_mul]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : (finRotate (n + 1 + 1)).symm i.succ = Fin.castSucc i := by
      rw [Equiv.symm_apply_eq]
      exact (finRotate_of_lt i.isLt).symm
    rw [this]

/-- **The anchored lattice sum with the marked leg summed, value version.**  For a permutation `π`
of the fermion legs and total fermion momentum zero, the sum over anchored fermion positions of the
sum over the marked position of the sampled value, times the phase, is summable with sum the
Fourier integral of the measure at the permuted momenta. -/
theorem markedAnchoredSum_fourier
    (D : AdaptedInfraredCutoffData) (n : ℕ) (Q : Fin (n + 1) → ℝ × ℝ)
    (hq : ∀ i, ‖Q i‖ ≤ jetEnlargedSamplingRadius D 0) (hzero : (∑ i, Q i) = 0)
    (π : Equiv.Perm (Fin (n + 1)))
    (μ : VectorMeasure (Fin (n + 2) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u (Fin.last (n + 1)) = 0) :
    let k := (jetF54SamplingKernel D).kernel D.shell 0
    let T (x : RGAnchoredPositionTuple n) : ℂ := ∑' b : ℤ × ℤ,
      referencePlanar_sampledValue k μ (Fin.snoc (x.val ∘ π) b) *
        ∏ i, o4WardSamplingPhase (Q i) (rgIntegerDisplacement (x.val i))
    Summable T ∧ (∑' x, T x) =
      ∫ᵛ u, (∏ i : Fin (n + 1), o4WardSamplingPhase (Q (π i)) (u (Fin.castSucc i)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro k T
  have hp' : (∑ i, (Q ∘ π) i) = 0 := (Equiv.sum_comp π Q).trans hzero
  obtain ⟨hS, hZ⟩ := markedSample_fourier D n (Q ∘ π) (fun i => hq (π i)) hp' μ hpin
  let R (z : Fin (n + 1) → ℤ × ℤ) := referencePlanar_sampledValue k μ (Fin.snoc z 0) *
    ∏ i, o4WardSamplingPhase ((Q ∘ π) i) (rgIntegerDisplacement (z i))
  let Ψ := markedReanchor n π
  let Gf (p : RGAnchoredPositionTuple n × (ℤ × ℤ)) : ℂ :=
    referencePlanar_sampledValue k μ (Fin.snoc (p.1.val ∘ π) p.2) *
      ∏ i, o4WardSamplingPhase (Q i) (rgIntegerDisplacement (p.1.val i))
  have hG (p : RGAnchoredPositionTuple n × (ℤ × ℤ)) : Gf p = R (Ψ p) := by
    obtain ⟨x, b⟩ := p
    have hsnoc : (Fin.snoc (x.val ∘ π) b : Fin (n + 2) → ℤ × ℤ) =
        fun i => (Fin.snoc (fun j => x.val (π j) - b) (0 : ℤ × ℤ) : Fin (n + 2) → ℤ × ℤ) i + b := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp
    have hphase : (∏ i, o4WardSamplingPhase (Q i) (rgIntegerDisplacement (x.val i))) =
        ∏ j, o4WardSamplingPhase ((Q ∘ π) j) (rgIntegerDisplacement (x.val (π j))) :=
      (Equiv.prod_comp π (fun i =>
        o4WardSamplingPhase (Q i) (rgIntegerDisplacement (x.val i)))).symm
    have hshift (j : Fin (n + 1)) : rgIntegerDisplacement (x.val (π j)) =
        rgIntegerDisplacement b + rgIntegerDisplacement (x.val (π j) - b) := by
      rw [← referencePlanar_rgIntegerDisplacement_add]
      simp
    show referencePlanar_sampledValue k μ (Fin.snoc (x.val ∘ π) b) *
      ∏ i, o4WardSamplingPhase (Q i) (rgIntegerDisplacement (x.val i)) = _
    rw [hsnoc, referencePlanar_sampledValue_translate, hphase]
    simp only [R, Ψ, markedReanchor, Equiv.coe_fn_mk]
    simp_rw [hshift]
    rw [o4WardSamplingPhase_prod_translate, hp',
      show o4WardSamplingPhase (0 : ℝ × ℝ) (rgIntegerDisplacement b) = 1 by
        simp [o4WardSamplingPhase, momentumPairing], one_mul]
  have hGR : Gf = R ∘ Ψ := funext hG
  have hGsum : Summable Gf := by
    rw [hGR]
    exact Ψ.summable_iff.mpr hS
  have hGtsum : (∑' p, Gf p) = ∑' z, R z := by
    rw [hGR]
    exact Ψ.tsum_eq R
  have hT (x : RGAnchoredPositionTuple n) : T x = ∑' b, Gf (x, b) := rfl
  have hTfun : T = fun x => ∑' b, Gf (x, b) := funext hT
  refine ⟨?_, ?_⟩
  · rw [hTfun]
    exact hGsum.prod
  · rw [hTfun, ← hGsum.tsum_prod, hGtsum]
    exact hZ

/-- The chart placement of a marked measure is measurable. -/
theorem measurable_markedE (G : AdaptedInfraredCutoffData) (n : ℕ) :
    Measurable (markedE G n) := by
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G)).symm
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [markedE, Fin.snoc_last]
    exact e.continuous.measurable.comp (measurable_pi_apply (Sum.inr (0 : Fin 1)))
  · simp only [markedE, Fin.snoc_castSucc]
    exact e.continuous.measurable.comp (measurable_pi_apply (Sum.inl j))

/-- The Fourier test of the chart-placed marked measure is the canonical plane test of the marked
measure on the fermion slots. -/
theorem markedE_integral_phase (G : AdaptedInfraredCutoffData) (n : ℕ)
    (ν : VectorMeasure ((Fin (n + 1) ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure ν.variation]
    (β : Fin (n + 1) → Fin 4) (p : Fin (n + 1) → ℝ × ℝ) :
    ∫ᵛ u, (∏ i : Fin (n + 1), o4WardSamplingPhase (jetLabelSign (β i) • p i)
        (u (Fin.castSucc i))) ∂[ContinuousLinearMap.mul ℝ ℂ; ν.map (markedE G n)] =
      ∫ᵛ x, planeOrdinaryPhase G β p (fermionRestrict (n + 1) 1 x)
        ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := by
  classical
  let F (u : Fin (n + 2) → ℝ × ℝ) : ℂ :=
    ∏ i : Fin (n + 1), o4WardSamplingPhase (jetLabelSign (β i) • p i) (u (Fin.castSucc i))
  have hE := measurable_markedE G n
  have hF : Measurable F := Finset.measurable_prod _ fun k _ =>
    (o4WardSamplingPhase_continuous _).measurable.comp
      (measurable_pi_apply (Fin.castSucc k))
  have hnorm (u : Fin (n + 2) → ℝ × ℝ) : ‖F u‖ ≤ 1 := by
    simp only [F, norm_prod, o4WardSamplingPhase_norm, Finset.prod_const_one, le_refl]
  have hInt₁ : ν.Integrable (F ∘ markedE G n) :=
    Integrable.of_bound (hF.comp hE).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => hnorm (markedE G n x))
  change ∫ᵛ u, F u ∂[ContinuousLinearMap.mul ℝ ℂ; ν.map (markedE G n)] = _
  rw [VectorMeasure.integral_map hE hF.aestronglyMeasurable hInt₁]
  congr 1
  funext x
  simp only [F, planeOrdinaryPhase, fermionRestrict]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [markedE, Fin.snoc_castSucc, Sum.elim_inl]
  exact nativeUVC3PositionEquiv_symm_phase (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G) _ _

/-- **The symbol of the marked read in plane coordinates.**  At a neutral balanced word on the
shell-zero plateau with vanishing quasi-momentum, the symbol of the read of a family of finite
marked measures pinned at the marked slot is the physical factor times the signed permutation sum
of the canonical plane Fourier tests of the measure at the plane colours of the permuted jet
labels. -/
theorem markedUVRead_symbol_eq_planeFourier (G : AdaptedInfraredCutoffData) (μ : MarkedMeasures)
    (n : ℕ) (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ)
    (hfin : ∀ β, IsFiniteMeasure (μ (n + 1) β).variation)
    (hpin : ∀ β, ∀ᵐ x ∂(μ (n + 1) β).variation, x (.inr 0) = 0)
    (hdegree : 2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels α)
    (hcharge : jetWordMomentum G.shell.p (fun i => (α i, JetMultiIndex.zero)) = 0)
    (hq : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius G 0)
    (hzero : jetQuasiMomentum α q = 0) :
    (markedUVRead G μ).symbol n α q =
      (packet7C3SeedPhysicalFactor G (n + 1) : ℂ) *
        ∑ π : Equiv.Perm (Fin (n + 1)), (π.sign : ℂ) *
          ∫ᵛ x, planeOrdinaryPhase G (α ∘ π) (q ∘ π) (fermionRestrict (n + 1) 1 x)
            ∂[ContinuousLinearMap.mul ℝ ℂ;
              μ (n + 1) (fun y => planeColourOfLabel G (α (π y)))] := by
  classical
  let k := (jetF54SamplingKernel G).kernel G.shell 0
  let Q (i : Fin (n + 1)) := jetLabelSign (α i) • q i
  have hQ (i : Fin (n + 1)) : ‖Q i‖ ≤ jetEnlargedSamplingRadius G 0 := by
    have hn : ‖Q i‖ = ‖q i‖ := by
      dsimp only [Q, jetLabelSign]
      split <;> simp
    rw [hn]
    exact hq i
  have hQsum : (∑ i, Q i) = 0 := hzero
  have hlabel (π : Equiv.Perm (Fin (n + 1))) :
      packet7C3SeedLabelEquiv G (n + 1) (fun i => referenceTorus_jetToLabel (α (π i))) =
        fun y => planeColourOfLabel G (α (π y)) :=
    seedLabelEquiv_jetToLabel_eq_planeColour G (α ∘ π)
  let ν (π : Equiv.Perm (Fin (n + 1))) := (μ (n + 1) (packet7C3SeedLabelEquiv G (n + 1)
    (fun i => referenceTorus_jetToLabel (α (π i))))).map (markedE G n)
  have hν (π : Equiv.Perm (Fin (n + 1))) : IsFiniteMeasure (ν π).variation ∧
      ∀ᵐ u ∂(ν π).variation, u (Fin.last (n + 1)) = 0 := by
    have := hfin (packet7C3SeedLabelEquiv G (n + 1)
      (fun i => referenceTorus_jetToLabel (α (π i))))
    exact markedE_pinned G n _ (hpin _)
  let T (π : Equiv.Perm (Fin (n + 1))) (x : RGAnchoredPositionTuple n) : ℂ :=
    ∑' b : ℤ × ℤ, referencePlanar_sampledValue k (ν π) (Fin.snoc (x.val ∘ π) b) *
      ∏ i, o4WardSamplingPhase (Q i) (rgIntegerDisplacement (x.val i))
  have hT (π : Equiv.Perm (Fin (n + 1))) : Summable (T π) ∧ (∑' x, T π x) =
      ∫ᵛ u, (∏ i : Fin (n + 1), o4WardSamplingPhase (Q (π i)) (u (Fin.castSucc i)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; ν π] := by
    have := (hν π).1
    exact markedAnchoredSum_fourier G n Q hQ hQsum π (ν π) (hν π).2
  rw [JetKernel.symbol, Finset.sum_eq_single (fun _ => JetMultiIndex.zero)]
  · simp only [jetWordMultiplier, jetLegMultiplier_zero, Finset.prod_const_one, mul_one]
    have hx (x : RGAnchoredPositionTuple n) :
        (markedUVRead G μ).value (n + 1) (fun i => (α i, JetMultiIndex.zero)) x.val *
          Complex.exp (Complex.I * ((∑ i, jetLabelSign (α i) *
            momentumPairing (q i) (rgIntegerDisplacement (x.val i))) : ℂ)) =
        (packet7C3SeedPhysicalFactor G (n + 1) : ℂ) * ∑ π, (π.sign : ℂ) * T π x := by
      rw [markedUVRead_value_zero G μ n α x.val hdegree hcharge]
      have hph : Complex.exp (Complex.I * ((∑ i, jetLabelSign (α i) *
          momentumPairing (q i) (rgIntegerDisplacement (x.val i))) : ℂ)) =
          ∏ i, o4WardSamplingPhase (Q i) (rgIntegerDisplacement (x.val i)) := by
        have := markedSignedPhase_product α q x.val
        unfold jetSymbolPhase at this
        exact this
      rw [hph, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [mul_assoc]
      congr 1
      simp only [T, ν, k, tsum_mul_right]
    simp only [hx]
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun π _ => (hT π).1.mul_left (π.sign : ℂ))]
    simp only [tsum_mul_left, (hT _).2]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    congr 1
    have := hfin (packet7C3SeedLabelEquiv G (n + 1)
      (fun i => referenceTorus_jetToLabel (α (π i))))
    refine (markedE_integral_phase G n (μ (n + 1) (packet7C3SeedLabelEquiv G (n + 1)
      (fun i => referenceTorus_jetToLabel (α (π i))))) (α ∘ π) (q ∘ π)).trans ?_
    rw [hlabel π]
  · intro m _ hm
    have hv (x : RGAnchoredPositionTuple n) :
        (markedUVRead G μ).value (n + 1) (fun i => (α i, m i)) x.val = 0 :=
      markedUVRead_value_of_deriv G μ n _ _ (fun h => hm (funext fun i => h i))
    simp only [hv, zero_mul, tsum_zero]
  · simp

end TiltedIsing.Impl.Reference.Packet7R1
