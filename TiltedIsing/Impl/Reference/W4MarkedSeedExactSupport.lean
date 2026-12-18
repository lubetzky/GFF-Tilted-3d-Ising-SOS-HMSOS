-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedFlavorNeutral
public import TiltedIsing.Impl.Reference.W4MarkedSeedNormBound
public import TiltedIsing.Impl.Reference.C3SeedNoReciprocalAlias
import all TiltedIsing.Impl.RG.O4ReferenceEndpointJets
import all TiltedIsing.Impl.RG.CoefficientRgReferenceVertexMomentum
import TiltedIsing.Impl.RG.CoefficientRgReferenceMomentumTrim
import Mathlib.Tactic

/-! # Exact momentum support of the marked seed

The marked seed `markedUVRead G μ` samples a pinned marked measure at the lattice positions of the
fermion legs, with the marked leg at a lattice position `b` summed with phase zero.  The ordinary
proof of exact momentum support of the pretrim endpoint
(`packet7C3_pretrimEndpoint_exactMomentumSupport_of_flavorNeutral`) applies the pinned Fourier
filter with the pin on fermion slot `0`.  Here the pin sits on the marked slot.  We rotate the
marked slot to the front (`markedRotate`), apply the same filter with the marked leg carrying the
momentum `0`, and re-anchor the sum over `(x, b)` at the marked slot by the lattice translation
`x - b`; the character of the total reciprocal momentum absorbs the shift. -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped ENNReal Topology BigOperators

/-- Rotation of the last of `m + 1` continuum slots to the front. -/
noncomputable def markedRotate (m : ℕ) :
    (Fin (m + 1) → ℝ × ℝ) ≃ᵐ (Fin (m + 1) → ℝ × ℝ) :=
  MeasurableEquiv.arrowCongr' (finRotate (m + 1)) (MeasurableEquiv.refl _)

theorem markedRotate_apply (m : ℕ) (u : Fin (m + 1) → ℝ × ℝ) :
    markedRotate m u = u ∘ (finRotate (m + 1)).symm := rfl

/-- Sampling the rotated measure at the rotated lattice tuple. -/
theorem referencePlanar_sampledValue_markedRotate (k : ℝ × ℝ → ℂ) {m : ℕ}
    (μ : VectorMeasure (Fin (m + 1) → ℝ × ℝ) ℂ) (y : Fin (m + 1) → ℤ × ℤ) :
    referencePlanar_sampledValue k (μ.map (markedRotate m)) y =
      referencePlanar_sampledValue k μ (y ∘ finRotate (m + 1)) := by
  unfold referencePlanar_sampledValue
  congr 1
  funext w
  rw [VectorMeasure.integral_map_equiv]
  congr 1
  funext u
  rw [← Equiv.prod_comp (finRotate (m + 1)) _]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [markedRotate_apply]

/-- Sampling the rotated measure at the tuple with the marked position in front. -/
theorem referencePlanar_sampledValue_markedRotate_cons (k : ℝ × ℝ → ℂ) {m : ℕ}
    (μ : VectorMeasure (Fin (m + 1) → ℝ × ℝ) ℂ) (z : Fin m → ℤ × ℤ) (c : ℤ × ℤ) :
    referencePlanar_sampledValue k (μ.map (markedRotate m)) (Fin.cons c z) =
      referencePlanar_sampledValue k μ (Fin.snoc z c) := by
  rw [referencePlanar_sampledValue_markedRotate]
  congr 1
  exact (Fin.snoc_eq_cons_rotate z c).symm

/-- The rotation of a finite measure pinned at the last slot is finite and pinned at slot `0`. -/
theorem markedRotate_pinned {m : ℕ} (μ : VectorMeasure (Fin (m + 1) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] (hpin : ∀ᵐ u ∂μ.variation, u (Fin.last m) = 0) :
    IsFiniteMeasure (μ.map (markedRotate m)).variation ∧
      ∀ᵐ u ∂(μ.map (markedRotate m)).variation, u 0 = 0 := by
  refine ⟨isFiniteMeasure_of_le _ VectorMeasure.variation_map_le, ?_⟩
  refine (ae_mono VectorMeasure.variation_map_le) ?_
  have hset : MeasurableSet {u : Fin (m + 1) → ℝ × ℝ | u 0 = 0} :=
    measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  refine (ae_map_iff (markedRotate m).measurable.aemeasurable hset).2 ?_
  filter_upwards [hpin] with u hu
  simp only [markedRotate_apply, Function.comp_apply]
  have : (finRotate (m + 1)).symm 0 = Fin.last m := by
    rw [Equiv.symm_apply_eq, finRotate_last]
  rw [this, hu]

/-- **The pinned filter at the marked slot.**  A nonzero reciprocal total momentum of the fermion
legs kills the lattice sum over the fermion positions, with the pinned marked leg at the origin.
The marked slot is rotated to the front and carries the momentum `0`. -/
theorem markedSample_zero_of_nonzeroReciprocal
    (D : AdaptedInfraredCutoffData) (n : ℕ) (Q : Fin (n + 1) → ℝ × ℝ)
    (hq : ∀ i, ‖Q i‖ ≤ jetEnlargedSamplingRadius D 0)
    (hrec : InfraredReciprocalMomentum (∑ i, Q i)) (hzero : (∑ i, Q i) ≠ 0)
    (μ : VectorMeasure (Fin (n + 2) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u (Fin.last (n + 1)) = 0) :
    let k := (jetF54SamplingKernel D).kernel D.shell 0
    let R (z : Fin (n + 1) → ℤ × ℤ) := referencePlanar_sampledValue k μ (Fin.snoc z 0) *
      ∏ i, o4WardSamplingPhase (Q i) (rgIntegerDisplacement (z i))
    Summable R ∧ (∑' z, R z) = 0 := by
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
  have hsum : (∑ i, q i) = ∑ i, Q i := by
    simp [q, Fin.sum_univ_succ]
  have := hfin
  obtain ⟨hF, hSum⟩ := packet7C3_pinnedSample_fourier_zero_of_nonzeroReciprocal D 0 (n + 1) q hqq
    (hsum ▸ hrec) (hsum ▸ hzero) (μ.map (markedRotate (n + 1))) hp0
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
  rw [hRF]
  exact ⟨e.summable_iff.mpr hF, (e.tsum_eq F).trans hSum⟩

/-- Re-anchoring at the marked slot: a pair of an anchored tuple `x` and a lattice position `b` of
the marked leg corresponds to the tuple of positions of the permuted fermion legs relative to `b`. -/
def markedReanchor (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    RGAnchoredPositionTuple n × (ℤ × ℤ) ≃ (Fin (n + 1) → ℤ × ℤ) where
  toFun p := fun j => p.1.val (π j) - p.2
  invFun z := (⟨fun i => z (π.symm i) - z (π.symm 0), by simp only [sub_self]; rfl⟩, -z (π.symm 0))
  left_inv p := by
    obtain ⟨⟨x, hx⟩, b⟩ := p
    simp only [Equiv.apply_symm_apply, hx, Prod.mk.injEq, Subtype.mk.injEq]
    constructor
    · funext i
      simp
    · simp
  right_inv z := by
    funext j
    simp

/-- **The anchored lattice sum with the marked leg summed.**  For a permutation `π` of the
fermion legs, a pinned finite measure with the marked slot last and a nonzero reciprocal total
momentum `Q`, the sum over anchored fermion positions `x` of the sum over the marked position `b` of
the sampled value, times the phase of the total momentum, is summable with sum `0`. -/
theorem markedAnchoredSum_zero
    (D : AdaptedInfraredCutoffData) (n : ℕ) (Q : Fin (n + 1) → ℝ × ℝ)
    (hq : ∀ i, ‖Q i‖ ≤ jetEnlargedSamplingRadius D 0)
    (hrec : InfraredReciprocalMomentum (∑ i, Q i)) (hzero : (∑ i, Q i) ≠ 0)
    (π : Equiv.Perm (Fin (n + 1)))
    (μ : VectorMeasure (Fin (n + 2) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u (Fin.last (n + 1)) = 0) :
    let k := (jetF54SamplingKernel D).kernel D.shell 0
    let T (x : RGAnchoredPositionTuple n) : ℂ := ∑' b : ℤ × ℤ,
      referencePlanar_sampledValue k μ (Fin.snoc (x.val ∘ π) b) *
        ∏ i, o4WardSamplingPhase (Q i) (rgIntegerDisplacement (x.val i))
    Summable T ∧ (∑' x, T x) = 0 := by
  intro k T
  have hp : (∑ i, Q (π i)) = ∑ i, Q i := Equiv.sum_comp π Q
  have hp' : (∑ i, (Q ∘ π) i) = ∑ i, Q i := Equiv.sum_comp π Q
  obtain ⟨hS, hZ⟩ := markedSample_zero_of_nonzeroReciprocal D n (Q ∘ π) (fun i => hq (π i))
    (hp ▸ hrec) (hp ▸ hzero) μ hpin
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
      show o4WardSamplingPhase (∑ i, Q i) (rgIntegerDisplacement b) = 1 from
        infraredReciprocal_character_eq_one hrec b, one_mul]
  have hGsum : Summable Gf := by
    have : Gf = R ∘ Ψ := funext hG
    rw [this]
    exact Ψ.summable_iff.mpr hS
  have hGtsum : (∑' p, Gf p) = 0 := by
    have : Gf = R ∘ Ψ := funext hG
    rw [this]
    exact (Ψ.tsum_eq R).trans hZ
  have hT (x : RGAnchoredPositionTuple n) : T x = ∑' b, Gf (x, b) := rfl
  refine ⟨?_, ?_⟩
  · have : T = fun x => ∑' b, Gf (x, b) := funext hT
    rw [this]
    exact hGsum.prod
  · have : T = fun x => ∑' b, Gf (x, b) := funext hT
    rw [this, ← hGsum.tsum_prod]
    exact hGtsum

/-- The chart-mapped placement of a marked measure: the fermion slots first, the marked slot
last. -/
noncomputable def markedE (G : AdaptedInfraredCutoffData) (n : ℕ)
    (x : (Fin (n + 1) ⊕ Fin 1) → ℝ × ℝ) : Fin (n + 2) → ℝ × ℝ :=
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G)).symm
  Fin.snoc (fun i => e (x (.inl i))) (e (x (.inr 0)))

/-- Re-anchoring the position of the marked leg: the sum over the marked position of the sampled
value at positions relative to the anchor is the same sum at the absolute positions. -/
theorem markedRelative_tsum (k : ℝ × ℝ → ℂ) {m : ℕ}
    (ν : VectorMeasure (Fin (m + 1) → ℝ × ℝ) ℂ) (y : Fin m → ℤ × ℤ) (c : ℤ × ℤ) :
    ∑' b : ℤ × ℤ, referencePlanar_sampledValue k ν (Fin.snoc (fun i => y i - c) b) *
        o4WardSamplingPhase 0 (rgIntegerDisplacement b) =
      ∑' b : ℤ × ℤ, referencePlanar_sampledValue k ν (Fin.snoc y b) := by
  have hphase (b : ℤ × ℤ) : o4WardSamplingPhase 0 (rgIntegerDisplacement b) = 1 := by
    simp [o4WardSamplingPhase, momentumPairing]
  have h1 (b : ℤ × ℤ) : referencePlanar_sampledValue k ν (Fin.snoc (fun i => y i - c) b) =
      referencePlanar_sampledValue k ν (Fin.snoc y (b + c)) := by
    rw [← referencePlanar_sampledValue_translate k ν _ c]
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  simp only [hphase, mul_one, h1]
  exact (Equiv.addRight c).tsum_eq (fun b => referencePlanar_sampledValue k ν (Fin.snoc y b))

/-- The value of the marked read at an undifferentiated neutral balanced word: the physical
factor times the signed sum over the fermion permutations of the sampled value, summed over the
lattice position of the marked leg. -/
theorem markedUVRead_value_zero (G : AdaptedInfraredCutoffData) (μ : MarkedMeasures) (n : ℕ)
    (α : Fin (n + 1) → Fin 4) (x : Fin (n + 1) → ℤ × ℤ)
    (hdegree : 2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels α)
    (hcharge : jetWordMomentum G.shell.p (fun i => (α i, JetMultiIndex.zero)) = 0) :
    (markedUVRead G μ).value (n + 1) (fun i => (α i, JetMultiIndex.zero)) x =
      (packet7C3SeedPhysicalFactor G (n + 1) : ℂ) *
        ∑ π : Equiv.Perm (Fin (n + 1)), (π.sign : ℂ) * ∑' b : ℤ × ℤ,
          referencePlanar_sampledValue ((jetF54SamplingKernel G).kernel G.shell 0)
            ((μ (n + 1) (packet7C3SeedLabelEquiv G (n + 1)
              (fun i => referenceTorus_jetToLabel (α (π i))))).map (markedE G n))
            (Fin.snoc (x ∘ π) b) := by
  classical
  unfold markedUVRead
  change jetAntisymmetrize (jetRestoreRelative G.shell.p _) (n + 1) _ x = _
  simp only [jetAntisymmetrize, jetRestoreRelative]
  have hfac : ((n + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 1)
  have hterm (π : Equiv.Perm (Fin (n + 1))) :
      (if 2 ≤ n + 1 ∧ Even (n + 1) ∧
          InfraredBalancedLabels fun i => (((fun i => (α i, JetMultiIndex.zero)) ∘ ⇑π) i).1 then
        (if ∀ (i : Fin (n + 1)),
            (((fun i => (α i, JetMultiIndex.zero)) ∘ ⇑π) i).2 = JetMultiIndex.zero then
          ((n + 1).factorial : ℂ) * (packet7C3SeedPhysicalFactor G (n + 1) : ℂ) *
            ∑' b : ℤ × ℤ, referencePlanar_sampledValue
              ((jetF54SamplingKernel G).kernel G.shell 0)
              ((μ (n + 1) ((packet7C3SeedLabelEquiv G (n + 1)) fun i =>
                referenceTorus_jetToLabel (((fun i => (α i, JetMultiIndex.zero)) ∘ ⇑π) i).1)).map
                (markedE G n))
              (Fin.snoc (fun i => (x ∘ ⇑π) i - (x ∘ ⇑π) 0) b) *
              o4WardSamplingPhase 0 (rgIntegerDisplacement b)
        else 0) * renormalizedLatticeCharacter
          (jetWordMomentum G.shell.p ((fun i => (α i, JetMultiIndex.zero)) ∘ ⇑π)) ((x ∘ ⇑π) 0)
      else 0) =
      ((n + 1).factorial : ℂ) * ((packet7C3SeedPhysicalFactor G (n + 1) : ℂ) *
        ∑' b : ℤ × ℤ, referencePlanar_sampledValue ((jetF54SamplingKernel G).kernel G.shell 0)
          ((μ (n + 1) (packet7C3SeedLabelEquiv G (n + 1)
            (fun i => referenceTorus_jetToLabel (α (π i))))).map (markedE G n))
          (Fin.snoc (x ∘ π) b)) := by
    have hbal : InfraredBalancedLabels
        fun i => (((fun i => (α i, JetMultiIndex.zero)) ∘ ⇑π) i).1 :=
      (jetBalanced_comp (fun i => (α i, JetMultiIndex.zero)) π).mpr hdegree.2.2
    have hzero : ∀ i : Fin (n + 1),
        (((fun i => (α i, JetMultiIndex.zero)) ∘ ⇑π) i).2 = JetMultiIndex.zero := fun i => rfl
    rw [if_pos ⟨hdegree.1, hdegree.2.1, hbal⟩, if_pos hzero, jetWordMomentum_comp, hcharge]
    have hchar : renormalizedLatticeCharacter 0 ((x ∘ ⇑π) 0) = 1 := by
      simp [renormalizedLatticeCharacter, sourceMomentumDot]
    rw [hchar, mul_one, markedRelative_tsum, mul_assoc]
    rfl
  have key : ((n + 1).factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin (n + 1)), (π.sign : ℂ) *
        (((n + 1).factorial : ℂ) * ((packet7C3SeedPhysicalFactor G (n + 1) : ℂ) *
          ∑' b : ℤ × ℤ, referencePlanar_sampledValue
            ((jetF54SamplingKernel G).kernel G.shell 0)
            ((μ (n + 1) (packet7C3SeedLabelEquiv G (n + 1)
              (fun i => referenceTorus_jetToLabel (α (π i))))).map (markedE G n))
            (Fin.snoc (x ∘ π) b))) =
      (packet7C3SeedPhysicalFactor G (n + 1) : ℂ) *
        ∑ π : Equiv.Perm (Fin (n + 1)), (π.sign : ℂ) * ∑' b : ℤ × ℤ,
          referencePlanar_sampledValue ((jetF54SamplingKernel G).kernel G.shell 0)
            ((μ (n + 1) (packet7C3SeedLabelEquiv G (n + 1)
              (fun i => referenceTorus_jetToLabel (α (π i))))).map (markedE G n))
            (Fin.snoc (x ∘ π) b) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    field_simp
  rw [← key]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  congr 1
  exact hterm π

/-- The marked read vanishes at a word with a derivative label. -/
theorem markedUVRead_value_of_deriv (G : AdaptedInfraredCutoffData) (μ : MarkedMeasures) (n : ℕ)
    (a : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → ℤ × ℤ)
    (ha : ¬ ∀ i, (a i).2 = JetMultiIndex.zero) :
    (markedUVRead G μ).value (n + 1) a x = 0 := by
  classical
  unfold markedUVRead
  refine JetKernel.ofRelative_support_pred (P := fun {_} a => ∀ i, (a i).2 = JetMultiIndex.zero)
    _ _ ?_ ?_ (n + 1) a x ha
  · intro m b π
    constructor
    · intro h i
      simpa using h (π.symm i)
    · intro h i
      exact h (π i)
  · intro m b y hb
    simp [hb]

/-- A finite marked measure pinned at the marked slot gives a finite measure on the chart-mapped
tuples, pinned at the last slot. -/
theorem markedE_pinned (G : AdaptedInfraredCutoffData) (n : ℕ)
    (ν : VectorMeasure ((Fin (n + 1) ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure ν.variation]
    (hpin : ∀ᵐ x ∂ν.variation, x (.inr 0) = 0) :
    IsFiniteMeasure (ν.map (markedE G n)).variation ∧
      ∀ᵐ u ∂(ν.map (markedE G n)).variation, u (Fin.last (n + 1)) = 0 := by
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G)).symm
  have hE : Measurable (markedE G n) := by
    apply Measurable.of_eval
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [markedE, Fin.snoc_last]
      exact e.continuous.measurable.comp (measurable_pi_apply (Sum.inr (0 : Fin 1)))
    · simp only [markedE, Fin.snoc_castSucc]
      exact e.continuous.measurable.comp (measurable_pi_apply (Sum.inl j))
  have hset : MeasurableSet {x : Fin (n + 2) → ℝ × ℝ | x (Fin.last (n + 1)) = 0} :=
    measurableSet_eq_fun (measurable_pi_apply (Fin.last (n + 1))) measurable_const
  have hpinMap : ∀ᵐ x ∂ν.variation.map (markedE G n), x (Fin.last (n + 1)) = 0 := by
    apply (ae_map_iff hE.aemeasurable hset).2
    filter_upwards [hpin] with x hx
    simp only [markedE, Fin.snoc_last, hx, map_zero]
  exact ⟨isFiniteMeasure_of_le _ VectorMeasure.variation_map_le,
    (ae_mono VectorMeasure.variation_map_le) hpinMap⟩

/-- **Exact momentum support of the marked read.**  The read of a family of finite marked
measures pinned at the marked slot has exact momentum support on the carrier of shell zero as soon
as it is flavor neutral.  The ordinary argument (the pinned filter for the sampled value) applies
with the marked slot as the pinned root; the lattice position of the marked leg is summed, and the
re-anchoring translation is absorbed by the character of the total reciprocal momentum. -/
theorem markedUVRead_exactMomentumSupport (G : AdaptedInfraredCutoffData) (μ : MarkedMeasures)
    (hfin : ∀ f β, IsFiniteMeasure (μ f β).variation)
    (hpin : ∀ f β, ∀ᵐ x ∂(μ f β).variation, x (.inr 0) = 0)
    (hNeutral : (markedUVRead G μ).ReferenceFlavorNeutral) :
    (markedUVRead G μ).ExactMomentumSupport (jetEnlargedSamplingRadius G 0) := by
  classical
  intro n α q hcarrier hs
  by_contra hzero
  have hflavor : ∑ i, referenceFlavorCharge (α i) = 0 := by
    by_contra h
    exact hs (hNeutral.symbol_eq_zero α q h)
  let p := G.shell.p
  let Q (i : Fin (n + 1)) := jetLabelSign (α i) • q i
  have hcharge := referenceWordMomentum_eq_zero_of_flavorNeutral p
    (fun i => (α i, JetMultiIndex.zero)) hflavor
  have htotal : (∑ i, infraredPhysicalMomenta p α q i) = ∑ i, Q i := by
    have hsplit (i : Fin (n + 1)) : infraredPhysicalMomenta p α q i =
        infraredSignedMomentum (α i) (p (infraredLabelFlavor (α i))) + Q i := by
      by_cases h : (α i).val % 2 = 0 <;>
        simp [infraredPhysicalMomenta, infraredSignedMomentum, Q, jetLabelSign, h, add_comm]
    simp only [hsplit, Finset.sum_add_distrib]
    change jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) + _ = _
    rw [hcharge, zero_add]
  have hrec : InfraredReciprocalMomentum (∑ i, Q i) := htotal ▸ hcarrier.2
  have hnonzero : (∑ i, Q i) ≠ 0 := htotal ▸ hzero
  have hQ (i : Fin (n + 1)) : ‖Q i‖ ≤ jetEnlargedSamplingRadius G 0 := by
    have hn : ‖Q i‖ = ‖q i‖ := by
      dsimp only [Q, jetLabelSign]
      split <;> simp
    rw [hn]
    exact (norm_le_referenceMomentumNorm _).trans (hcarrier.1 i)
  have hdegree : 2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels α := by
    by_contra h
    apply hs
    unfold JetKernel.symbol
    have hv (m : Fin (n + 1) → JetMultiIndex) (y : RGAnchoredPositionTuple n) :
        (markedUVRead G μ).value (n + 1) (fun i => (α i, m i)) y.val = 0 :=
      (markedUVRead G μ).support _ _ h _
    simp only [hv, zero_mul, tsum_zero, Finset.sum_const_zero]
  let k := (jetF54SamplingKernel G).kernel G.shell 0
  let ν (π : Equiv.Perm (Fin (n + 1))) := (μ (n + 1) (packet7C3SeedLabelEquiv G (n + 1)
    (fun i => referenceTorus_jetToLabel (α (π i))))).map (markedE G n)
  have hν (π : Equiv.Perm (Fin (n + 1))) : IsFiniteMeasure (ν π).variation ∧
      ∀ᵐ u ∂(ν π).variation, u (Fin.last (n + 1)) = 0 := by
    have := hfin (n + 1) (packet7C3SeedLabelEquiv G (n + 1)
      (fun i => referenceTorus_jetToLabel (α (π i))))
    exact markedE_pinned G n _ (hpin _ _)
  let T (π : Equiv.Perm (Fin (n + 1))) (x : RGAnchoredPositionTuple n) : ℂ :=
    ∑' b : ℤ × ℤ, referencePlanar_sampledValue k (ν π) (Fin.snoc (x.val ∘ π) b) *
      ∏ i, o4WardSamplingPhase (Q i) (rgIntegerDisplacement (x.val i))
  have hT (π : Equiv.Perm (Fin (n + 1))) : Summable (T π) ∧ (∑' x, T π x) = 0 := by
    have := (hν π).1
    exact markedAnchoredSum_zero G n Q hQ hrec hnonzero π (ν π) (hν π).2
  apply hs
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
        have := s5_signedPhase_product α q x.val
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
    simp only [tsum_mul_left, (hT _).2, mul_zero, Finset.sum_const_zero]
  · intro m _ hm
    have hv (x : RGAnchoredPositionTuple n) :
        (markedUVRead G μ).value (n + 1) (fun i => (α i, m i)) x.val = 0 :=
      markedUVRead_value_of_deriv G μ n _ _ (fun h => hm (funext fun i => h i))
    simp only [hv, zero_mul, tsum_zero]
  · simp

/-- The bare contact family of `markedUVRaw`: one Dirac mass of the degree two at the pair of
colours of the unit contact. -/
noncomputable def markedUVBare (G : AdaptedInfraredCutoffData) (w : ℤˣ) : MarkedMeasures
  | 2, β => if β = nativePositionLocalPairColors (decide (w = 1))
              then VectorMeasure.dirac 0 (markedUVSeedSourceFactor G) else 0
  | _, _ => 0

/-- The raw marked seed is the read of the bare contact plus the sum of the reads of the order
families. -/
theorem markedUVRaw_eq_bare_add (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) :
    markedUVRaw G g w = (markedUVRead G (markedUVBare G w)).add
      (JetKernel.tsum fun r : ℕ => markedUVRead G
        (markedUVOrderMeasures G w (g / ((packet7C3Parameters G).discriminant : ℂ)) r)) := rfl

theorem markedUVBare_pinned (G : AdaptedInfraredCutoffData) (w : ℤˣ) (f : ℕ)
    (β : Fin f → Bool × Bool) :
    IsFiniteMeasure (markedUVBare G w f β).variation ∧
      ∀ᵐ x ∂(markedUVBare G w f β).variation, x (.inr 0) = 0 := by
  unfold markedUVBare
  split
  · split_ifs
    · rw [VectorMeasure.variation_dirac]
      exact ⟨Measure.smul_finite _ enorm_ne_top, Measure.ae_smul_measure (by simp) _⟩
    · simp only [VectorMeasure.variation_zero]
      exact ⟨inferInstance, by simp⟩
  · simp only [VectorMeasure.variation_zero]
    exact ⟨inferInstance, by simp⟩

theorem markedUVBare_mass (G : AdaptedInfraredCutoffData) (w : ℤˣ) (κ : ℝ) (f : ℕ)
    (β : Fin f → Bool × Bool) :
    ∫⁻ x, referencePlanar_steinerWeight κ x ∂(markedUVBare G w f β).variation ≤
      if f = 2 then ‖markedUVSeedSourceFactor G‖ₑ *
        referencePlanar_steinerWeight κ (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) else 0 := by
  unfold markedUVBare
  split
  · rename_i β'
    rw [if_pos rfl]
    by_cases hβ : β' = nativePositionLocalPairColors (decide (w = 1))
    · rw [if_pos hβ, VectorMeasure.variation_dirac, lintegral_smul_measure,
        lintegral_dirac' _ (referencePlanar_steinerWeight_measurable κ), smul_eq_mul]
    · rw [if_neg hβ]
      simp only [VectorMeasure.variation_zero, lintegral_zero_measure]
      exact bot_le
  · simp only [VectorMeasure.variation_zero, lintegral_zero_measure]
    exact bot_le

/-- The bare contact read is flavor neutral. -/
theorem markedUVBare_referenceFlavorNeutral (G : AdaptedInfraredCutoffData) (w : ℤˣ) :
    (markedUVRead G (markedUVBare G w)).ReferenceFlavorNeutral := by
  classical
  refine markedUVRead_referenceFlavorNeutral_of_chiralitySupport G _ ?_
  intro f α ω hα
  by_cases hf : f = 2
  · subst hf
    by_cases hc : α = nativePositionLocalPairColors (decide (w = 1))
    · exact absurd (by rw [hc]; exact nativePositionLocalPairColors_chirality _ ω) hα
    · simp [markedUVBare, hc]
  · simp [markedUVBare, hf]

/-- The read of each order family is flavor neutral. -/
theorem markedUVOrderMeasures_referenceFlavorNeutral (G : AdaptedInfraredCutoffData) (w : ℤˣ)
    (u : ℂ) (r : ℕ) : (markedUVRead G (markedUVOrderMeasures G w u r)).ReferenceFlavorNeutral := by
  classical
  refine markedUVRead_referenceFlavorNeutral_of_chiralitySupport G _ ?_
  intro f α ω hα
  by_cases hf : 2 ≤ f ∧ Even f
  · rw [markedUVOrderMeasures_of_pos G w u r f hf α,
      markedUVOrders_succ_eq_zero_of_chirality G w f hf α r ω hα, smul_zero]
  · exact markedUVOrderMeasures_of_neg G w u r f hf α

/-- Both pieces of the raw marked seed have a finite norm at the shell-zero scale with `κ = 0` and
`ρ = 1`, for all small couplings.  This is the piecewise content of `markedUVRaw_normAt_bound`. -/
theorem markedUVRaw_pieces_normAt_lt_top (G : AdaptedInfraredCutoffData) (w : ℤˣ) :
    ∃ d : ℝ, 0 < d ∧ ∀ g ∈ Metric.ball (0 : ℂ) d,
      (markedUVRead G (markedUVBare G w)).normAt 0 1 (infraredScale G.shell 0) < ⊤ ∧
      (∑' r : ℕ, (markedUVRead G (markedUVOrderMeasures G w
        (g / ((packet7C3Parameters G).discriminant : ℂ)) r)).normAt 0 1
          (infraredScale G.shell 0)) < ⊤ := by
  classical
  have hσ : 0 < infraredScale G.shell 0 := div_pos G.shell.dStar.property (by positivity)
  have hdisc : 0 < (packet7C3Parameters G).discriminant :=
    (packet7C3Parameters G).discriminant_pos'
  obtain ⟨CS, cS, hCS, hcS, hrowS⟩ := markedUV_f54Sampler_row_bound G
  let σ := infraredScale G.shell 0
  let B0 : ℝ := (2 + 48 / (cS * Real.sqrt σ / 2) ^ 4) * CS
  have hB0 : 0 ≤ B0 := by positivity
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G)
    (packet7InitialRadius G / 2) (packet7C3PositionScale_pos G)).symm
  let L : ℝ := max 1 ‖e.toContinuousLinearMap‖
  have hL : 1 ≤ L := le_max_left _ _
  have hChart : ‖e.toContinuousLinearMap‖ ≤ L := le_max_right _ _
  let a : ℝ := max 1 (1 * σ * B0 / (packet7InitialRadius G / 2))
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha : 1 * σ * B0 / (packet7InitialRadius G / 2) ≤ a := le_max_right _ _
  obtain ⟨κm, d, Cm, hκm, hd, hCm, hMass⟩ :=
    markedUVOrders_jointPlaneMass_degreePriced_on_compact G w a ha1
  let κBase : ℝ := κm / 2
  have hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ,
      ENNReal.ofReal (referenceUV_steinerEdgeWeight 0 x (rgIntegerDisplacement z)) *
        ‖(jetF54SamplingKernel G).kernel G.shell 0
          (x - rgIntegerDisplacement z)‖ₑ) ≤ ENNReal.ofReal B0 := fun x =>
    hrowS 0 le_rfl (by positivity) x
  have hExp : Real.sqrt L * 0 ≤ κBase := by
    have : 0 < κBase := by positivity
    simpa using this.le
  have hJet : (0 : ℝ) * Real.sqrt σ ≤ 2 * 0 := by simp
  refine ⟨d * (packet7C3Parameters G).discriminant, by positivity, ?_⟩
  intro g hg
  have hu : ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ ≤ d := by
    have hgn : ‖g‖ < d * (packet7C3Parameters G).discriminant := mem_ball_zero_iff.mp hg
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hdisc.le, div_le_iff₀ hdisc]
    exact hgn.le
  have hbareBound := markedUVRead_normAt_le_of_degreeTwo G (markedUVBare G w)
    (fun f β => (markedUVBare_pinned G w f β).1) (fun f β => (markedUVBare_pinned G w f β).2)
    0 κBase 0 σ 1 L le_rfl le_rfl hσ.le hL hChart hExp hJet (ENNReal.ofReal B0)
    ENNReal.ofReal_ne_top hrow _ (fun f β => markedUVBare_mass G w κBase f β)
  have hordBound := markedUVOrders_normAt_tsum_le G w (g / ((packet7C3Parameters G).discriminant : ℂ))
    0 κBase 0 1 L B0 a Cm le_rfl le_rfl hL hChart hExp hJet hB0 zero_le_one hrow ha (hMass _ hu)
  refine ⟨hbareBound.trans_lt ?_, hordBound.trans_lt ?_⟩
  · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by simp) ?_)
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top) (ENNReal.mul_lt_top (by simp) ?_)
    exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ENNReal.ofReal_lt_top) (by simp)) ENNReal.ofReal_lt_top

/-- **Exact momentum support of the raw marked seed.**  For all small couplings the marked seed
`markedUVRaw G g w` has exact momentum support on the carrier of shell zero: the bare contact and
the order families are flavor neutral, finite and pinned at the marked slot, and the sum over the
orders is jointly absolutely summable. -/
theorem markedUVRaw_exactMomentumSupport (G : AdaptedInfraredCutoffData) (w : ℤˣ) :
    ∃ d : ℝ, 0 < d ∧ ∀ g ∈ Metric.ball (0 : ℂ) d,
      (markedUVRaw G g w).ExactMomentumSupport (jetEnlargedSamplingRadius G 0) := by
  obtain ⟨d, hd, hfin⟩ := markedUVRaw_pieces_normAt_lt_top G w
  refine ⟨d, hd, fun g hg => ?_⟩
  obtain ⟨hbare, hord⟩ := hfin g hg
  have hσ : 0 < infraredScale G.shell 0 := div_pos G.shell.dStar.property (by positivity)
  rw [markedUVRaw_eq_bare_add]
  refine JetKernel.ExactMomentumSupport.add
    (markedUVRead_exactMomentumSupport G _ (fun f β => (markedUVBare_pinned G w f β).1)
      (fun f β => (markedUVBare_pinned G w f β).2) (markedUVBare_referenceFlavorNeutral G w))
    (JetKernel.ExactMomentumSupport.tsum_of_sum_normAt_lt_top _ le_rfl zero_lt_one hσ
      (fun r => markedUVRead_exactMomentumSupport G _
        (fun f β => (markedUVOrderMeasures_pinned G w _ r f β).1)
        (fun f β => (markedUVOrderMeasures_pinned G w _ r f β).2)
        (markedUVOrderMeasures_referenceFlavorNeutral G w _ r)) hord)
    hbare ((JetKernel.tsum_normAt_le _ 0 1 _).trans_lt hord) le_rfl zero_lt_one hσ

/-- The normalized selected marked endpoint has exact momentum support, for small couplings. -/
theorem packet7C3SelectedMarkedUVEndpoint_exactMomentumSupport
    (G : AdaptedInfraredCutoffData) (w : ℤˣ) :
    ∃ d : ℝ, 0 < d ∧ ∀ g ∈ Metric.ball (0 : ℂ) d,
      (packet7C3SelectedMarkedUVEndpoint G g w).ExactMomentumSupport
        (jetEnlargedSamplingRadius G 0) := by
  obtain ⟨d, hd, h⟩ := markedUVRaw_exactMomentumSupport G w
  exact ⟨d, hd, fun g hg => (h g hg).smul _⟩

end TiltedIsing.Impl.Reference.Packet7R1
