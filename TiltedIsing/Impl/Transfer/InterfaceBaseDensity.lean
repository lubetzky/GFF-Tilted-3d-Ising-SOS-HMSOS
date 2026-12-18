-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceBaseFieldCovariance
public import TiltedIsing.Impl.Transfer.InterfaceStationarityReduction
public import TiltedIsing.Impl.Transfer.InterfaceJointEncoderProbability
public import TiltedIsing.Impl.Transfer.InterfaceTheoremConditional
public import TiltedIsing.Impl.Transfer.CoordinateMatrix
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitSectorWitness

/-! # The orientation densities of the actual joint law and of its local limit

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (cf. "Conditioning preserves diagonal local convergence because `A_3(o)` is a cylinder event with probability tending to `ρ₃>0`", the proof of `lem:physical-reconstruction`) and  (`eq:physical-coordinate-matrix`:
the face densities `ρ = (θ₁, θ₂, 1)/(1+θ₁+θ₂)`), together with the orientation counts of a torus tiling
of the physical sector, the proof of Proposition 4.11 [`prop:exact-sector`]; §3.3.5 [`sec:interface-perturbations`].

The contract `InterfaceDecodingStatementLargeBeta` assumes `0 < μJ(A₃(o))` and nothing about the other two
orientations.  This file derives all three densities from the actual finite-volume law.

* The marginal of the actual joint law `P_n` (`interfaceJointLaw`) on the base field is invariant under all
  reindexings of the sites.  This needs only the covariance of the BASE component of the encoder
  (`interfaceJointBaseField_translate`, proved) and the invariance of the weights
  (`interfaceDiagonalTranslate_weight`); the covariance of the surface component, which is the content of
  the translation tower, is not used (`interfaceJointMeasure_baseEvent_shift`).
* Every tiling of the physical sector has exactly `n Θ₁`, `n Θ₂`, `n²` lozenges of the three orientations
  (`hmsosGammaCompatible_iff_orientationCounts`).  Summing the shift-invariant masses over a set of
  representatives of the torus gives `P_n(base(0) = i) = (n Θ_i or n²)/N₀`
  (`interfaceJointMeasure_baseEvent_zero`).
* In the limit, `μJ(base(0) = i) = physicalFaceDensities θ₁ θ₂ i > 0` for the three orientations
  (`interfaceBaseDensity_limit`).

Source: Proposition 6.19 [`prop:physical-interface-law`], Corollary 6.14 [`cor:history-joint-diagonal`]
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], `eq:physical-coordinate-matrix`.  Lean: `interfaceBaseDensity_limit`: for every
perturbation `U` there is `β₀` such that for `β ≥ β₀`, slopes `θ₁, θ₂ > 0`, every admissible winding
sequence `Θ` and every local limit `μJ` of the actual joint laws, `μJ{base(0) = i} = ρᵢ(θ₁, θ₂)`.  The
premise is local convergence only (`InterfaceJointConvergesLocally`); no stationarity or mixing of the
limit is used.  Constants: `β₀` depends on `U` only.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- The event that the base orientation at the site `x` is `i`. -/
def interfaceBaseEvent (x : ℤ × ℤ) (i : Fin 3) : Set InterfaceJointLimitConfiguration :=
  {c | c.2 x = i}

theorem measurableSet_interfaceBaseEvent (x : ℤ × ℤ) (i : Fin 3) :
    MeasurableSet (interfaceBaseEvent x i) := by
  have hf : Measurable (fun config : InterfaceJointLimitConfiguration => config.2 x) :=
    (measurable_pi_apply x).comp measurable_snd
  exact hf (measurableSet_singleton i)

/-- **Covariance of the BASE component of the encoder** (the second component of
`interfaceEncoderTranslationCovariant_of_surface`; unconditional). -/
theorem interfaceDiagonalEncode_snd_translate {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (v : ℤ × ℤ) (D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂) :
    (interfaceDiagonalEncode U β (interfaceHorizontalTranslate n Θ₁ Θ₂ v D)).2 =
      (interfaceJointLimitShift v (interfaceDiagonalEncode U β D)).2 := by
  funext x
  have hb := interfaceJointBaseField_translate (-v.1, -v.2, 0) D (x + v)
  have hx : x + v + diagProj ((-v.1, -v.2, 0) : Cube) = x := by
    ext <;> simp [diagProj]
  rw [hx] at hb
  exact hb

/-- **The base marginal of the diagonal history law is invariant under reindexing of sites**: the mass of
the base event at `x` equals that at the origin. -/
theorem interfaceJointMeasure_baseEvent_shift {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ))
    (hZ : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      interfaceCompleteHistoryNormalizer U β hn M ≠ 0 ∧
        interfaceCompleteHistoryNormalizer U β hn M ≠ ∞)
    (x : ℤ × ℤ) (i : Fin 3) :
    interfaceJointMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn (interfaceBaseEvent x i) =
      interfaceJointMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn (interfaceBaseEvent 0 i) := by
  rw [interfaceJointMeasure_apply_diagonal U β hn hZ _ (measurableSet_interfaceBaseEvent x i),
    interfaceJointMeasure_apply_diagonal U β hn hZ _ (measurableSet_interfaceBaseEvent 0 i)]
  congr 1
  rw [← (interfaceHorizontalTranslate n Θ₁ Θ₂ (-x)).tsum_eq
    (fun D => if interfaceDiagonalEncode U β D ∈ interfaceBaseEvent x i then
      physicalInterfaceDiagonalHistoryWeight U β hn D else 0)]
  refine tsum_congr fun D => ?_
  have hw := interfaceDiagonalTranslate_weight U β hn (-(-x).1, -(-x).2, 0) D
  change physicalInterfaceDiagonalHistoryWeight U β hn
    (interfaceHorizontalTranslate n Θ₁ Θ₂ (-x) D) = _ at hw
  have hb := congrFun (interfaceDiagonalEncode_snd_translate U β (-x) D) x
  have h0 : (interfaceJointLimitShift (-x) (interfaceDiagonalEncode U β D)).2 x =
      (interfaceDiagonalEncode U β D).2 0 := by
    simp [interfaceJointLimitShift]
  simp only [interfaceBaseEvent, Set.mem_setOf_eq]
  rw [hw, hb, h0]

/-- The base field of a physical tiling at the site `x` is the orientation of its black triangle over the
class of `x` in the torus. -/
theorem interfaceJointBaseField_eq_orientation (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (x : ℤ × ℤ) :
    interfaceJointBaseField M x = M.1.orientation (QuotientAddGroup.mk x, true) := rfl

/-- **The orientation count over a set of representatives of the torus**: for every diagonal history, the
number of representatives `x` of the torus classes whose base orientation is `i` is the orientation count
of the physical sector. -/
theorem interfaceDiagonalEncode_count [Fintype (DiagonalTorus n Θ₁ Θ₂)] {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) (D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂)
    (i : Fin 3) :
    (Finset.univ.filter fun p : DiagonalTorus n Θ₁ Θ₂ =>
      (interfaceDiagonalEncode U β D).2 (Quotient.out p) = i).card =
      physicalTorusOrientationCounts n Θ₁ Θ₂ i := by
  have hcount := (hmsosGammaCompatible_iff_orientationCounts n Θ₁ Θ₂ D.1.1).mp D.1.2 i
  rw [← hcount]
  unfold lozengeCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
  change D.1.1.orientation (QuotientAddGroup.mk (Quotient.out p), true) = i ↔ _
  rw [show (QuotientAddGroup.mk (Quotient.out p) : DiagonalTorus n Θ₁ Θ₂) = p from
    QuotientAddGroup.out_eq' p]

/-- **The mass of the origin base event, exactly**: `N₀ · P_n(base(0) = i) = (n Θ₁, n Θ₂, n²)ᵢ`, where `N₀`
is the number of sites of the torus. -/
theorem interfaceJointMeasure_baseEvent_count {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ))
    (hZ : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      interfaceCompleteHistoryNormalizer U β hn M ≠ 0 ∧
        interfaceCompleteHistoryNormalizer U β hn M ≠ ∞)
    (hP : IsProbabilityMeasure (interfaceJointMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn))
    (i : Fin 3) :
    (torusArea n Θ₁ Θ₂ : ℝ≥0∞) *
        interfaceJointMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn (interfaceBaseEvent 0 i) =
      (physicalTorusOrientationCounts n Θ₁ Θ₂ i : ℝ≥0∞) := by
  haveI : Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  set μ := interfaceJointMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn with hμ
  set Z := (physicalInterfaceDiagonalHistoryPartitionENN (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn)
    with hZdef
  have hcard : (torusArea n Θ₁ Θ₂ : ℝ≥0∞) = ∑ _p : DiagonalTorus n Θ₁ Θ₂, (1 : ℝ≥0∞) := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      diagonalTorus_card, nsmul_eq_mul, mul_one]
  have hshift : ∀ p : DiagonalTorus n Θ₁ Θ₂,
      μ (interfaceBaseEvent (Quotient.out p) i) = μ (interfaceBaseEvent 0 i) := fun p =>
    interfaceJointMeasure_baseEvent_shift U β hn hZ _ i
  have h1 : (torusArea n Θ₁ Θ₂ : ℝ≥0∞) * μ (interfaceBaseEvent 0 i) =
      ∑ p : DiagonalTorus n Θ₁ Θ₂, μ (interfaceBaseEvent (Quotient.out p) i) := by
    rw [hcard, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by rw [hshift p, one_mul]
  have h2 : ∀ p : DiagonalTorus n Θ₁ Θ₂, μ (interfaceBaseEvent (Quotient.out p) i) =
      Z⁻¹ * ∑' D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂,
        if interfaceDiagonalEncode U β D ∈ interfaceBaseEvent (Quotient.out p) i then
          physicalInterfaceDiagonalHistoryWeight U β hn D else 0 := fun p =>
    interfaceJointMeasure_apply_diagonal U β hn hZ _ (measurableSet_interfaceBaseEvent _ i)
  have h3 : ∀ D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂,
      ∑ p : DiagonalTorus n Θ₁ Θ₂,
        (if interfaceDiagonalEncode U β D ∈ interfaceBaseEvent (Quotient.out p) i then
          physicalInterfaceDiagonalHistoryWeight U β hn D else 0) =
      (physicalTorusOrientationCounts n Θ₁ Θ₂ i : ℝ≥0∞) *
        physicalInterfaceDiagonalHistoryWeight U β hn D := by
    intro D
    rw [← interfaceDiagonalEncode_count U β D i, ← Finset.sum_filter]
    simp only [interfaceBaseEvent, Set.mem_setOf_eq]
    rw [Finset.sum_const, nsmul_eq_mul]
  have huniv : Z⁻¹ * ∑' D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂,
      physicalInterfaceDiagonalHistoryWeight U β hn D = 1 := by
    have := interfaceJointMeasure_apply_diagonal U β hn hZ Set.univ MeasurableSet.univ
    simp only [Set.mem_univ, if_true] at this
    rw [← this]
    exact hP.measure_univ
  rw [h1]
  simp_rw [h2]
  rw [← Finset.mul_sum]
  have h4 : ∑ p : DiagonalTorus n Θ₁ Θ₂, ∑' D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂,
      (if interfaceDiagonalEncode U β D ∈ interfaceBaseEvent (Quotient.out p) i then
        physicalInterfaceDiagonalHistoryWeight U β hn D else 0) =
      (physicalTorusOrientationCounts n Θ₁ Θ₂ i : ℝ≥0∞) *
        ∑' D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂,
          physicalInterfaceDiagonalHistoryWeight U β hn D := by
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    simp_rw [h3]
    rw [ENNReal.tsum_mul_left]
  rw [h4, ← mul_assoc, mul_comm Z⁻¹, mul_assoc, huniv, mul_one]

/-- **The exact orientation densities of the actual joint law** (`3 ≤ n`, `β ≥ β₀`):
`P_n(base(0) = i) = (n Θ₁, n Θ₂, n²)ᵢ / N₀`, `N₀ = n (n + Θ₁ + Θ₂)`. -/
theorem interfaceJointLaw_baseEvent_zero {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+) (hn : 3 ≤ (n : ℕ))
      (i : Fin 3),
      (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration).real
          (interfaceBaseEvent 0 i) =
        (physicalTorusOrientationCounts n (Θ n).1 (Θ n).2 i : ℝ) /
          (torusArea n (Θ n).1 (Θ n).2 : ℝ) := by
  obtain ⟨β₁, hβ₁⟩ := interfaceJointLaw_coe_of_large_beta U
  obtain ⟨β₂, hβ₂⟩ := interfacePerturbedPrimitiveLaw_of_positive_budget U
  refine ⟨max β₁ β₂, fun β hβ θ₁ θ₂ Θ n hn i => ?_⟩
  have hZ : ∀ M : RootingVolumeTorusTiling n (Θ n).1 (Θ n).2,
      interfaceCompleteHistoryNormalizer U β hn M ≠ 0 ∧
        interfaceCompleteHistoryNormalizer U β hn M ≠ ∞ := fun M =>
    let h := hβ₂ β ((le_max_right _ _).trans hβ) (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) hn M.1 M.2
    ⟨h.1, h.2.1⟩
  have hcoe := hβ₁ β ((le_max_left _ _).trans hβ) θ₁ θ₂ Θ n hn
  have hP : IsProbabilityMeasure (interfaceJointMeasure (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) U β hn) := by
    rw [← hcoe]
    infer_instance
  have hc := interfaceJointMeasure_baseEvent_count U β hn hZ hP i
  have harea : (0 : ℝ) < (torusArea n (Θ n).1 (Θ n).2 : ℝ) := by
    have : 0 < torusArea n (Θ n).1 (Θ n).2 := by
      unfold torusArea
      have := n.pos
      have := (Θ n).1.pos
      have := (Θ n).2.pos
      positivity
    exact_mod_cast this
  rw [hcoe, Measure.real, eq_div_iff harea.ne']
  have hfin : interfaceJointMeasure (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) U β hn
      (interfaceBaseEvent 0 i) ≠ ∞ := measure_ne_top _ _
  have := congrArg ENNReal.toReal hc
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at this
  linarith

/-- The orientation densities of the torus with winding `(Θ₁, Θ₂)`, as ratios of the windings to `n`. -/
theorem physicalTorusOrientationCounts_div (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :
    (physicalTorusOrientationCounts n Θ₁ Θ₂ i : ℝ) / (torusArea n Θ₁ Θ₂ : ℝ) =
      physicalFaceDensities (((Θ₁ : ℕ) : ℝ) / ((n : ℕ) : ℝ)) (((Θ₂ : ℕ) : ℝ) / ((n : ℕ) : ℝ)) i := by
  have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have h1 : (0 : ℝ) < ((Θ₁ : ℕ) : ℝ) := by exact_mod_cast Θ₁.pos
  have h2 : (0 : ℝ) < ((Θ₂ : ℕ) : ℝ) := by exact_mod_cast Θ₂.pos
  fin_cases i <;>
    simp [physicalTorusOrientationCounts, torusArea, physicalFaceDensities] <;>
    field_simp

/-- The densities `physicalFaceDensities` are positive for positive slopes. -/
theorem physicalFaceDensities_pos {θ₁ θ₂ : ℝ} (h₁ : 0 < θ₁) (h₂ : 0 < θ₂) (i : Fin 3) :
    0 < physicalFaceDensities θ₁ θ₂ i := by
  have hden : 0 < 1 + θ₁ + θ₂ := by linarith
  fin_cases i <;> simp [physicalFaceDensities] <;> positivity

/-- The unique surface window over the empty set of sites. -/
def interfaceEmptyWindow : ((∅ : Finset (ℤ × ℤ)) → InterfaceJointLimitSurface) :=
  fun a => isEmptyElim a

/-- The base event at the origin as a window preimage. -/
theorem interfaceBaseEvent_eq_window (i : Fin 3) :
    interfaceBaseEvent 0 i =
      jointLimitProjection (V := InterfaceJointLimitBase) (W := InterfaceJointLimitSurface)
        (∅ : Finset (ℤ × ℤ)) {0} ⁻¹'
        {((interfaceEmptyWindow : ((∅ : Finset (ℤ × ℤ)) → InterfaceJointLimitSurface)),
          (fun _ => i : (({0} : Finset (ℤ × ℤ))) → InterfaceJointLimitBase))} := by
  ext c
  simp only [interfaceBaseEvent, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff,
    jointLimitProjection, Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨funext fun a => isEmptyElim a, funext fun a => by
      obtain ⟨a, ha⟩ := a
      rw [Finset.mem_singleton] at ha
      subst ha
      exact h⟩
  · rintro ⟨-, h⟩
    exact congrFun h ⟨0, Finset.mem_singleton_self 0⟩

/-- **The orientation densities of the local limit (the contract gap of the decoding step)**: for a local
limit `μJ` of the actual joint laws at an admissible winding sequence with positive slopes, the base event at
the origin has mass `ρᵢ = physicalFaceDensities θ₁ θ₂ i`, which is positive for all three orientations. -/
theorem interfaceBaseDensity_limit {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (θ₁ θ₂ : ℝ), 0 < θ₁ → 0 < θ₂ →
      ∀ Θ : ℕ+ → ℕ+ × ℕ+, TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ →
      ∀ μJ : ProbabilityMeasure InterfaceJointLimitConfiguration,
        InterfaceJointConvergesLocally
          (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration))
          (μJ : Measure InterfaceJointLimitConfiguration) →
        ∀ i : Fin 3, (μJ : Measure InterfaceJointLimitConfiguration).real (interfaceBaseEvent 0 i) =
          physicalFaceDensities θ₁ θ₂ i := by
  obtain ⟨β₀, hβ₀⟩ := interfaceJointLaw_baseEvent_zero U
  refine ⟨β₀, fun β hβ θ₁ θ₂ h₁ h₂ Θ hΘ μJ hconv i => ?_⟩
  set P := fun n : ℕ+ => (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration)
    with hPdef
  have hw := hconv ∅ {0} (((interfaceEmptyWindow : ((∅ : Finset (ℤ × ℤ)) → InterfaceJointLimitSurface)),
    (fun _ => i : (({0} : Finset (ℤ × ℤ))) → InterfaceJointLimitBase)))
  have hmap : ∀ Q : Measure InterfaceJointLimitConfiguration,
      jointLimitWindowLaw Q ∅ {0} {(((interfaceEmptyWindow : ((∅ : Finset (ℤ × ℤ)) →
        InterfaceJointLimitSurface)), (fun _ => i : (({0} : Finset (ℤ × ℤ))) →
          InterfaceJointLimitBase)))} = Q (interfaceBaseEvent 0 i) := by
    intro Q
    rw [interfaceBaseEvent_eq_window, jointLimitWindowLaw,
      Measure.map_apply (jointLimitProjection_measurable _ _) (measurableSet_singleton _)]
  simp only [hmap] at hw
  have hreal : Tendsto (fun n => (P n).real (interfaceBaseEvent 0 i)) atTop
      (𝓝 ((μJ : Measure InterfaceJointLimitConfiguration).real (interfaceBaseEvent 0 i))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hw
  -- the finite-volume values converge to the face density
  have hlim : Tendsto (fun n : ℕ+ => (P n).real (interfaceBaseEvent 0 i)) atTop
      (𝓝 (physicalFaceDensities θ₁ θ₂ i)) := by
    have hden : Tendsto (fun n : ℕ+ => physicalFaceDensities
        ((((Θ n).1 : ℕ) : ℝ) / ((n : ℕ) : ℝ)) ((((Θ n).2 : ℕ) : ℝ) / ((n : ℕ) : ℝ)) i) atTop
        (𝓝 (physicalFaceDensities θ₁ θ₂ i)) := by
      have hden' : (1 + θ₁ + θ₂) ≠ 0 := by positivity
      have e : ∀ a b : ℝ, physicalFaceDensities a b i =
          (![a, b, 1] i) / (1 + a + b) := by
        intro a b
        fin_cases i <;> simp [physicalFaceDensities]
      simp_rw [e]
      have hnum : Tendsto (fun n : ℕ+ => (![((((Θ n).1 : ℕ) : ℝ) / ((n : ℕ) : ℝ)),
          ((((Θ n).2 : ℕ) : ℝ) / ((n : ℕ) : ℝ)), 1] : Fin 3 → ℝ) i) atTop
          (𝓝 (![θ₁, θ₂, 1] i)) := by
        fin_cases i
        · simpa using hΘ.1
        · simpa using hΘ.2
        · simpa using tendsto_const_nhds
      exact hnum.div ((tendsto_const_nhds.add hΘ.1).add hΘ.2) hden'
    refine hden.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ+)] with n hn
    have hn3 : 3 ≤ (n : ℕ) := by exact_mod_cast hn
    rw [← physicalTorusOrientationCounts_div, hβ₀ β hβ θ₁ θ₂ Θ n hn3 i]
  exact tendsto_nhds_unique hreal hlim

end

end TiltedIsing.Impl.Transfer

end
