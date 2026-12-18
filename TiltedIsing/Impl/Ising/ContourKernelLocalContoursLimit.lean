-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelLocalContoursEstimates
public import TiltedIsing.Impl.Probability.JointLimit

import Mathlib.Tactic

/-! # Local exhaustion limits for contour coordinates

The finite contour configuration on each coordinate window converges along the explicit
height exhaustion (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

namespace TiltedIsing.Impl.Ising

private instance contourLimitCube_countable : Countable Cube := by
  dsimp [Cube]
  infer_instance

private instance contourLimitCubeClass_countable (L : AddSubgroup Cube) :
    Countable (CubeClass L) :=
  QuotientAddGroup.mk_surjective.countable

private instance contourLimitPlaquette_countable (L : AddSubgroup Cube) :
    Countable (Plaquette L) := by infer_instance

private instance contourLimitFinsetPlaquette_countable (L : AddSubgroup Cube) :
    Countable (Finset (Plaquette L)) := by infer_instance

private instance contourLimitCarrier_countable (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    Countable (MatchingSectorContour n Θ₁ Θ₂ M) := by
  unfold MatchingSectorContour MatchingCylinder.Contour MatchingCylinder.IsContour
  infer_instance

/-- The full contour indicator field of a finite compatible gas family. -/
@[expose] def matchingSectorContourFamilyIndicatorField
    {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (F : Finset (Contour L height)) : Contour L height → Bool :=
  fun γ => decide (γ ∈ F)

/-- The full contour indicator field under a finite cutoff gas. -/
@[expose] def matchingSectorCutoffContourFieldPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    PMF (MatchingSectorContour n Θ₁ Θ₂ M → Bool) := by
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := contourBoltzmannActivity β
  exact (lawPMF (finiteLaw (G := G) z
    (matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference))).map
      (fun F => matchingSectorContourFamilyIndicatorField F.val.val)

/-- The full contour indicator law at a finite cutoff. -/
@[expose] def matchingSectorCutoffContourFieldMeasure
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    Measure (MatchingSectorContour n Θ₁ Θ₂ M → Bool) :=
  (matchingSectorCutoffContourFieldPMF β n Θ₁ Θ₂ M m reference).toMeasure

instance matchingSectorCutoffContourFieldMeasure_probability
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    IsProbabilityMeasure
      (matchingSectorCutoffContourFieldMeasure β n Θ₁ Θ₂ M m reference) := by
  unfold matchingSectorCutoffContourFieldMeasure
  infer_instance

/-- The restricted-gas law of the indicators on a finite contour window. -/
@[expose] def matchingSectorLocalContourWindowPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) (r : ℕ) : PMF (A → Bool) := by
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := contourBoltzmannActivity β
  let U := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference
    (contourWindowRootCubes A) r
  exact contourGasIndicatorWindowPMF (ContourGas.finiteLaw (G := G) z U) A

/-- Probability measure version of the local restricted contour-window law. -/
@[expose] def matchingSectorLocalContourWindowMeasure
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) (r : ℕ) : Measure (A → Bool) :=
  (matchingSectorLocalContourWindowPMF β n Θ₁ Θ₂ M reference A r).toMeasure

instance matchingSectorLocalContourWindowMeasure_probability
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) (r : ℕ) :
    IsProbabilityMeasure
      (matchingSectorLocalContourWindowMeasure β n Θ₁ Θ₂ M reference A r) := by
  classical
  letI : Fintype A := Fintype.ofFinite _
  letI : MeasurableSpace (A → Bool) := MeasurableSpace.pi
  unfold matchingSectorLocalContourWindowMeasure matchingSectorLocalContourWindowPMF
  exact PMF.toMeasure.isProbabilityMeasure _

/-- Restricting the full finite-cutoff field to a finite contour window gives the finite
observable law used by the switching estimate. -/
theorem matchingSectorCutoffContourFieldMeasure_window
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
    (matchingSectorCutoffContourFieldMeasure β n Θ₁ Θ₂ M m reference).map
        (fun f => A.restrict f) =
      (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure := by
  classical
  letI : Fintype A := Fintype.ofFinite _
  let hrestr : Measurable (fun f : MatchingSectorContour n Θ₁ Θ₂ M → Bool => A.restrict f) := by
    refine measurable_pi_iff.mpr ?_
    intro γ
    exact measurable_pi_apply γ.1
  rw [matchingSectorCutoffContourFieldMeasure, PMF.toMeasure_map _ _ hrestr]
  unfold matchingSectorCutoffContourFieldPMF matchingSectorCutoffContourWindowPMF
    contourGasIndicatorWindowPMF finiteGasObservablePMF
  apply congrArg PMF.toMeasure
  rw [PMF.map_comp]
  congr 1
  funext F γ
  simp [matchingSectorContourFamilyIndicatorField, contourFamilyIndicatorWindow]
  exact Iff.rfl

/-- A fixed reference paired with the finite contour field and a one-point base. -/
@[expose] def matchingSectorCutoffContourJointMeasure
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    Measure ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool)) :=
  (matchingSectorCutoffContourFieldMeasure β n Θ₁ Θ₂ M m reference).map
    (fun f => (f, matchingSectorTrivialBase))

instance matchingSectorCutoffContourJointMeasure_probability
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    IsProbabilityMeasure
      (matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference) := by
  unfold matchingSectorCutoffContourJointMeasure
  infer_instance

/-- The cutoff contour-window conditional kernel over the one-point base. -/
@[expose] def matchingSectorCutoffContourWindowKernel
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
    Kernel (Empty → Bool) (A → Bool) :=
  Kernel.const _ ((matchingSectorCutoffContourWindowPMF
    β n Θ₁ Θ₂ M m reference A).toMeasure)

instance matchingSectorCutoffContourWindowKernel_markov
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
    IsMarkovKernel
      (matchingSectorCutoffContourWindowKernel β n Θ₁ Θ₂ M m reference A) := by
  unfold matchingSectorCutoffContourWindowKernel
  infer_instance

/-- The local restricted-gas contour-window kernel over the one-point base. -/
@[expose] def matchingSectorLocalContourWindowKernel
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) (r : ℕ) :
    Kernel (Empty → Bool) (A → Bool) :=
  Kernel.const _ (matchingSectorLocalContourWindowMeasure
    β n Θ₁ Θ₂ M reference A r)

instance matchingSectorLocalContourWindowKernel_markov
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) (r : ℕ) :
    IsMarkovKernel
      (matchingSectorLocalContourWindowKernel β n Θ₁ Θ₂ M reference A r) := by
  unfold matchingSectorLocalContourWindowKernel
  infer_instance

/-- The explicit finite cutoff joint law factors over the fixed empty base and its contour
window. This is the disintegration used to derive, rather than assume, the conditional-TV
estimate in `JointLimitHypotheses`. -/
theorem matchingSectorCutoffContourFactorization
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
    (matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference).map
        (fun p => (p.2, A.restrict p.1)) =
      ((matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference).map Prod.snd) ⊗ₘ
        matchingSectorCutoffContourWindowKernel β n Θ₁ Θ₂ M m reference A := by
  classical
  let field := matchingSectorCutoffContourFieldMeasure β n Θ₁ Θ₂ M m reference
  let base := matchingSectorTrivialBase
  have hrestr : Measurable
      (fun f : MatchingSectorContour n Θ₁ Θ₂ M → Bool => A.restrict f) := by
    refine measurable_pi_iff.mpr ?_
    intro γ
    exact measurable_pi_apply γ.1
  have hfieldWindow : field.map (fun f => A.restrict f) =
      (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure := by
    exact matchingSectorCutoffContourFieldMeasure_window β n Θ₁ Θ₂ M m reference A
  have hbase :
      (matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference).map Prod.snd =
        Measure.dirac base := by
    unfold matchingSectorCutoffContourJointMeasure
    rw [Measure.map_map measurable_snd measurable_prodMk_right]
    simp [base, Function.comp_def]
  have hwindow :
      (matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference).map
        (fun p => (p.2, A.restrict p.1)) =
          (Measure.dirac base).prod
            (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure := by
    unfold matchingSectorCutoffContourJointMeasure
    calc
      Measure.map (fun p => (p.2, A.restrict p.1))
          (Measure.map (fun f => (f, base)) field) =
          Measure.map (fun f => (base, A.restrict f)) field := by
        calc
          _ = Measure.map ((fun p => (p.2, A.restrict p.1)) ∘ (fun f => (f, base))) field :=
            Measure.map_map
              (Measurable.prodMk measurable_snd (hrestr.comp measurable_fst))
              measurable_prodMk_right
          _ = _ := by rfl
      _ = (Measure.map (fun f => A.restrict f) field).map (Prod.mk base) := by
        simpa only [Function.comp_def] using
          (Measure.map_map measurable_prodMk_left hrestr).symm
      _ = (Measure.dirac base).prod
          (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure := by
        rw [hfieldWindow, Measure.dirac_prod]
  calc
    _ = (Measure.dirac base).prod
          (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure := by
      simpa [base] using hwindow
    _ = ((matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference).map Prod.snd) ⊗ₘ
          matchingSectorCutoffContourWindowKernel β n Θ₁ Θ₂ M m reference A := by
      rw [hbase]
      simp [matchingSectorCutoffContourWindowKernel, Measure.compProd_const]

/-- The countable-window hypotheses for the explicit finite-height contour-field exhaustion.
The conditional comparison and the vanishing radius error are proved from the common restricted
gas estimate above, rather than stored as assumptions. -/
noncomputable def matchingSectorContourConcreteJointLimitHypotheses
    (β β₀ C c : ℝ) (hβ₀ : 0 < β₀) (hC : 0 < C) (hc : 0 < c)
    (hβ : β₀ ≤ β) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    [Countable (MatchingSectorContour n Θ₁ Θ₂ M)]
    (hwindow : ∀ (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) (r m : ℕ),
      matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference
        (contourWindowRootCubes A) r ⊆
          matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference →
      jointLimitTV
        (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
        (matchingSectorLocalContourWindowMeasure β n Θ₁ Θ₂ M reference A r) ≤
          ((2 : ℝ) ^ A.card) *
            (C * ((contourWindowRootCubes A).card : ℝ) *
              Real.exp (-c * β * (r : ℝ)))) :
    JointLimitHypotheses Empty (MatchingSectorContour n Θ₁ Θ₂ M) Bool Bool := by
  classical
  let P : ℕ → Measure
      ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool)) :=
    fun m => matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference
  let localKernel : (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) →
      ℕ → Kernel (↑(∅ : Finset Empty) → Bool) (A → Bool) :=
    fun A r => Kernel.const _
      (matchingSectorLocalContourWindowMeasure β n Θ₁ Θ₂ M reference A r)
  let δ : Finset (MatchingSectorContour n Θ₁ Θ₂ M) → ℕ → ℝ :=
    fun A r => (2 : ℝ) ^ A.card *
      (C * ((contourWindowRootCubes A).card : ℝ) *
        Real.exp (-c * β * (r : ℝ)))
  refine {
    P := P
    probability := fun m => matchingSectorCutoffContourJointMeasure_probability
      β n Θ₁ Θ₂ M m reference
    baseLimit := Measure.dirac matchingSectorTrivialBase
    baseProbability := by infer_instance
    baseConverges := ?_
    B := fun _ _ => ∅
    K := localKernel
    markov := by
      intro A r
      infer_instance
    delta := δ
    delta_zero := ?_
    annealed := ?_ }
  · intro C₀ η
    have hC₀empty : C₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro i hi
      cases i)
    subst C₀
    have hseq : (fun m => P m
        {p | ∀ i ∈ (∅ : Finset Empty), p.2 i = η i}) = fun _ => (1 : ℝ≥0∞) := by
      funext m
      simp [P]
    have hlimit : (Measure.dirac matchingSectorTrivialBase)
        {φ | ∀ i ∈ (∅ : Finset Empty), φ i = η i} = 1 := by simp
    rw [hseq, hlimit]
    exact tendsto_const_nhds
  · intro A
    let D : ℝ := (2 : ℝ) ^ A.card *
      (C * ((contourWindowRootCubes A).card : ℝ))
    let q : ℝ := c * β
    have hq : 0 < q := mul_pos hc (lt_of_lt_of_le hβ₀ hβ)
    have hlinear : Tendsto (fun r : ℕ => q * (r : ℝ)) atTop atTop := by
      simpa [q] using (tendsto_natCast_atTop_atTop.const_mul_atTop hq)
    have hexp : Tendsto (fun r : ℕ => Real.exp (-q * (r : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hlinear
    have heq : (fun r : ℕ => δ A r) =
        fun r : ℕ => D * Real.exp (-q * (r : ℝ)) := by
      funext r
      simp only [δ, D, q]
      ring
    change Tendsto (fun r => δ A r) atTop (𝓝 0)
    rw [heq]
    simpa using hexp.const_mul D
  · intro A r ε hε
    obtain ⟨m₀, hm₀, hlocal⟩ :=
      matchingSectorFixedInterfaceLocalContours_eventually_subset
        n Θ₁ Θ₂ M reference (contourWindowRootCubes A) r
    filter_upwards [eventually_atTop.2 ⟨m₀, fun m hm => hm⟩] with m hm
    letI : IsProbabilityMeasure (P m) := by
      simpa [P] using matchingSectorCutoffContourJointMeasure_probability
        β n Θ₁ Θ₂ M m reference
    let cutoffKernel := matchingSectorCutoffContourWindowKernel
      β n Θ₁ Θ₂ M m reference A
    let localK := localKernel A r
    let localBaseK : Kernel (Empty → Bool) (A → Bool) :=
      Kernel.const _ (matchingSectorLocalContourWindowMeasure β n Θ₁ Θ₂ M reference A r)
    have hfactor : (P m).map (fun p => (p.2, A.restrict p.1)) =
        ((P m).map Prod.snd) ⊗ₘ cutoffKernel := by
      simpa [P, cutoffKernel] using
        matchingSectorCutoffContourFactorization β n Θ₁ Θ₂ M m reference A
    have hid := jointLimitConditional_ae_eq_of_compProdFactorization
      (P m) A cutoffKernel hfactor
    have hid' : ∀ᵐ p ∂P m,
        jointLimitConditional (P m) A p.2 = cutoffKernel p.2 :=
      ae_of_ae_map measurable_snd.aemeasurable hid
    have htv : jointLimitTV
        (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
        (matchingSectorLocalContourWindowMeasure β n Θ₁ Θ₂ M reference A r) ≤ δ A r := by
      have h := hwindow A r m (hlocal.trans
        (matchingSectorFixedInterfaceCutoff_mono n Θ₁ Θ₂ M reference hm))
      simpa [δ] using h
    have hswitchBase : ∀ᵐ p ∂P m, jointLimitTV
        (jointLimitConditional (P m) A p.2) (localBaseK p.2) ≤ δ A r + ε := by
      filter_upwards [hid'] with p hp
      rw [hp]
      have hconst : jointLimitTV (cutoffKernel p.2) (localBaseK p.2) =
          jointLimitTV
            (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
            (matchingSectorLocalContourWindowMeasure β n Θ₁ Θ₂ M reference A r) := by
        simp [cutoffKernel, localBaseK, matchingSectorCutoffContourWindowKernel,
          Kernel.const_apply]
      rw [hconst]
      linarith
    have hmeas : Measurable (fun p :
        ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool)) =>
        jointLimitTV (jointLimitConditional (P m) A p.2) (localBaseK p.2)) := by
      exact (matchingSectorConcreteTV_kernel_measurable
        (jointLimitConditional (P m) A) localBaseK).comp measurable_snd
    have hint : Integrable (fun p :
        ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool)) =>
        jointLimitTV (jointLimitConditional (P m) A p.2) (localBaseK p.2)) (P m) := by
      apply Integrable.mono' (integrable_const (2 : ℝ)) hmeas.aestronglyMeasurable
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg
        (matchingSectorConcreteTV_nonneg _ _)]
      exact matchingSectorConcreteTV_le_two _ _
    change (∫ p, jointLimitTV (jointLimitConditional (P m) A p.2)
          (localBaseK p.2) ∂P m) ≤ δ A r + ε
    calc
      _ ≤ ∫ _p, δ A r + ε ∂P m :=
        integral_mono_ae hint (integrable_const _) hswitchBase
      _ = δ A r + ε := by simp

/-- The contour coordinate window converges to the restricted local gas in full total variation
once the common local gas is contained in the height cutoff. -/
theorem matchingSectorCutoffContourWindowTV_local_measure :
    ∃ β₀ B c : ℝ, 0 < β₀ ∧ 0 < B ∧ 0 < c ∧
      ∀ (β : ℝ), β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) (r m : ℕ),
          matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference
            (contourWindowRootCubes A) r ⊆
              matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference →
          jointLimitTV
            (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
            (matchingSectorLocalContourWindowMeasure β n Θ₁ Θ₂ M reference A r) ≤
              ((2 : ℝ) ^ A.card) *
                (B * ((contourWindowRootCubes A).card : ℝ) *
                  Real.exp (-c * β * (r : ℝ))) := by
  obtain ⟨β₀, B, hβ₀, hB, hbound⟩ := matchingSectorCutoffContourWindowTV_local
  refine ⟨β₀, B, 7 / 240, hβ₀, hB, by norm_num, ?_⟩
  intro β hβ n Θ₁ Θ₂ M reference A r m hlocal
  let U := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference
    (contourWindowRootCubes A) r
  have hTV := hbound β hβ n Θ₁ Θ₂ M reference A r m hlocal
  have hcutPMF : matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A =
      contourGasIndicatorWindowPMF
        (ContourGas.finiteLaw (G := cylinderContourGas
          (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M))
          (contourBoltzmannActivity β)
          (matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference)) A := by rfl
  have hlocalPMF : matchingSectorLocalContourWindowPMF β n Θ₁ Θ₂ M reference A r =
      contourGasIndicatorWindowPMF
        (ContourGas.finiteLaw (G := cylinderContourGas
          (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M))
          (contourBoltzmannActivity β) U) A := by rfl
  have hjoint : jointLimitTV
      (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
      (matchingSectorLocalContourWindowMeasure β n Θ₁ Θ₂ M reference A r) =
      contourGasIndicatorWindowTV
        (ContourGas.finiteLaw (G := cylinderContourGas
          (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M))
          (contourBoltzmannActivity β)
          (matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference))
        (ContourGas.finiteLaw (G := cylinderContourGas
          (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M))
          (contourBoltzmannActivity β) U) A := by
    classical
    rw [hcutPMF, matchingSectorLocalContourWindowMeasure, hlocalPMF]
    rfl
  rw [← hjoint] at hTV
  convert hTV using 1 <;> ring

/-- The explicit finite-height contour indicators have a unique local exhaustion limit. -/
theorem matchingSectorContourFieldLocalLimit_existsUnique
    : ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (β : ℝ), β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool),
          ∃! Q : Measure
            ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool)),
            IsProbabilityMeasure Q ∧ jointLimitLocally
              (fun m => matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference) Q := by
  classical
  obtain ⟨β₀, C, c, hβ₀, hC, hc, hwindowBound⟩ :=
    matchingSectorCutoffContourWindowTV_local_measure
  refine ⟨β₀, C, c, hβ₀, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M reference
  letI : Countable (MatchingSectorContour n Θ₁ Θ₂ M) :=
    contourLimitCarrier_countable n Θ₁ Θ₂ M
  have hwindow : ∀ (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) (r m : ℕ),
      matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference
        (contourWindowRootCubes A) r ⊆
          matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference →
      jointLimitTV
        (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
        (matchingSectorLocalContourWindowMeasure β n Θ₁ Θ₂ M reference A r) ≤
          ((2 : ℝ) ^ A.card) *
            (C * ((contourWindowRootCubes A).card : ℝ) *
              Real.exp (-c * β * (r : ℝ))) := by
    intro A r m hlocal
    exact hwindowBound β hβ n Θ₁ Θ₂ M reference A r m hlocal
  let D := matchingSectorContourConcreteJointLimitHypotheses
    β β₀ C c hβ₀ hC hc hβ n Θ₁ Θ₂ M reference hwindow
  exact (jointLimit_countableData D).1

/-- Every finite collection of contour coordinates converges in total variation to the
corresponding window of the unique contour-field limit. -/
theorem matchingSectorContourFieldLocalLimit_windowConverges
    (β β₀ C c : ℝ) (hβ₀ : 0 < β₀) (hC : 0 < C) (hc : 0 < c)
    (hβ : β₀ ≤ β) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (Q : Measure
      ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool)))
    (hQ : IsProbabilityMeasure Q)
    (hlocal : jointLimitLocally
      (fun m => matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference) Q)
    (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
    Tendsto (fun m => jointLimitTV
      (jointLimitWindowLaw
        (matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference) A ∅)
      (jointLimitWindowLaw Q A ∅)) atTop (𝓝 0) := by
  letI : Countable (MatchingSectorContour n Θ₁ Θ₂ M) :=
    contourLimitCarrier_countable n Θ₁ Θ₂ M
  letI : ∀ m, IsProbabilityMeasure
      (matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference) :=
    fun m => matchingSectorCutoffContourJointMeasure_probability β n Θ₁ Θ₂ M m reference
  letI : IsProbabilityMeasure Q := hQ
  exact jointLimitTV_of_locally
    (fun m => matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference)
    Q hlocal A ∅

/-- The empty auxiliary base means a contour-coordinate window is exactly the finite gas
indicator law paired with its unique empty configuration (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorCutoffContourJointWindow_eq
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
    jointLimitWindowLaw
        (matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference) A ∅ =
      (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure.map
        (fun η => (η, (∅ : Finset Empty).restrict matchingSectorTrivialBase)) := by
  classical
  letI : Fintype A := Fintype.ofFinite _
  let field := matchingSectorCutoffContourFieldMeasure β n Θ₁ Θ₂ M m reference
  let baseWindow := (∅ : Finset Empty).restrict matchingSectorTrivialBase
  have hwindow : field.map (fun f => A.restrict f) =
      (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure :=
    matchingSectorCutoffContourFieldMeasure_window β n Θ₁ Θ₂ M m reference A
  have hmap :
      (field.map (fun f => (A.restrict f, baseWindow))) =
        (field.map (fun f => A.restrict f)).map
          (fun η => (η, baseWindow)) := by
    have hf : Measurable (fun f : MatchingSectorContour n Θ₁ Θ₂ M → Bool => A.restrict f) :=
      Finset.measurable_restrict A
    have hg : Measurable (fun η : A → Bool => (η, baseWindow)) :=
      measurable_id.prodMk measurable_const
    rw [Measure.map_map hg hf]
    rfl
  calc
    _ = field.map (fun f => (A.restrict f, baseWindow)) := by
      change (field.map (fun f => (f, matchingSectorTrivialBase))).map
          (fun p => (A.restrict p.1, (∅ : Finset Empty).restrict p.2)) = _
      have hf : Measurable
          (fun f : MatchingSectorContour n Θ₁ Θ₂ M → Bool =>
            (f, matchingSectorTrivialBase)) := measurable_id.prodMk measurable_const
      have hg : Measurable
          (fun p : (MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool) =>
            (A.restrict p.1, (∅ : Finset Empty).restrict p.2)) := by
        exact ((Finset.measurable_restrict A).comp measurable_fst).prodMk
          ((Finset.measurable_restrict ∅).comp measurable_snd)
      rw [Measure.map_map hg hf]
      rfl
    _ = (field.map (fun f => A.restrict f)).map
          (fun η => (η, baseWindow)) := hmap
    _ = _ := by rw [hwindow]

/-- Events of contour occurrences in the paired finite window have the same probability as the
corresponding contour-indicator event (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorCutoffContourJointWindow_eventProbability_eq
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (P : MatchingSectorContour n Θ₁ Θ₂ M → Prop) :
    (jointLimitWindowLaw
      (matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference) A ∅).real
        {p | ∃ γ : A, P γ.val ∧ p.1 γ = true} =
    (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure.real
        {η | ∃ γ : A, P γ.val ∧ η γ = true} := by
  classical
  let baseWindow : (∅ : Finset Empty) → Bool :=
    (∅ : Finset Empty).restrict matchingSectorTrivialBase
  let f : (A → Bool) → ((A → Bool) × ((∅ : Finset Empty) → Bool)) :=
    fun η => (η, baseWindow)
  have hf : Measurable f := measurable_id.prodMk measurable_const
  have hE : MeasurableSet {p : (A → Bool) × ((∅ : Finset Empty) → Bool) |
      ∃ γ : A, P γ.val ∧ p.1 γ = true} := (Set.toFinite _).measurableSet
  rw [matchingSectorCutoffContourJointWindow_eq]
  change ENNReal.toReal
      ((Measure.map f
        (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure)
        {p | ∃ γ : A, P γ.val ∧ p.1 γ = true}) = _
  rw [Measure.map_apply hf hE]
  congr 1

end TiltedIsing.Impl.Ising
end
