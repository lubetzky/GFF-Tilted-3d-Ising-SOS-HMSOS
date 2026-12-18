-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelLocalContoursTail

import Mathlib.Tactic

/-! # Almost-sure finite fillings in the contour limit

The large-filling tail implies finite contour support through each cube in the local limit;
the filling geometry makes the bounded-mass part a finite local contour carrier
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl.Ising
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

namespace TiltedIsing.Impl.Ising

private instance contourSupportCube_countable : Countable Cube := by
  dsimp [Cube]
  infer_instance

private instance contourSupportCubeClass_countable (L : AddSubgroup Cube) :
    Countable (CubeClass L) := QuotientAddGroup.mk_surjective.countable

private instance contourSupportPlaquette_countable (L : AddSubgroup Cube) :
    Countable (Plaquette L) := by infer_instance

private instance contourSupportFinsetPlaquette_countable (L : AddSubgroup Cube) :
    Countable (Finset (Plaquette L)) := by infer_instance

private instance contourSupportCarrier_countable (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    Countable (MatchingSectorContour n Θ₁ Θ₂ M) := by
  unfold MatchingSectorContour MatchingCylinder.Contour MatchingCylinder.IsContour
  infer_instance

private theorem matchingSectorDistanceWithin_triangle_AE
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    {P : PeriodicHoneycombMatching L}
    {x y z : MatchingCylinderCube P} {r s : ℕ}
    (hxy : matchingCylinderDistanceWithin x y r)
    (hyz : matchingCylinderDistanceWithin y z s) :
    matchingCylinderDistanceWithin x z (r + s) :=
  contourWindowDistanceWithin_triangle hxy hyz

/-- Contours of bounded mass whose filling contains a fixed cube form a finite set.
The whole filling-contour region lies within `12m`; the enlarged contour hat adds one more
unit (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorSmallFillingContours_finite
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) (k : ℕ) :
    ({γ : MatchingSectorContour n Θ₁ Θ₂ M |
      MatchingCylinder.filling γ v = true ∧ MatchingCylinder.mass γ ≤ k} :
        Set (MatchingSectorContour n Θ₁ Θ₂ M)).Finite := by
  let A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) := {v}
  let r := 12 * k + 1
  have hsub :
      {γ : MatchingSectorContour n Θ₁ Θ₂ M |
        MatchingCylinder.filling γ v = true ∧ MatchingCylinder.mass γ ≤ k} ⊆
      matchingSectorLocalContours n Θ₁ Θ₂ M A r := by
    intro γ hγ
    change matchingSectorContourHat n Θ₁ Θ₂ M γ ⊆
      matchingSectorWindowNeighborhood n Θ₁ Θ₂ M A r
    intro x hx
    rcases hx with ⟨y, hy, hxy⟩
    have hv : v ∈ matchingCylinderContourRegion
        (matchingSectorGeometricContour n Θ₁ Θ₂ M γ) := Or.inl hγ.1
    have hdiam := matchingCylinderContourRegion_diameter n Θ₁ Θ₂ M
      (matchingSectorGeometricContour n Θ₁ Θ₂ M γ) y hy v hv
    have hdiam' : matchingCylinderDistanceWithin y v (12 * MatchingCylinder.mass γ) := by
      simpa only [matchingSectorGeometricContour_size] using hdiam
    have hdist := matchingSectorDistanceWithin_triangle_AE hxy hdiam'
    have hr : 1 + 12 * MatchingCylinder.mass γ ≤ 12 * k + 1 := by
      nlinarith [hγ.2]
    have hdist' : matchingCylinderDistanceWithin x v r := by
      exact matchingCylinderDistanceWithin_mono hdist (by dsimp [r]; omega)
    refine ⟨v, ?_, hdist'⟩
    simp [A]
  exact (matchingSectorLocalContours_finite n Θ₁ Θ₂ M A r).subset hsub

/-- The finite-filling parity reconstruction of a contour indicator field. It agrees with the
source object whenever only finitely many present contours fill the queried cube; the exceptional
infinite-support case is assigned the reference value. -/
@[expose] def matchingSectorLimitSpinFromContours
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (field : MatchingSectorContour n Θ₁ Θ₂ M → Bool) :
    CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool := fun v => by
  classical
  let S : Set (MatchingSectorContour n Θ₁ Θ₂ M) :=
    {γ | MatchingCylinder.filling γ v = true ∧ field γ = true}
  by_cases hS : S.Finite
  · exact Bool.xor (reference v)
      (decide (hS.toFinset.card % 2 = 1))
  · exact reference v

/-- Under finite contour support through each cube, the constructed spin field is exactly the
reference spin toggled by the parity of all contour fillings through that cube
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorLimitSpinFromContours_eq_parity
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (field : MatchingSectorContour n Θ₁ Θ₂ M → Bool)
    (hfinite : ∀ v, ({γ : MatchingSectorContour n Θ₁ Θ₂ M |
      MatchingCylinder.filling γ v = true ∧ field γ = true} :
        Set (MatchingSectorContour n Θ₁ Θ₂ M)).Finite) :
    ∀ v, matchingSectorLimitSpinFromContours M reference field v =
      Bool.xor (reference v)
        (decide ((hfinite v).toFinset.card % 2 = 1)) := by
  classical
  intro v
  simp [matchingSectorLimitSpinFromContours, hfinite v]

/-- The large-filling activity budget transfers to the contour-field exhaustion limit. The
countable union is taken over all contours that can fill the queried cube
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorContourFieldLocalLimit_largeFilling_probability_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (β : ℝ), 1000000 ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (Q : Measure
            ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool))),
          IsProbabilityMeasure Q →
          jointLimitLocally
            (fun m => matchingSectorCutoffContourJointMeasure
              β n Θ₁ Θ₂ M m reference) Q →
          ∀ (v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) (k : ℕ),
            Q {p | ∃ γ : MatchingSectorContour n Θ₁ Θ₂ M,
              MatchingCylinder.filling γ v = true ∧ k < MatchingCylinder.mass γ ∧
                p.1 γ = true} ≤
              ENNReal.ofReal (C * Real.exp (-c * (k : ℝ) * β)) := by
  obtain ⟨C, c, hC, hc, hactivity⟩ := matchingSectorFillingTailActivity_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M reference Q hQ hlocal v k
  let P : MatchingSectorContour n Θ₁ Θ₂ M → Prop := fun γ =>
    MatchingCylinder.filling γ v = true ∧ k < MatchingCylinder.mass γ
  let T : Set (MatchingSectorContour n Θ₁ Θ₂ M) := {γ | P γ}
  let Efull : Set
      ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool)) :=
    {p | ∃ γ, MatchingCylinder.filling γ v = true ∧
      k < MatchingCylinder.mass γ ∧ p.1 γ = true}
  letI : Countable (MatchingSectorContour n Θ₁ Θ₂ M) := by
    unfold MatchingSectorContour MatchingCylinder.Contour MatchingCylinder.IsContour
    infer_instance
  have hcoord : ∀ γ : T,
      Q {p | p.1 γ.1 = true} ≤
        (contourBoltzmannActivity β γ.1 : ENNReal) := by
    intro γ
    let A : Finset (MatchingSectorContour n Θ₁ Θ₂ M) := {γ.1}
    let E : Set ((A → Bool) × ((∅ : Finset Empty) → Bool)) :=
      {p | ∃ δ : A, P δ.val ∧ p.1 δ = true}
    let μ : ℕ → Measure ((A → Bool) × ((∅ : Finset Empty) → Bool)) :=
      fun m => jointLimitWindowLaw
        (matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference) A ∅
    let ν : Measure ((A → Bool) × ((∅ : Finset Empty) → Bool)) :=
      jointLimitWindowLaw Q A ∅
    let B : ℝ := (contourBoltzmannActivity β γ.1 : NNReal)
    have hTV : Tendsto (fun m => jointLimitTV (μ m) ν) atTop (𝓝 0) := by
      simpa [μ, ν] using
        matchingSectorContourFieldLocalLimit_windowConverges
          β 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by linarith)
          n Θ₁ Θ₂ M reference Q hQ hlocal A
    letI : Fintype A := Fintype.ofFinite _
    letI : MeasurableSpace (A → Bool) := MeasurableSpace.pi
    letI : MeasurableSpace ((∅ : Finset Empty) → Bool) := MeasurableSpace.pi
    have hE : MeasurableSet E := (Set.toFinite E).measurableSet
    have hfinite (m : ℕ) : (μ m).real E ≤ B := by
      rw [matchingSectorCutoffContourJointWindow_eventProbability_eq
        β n Θ₁ Θ₂ M m reference A P]
      let Pset : Set (A → Bool) := {η | ∃ δ : A, P δ.val ∧ η δ = true}
      have hsum := contourGasIndicatorWindow_largeFilling_le_activitySum
        M β m reference A v k
      change (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
          {η | ∃ δ : A,
            (MatchingCylinder.filling δ.val v = true ∧
              k < MatchingCylinder.mass δ.val) ∧ η δ = true} ≤ _ at hsum
      have hsum' :
          (∑' δ : {δ : MatchingSectorContour n Θ₁ Θ₂ M //
            δ ∈ A ∧ P δ}, (contourBoltzmannActivity β δ.1 : ENNReal)) ≤
            (contourBoltzmannActivity β γ.1 : ENNReal) := by
        have hPγ : P γ.1 := by
          change P γ.1
          exact γ.2
        have hγA : γ.1 ∈ A := by simp [A]
        let δ₀ : {δ : MatchingSectorContour n Θ₁ Θ₂ M // δ ∈ A ∧ P δ} :=
          ⟨γ.1, hγA, hPγ⟩
        rw [tsum_eq_single δ₀ (by
          intro δ hδ
          have hval : δ.1 = γ.1 := by
            exact Finset.mem_singleton.mp (by simpa [A] using δ.2.1)
          have heq : δ = δ₀ := Subtype.ext hval
          exact (hδ heq).elim)]
      have hcut :
          (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
            Pset ≤ (contourBoltzmannActivity β γ.1 : ENNReal) := by
        change (matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
            {η | ∃ δ : A, P δ.val ∧ η δ = true} ≤ _
        exact hsum.trans hsum'
      change ((matchingSectorCutoffContourWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
        Pset).toReal ≤ B
      exact (ENNReal.toReal_le_toReal
        (measure_ne_top _ _) ENNReal.coe_ne_top).2 hcut
    have hlimit := jointLimitTV_limit_event_le μ ν hTV E B hfinite
    have hpre : jointLimitProjection A (∅ : Finset Empty) ⁻¹' E =
        {p | p.1 γ.1 = true} := by
      ext p
      change (∃ δ : A, P δ.val ∧ (A.restrict p.1) δ = true) ↔ p.1 γ.1 = true
      constructor
      · rintro ⟨δ, hPδ, hbit⟩
        have hδ : δ.val = γ.1 := Finset.mem_singleton.mp (by simpa [A] using δ.property)
        simpa [hδ] using hbit
      · intro hbit
        have hγA : γ.1 ∈ A := by simp [A]
        have hPγ : P γ.1 := γ.2
        exact ⟨⟨γ.1, hγA⟩, hPγ, by simpa using hbit⟩
    have hQreal : (Q {p | p.1 γ.1 = true}).toReal =
        (ν E).toReal := by
      unfold ν jointLimitWindowLaw
      rw [Measure.map_apply (jointLimitProjection_measurable A
        (∅ : Finset Empty)) hE, hpre]
    have hreal : (Q {p | p.1 γ.1 = true}).toReal ≤ B := by
      rw [hQreal]
      exact hlimit
    have hQne : Q {p | p.1 γ.1 = true} ≠ ∞ := measure_ne_top _ _
    exact (ENNReal.toReal_le_toReal hQne ENNReal.coe_ne_top).1
      (by simpa [B] using hreal)
  have hunion : Efull = ⋃ γ : T, {p | p.1 γ.1 = true} := by
    ext p
    constructor
    · rintro ⟨γ, hfill, hmass, hbit⟩
      exact Set.mem_iUnion.mpr ⟨⟨γ, ⟨hfill, hmass⟩⟩, hbit⟩
    · intro hp
      rcases Set.mem_iUnion.mp hp with ⟨γ, hbit⟩
      exact ⟨γ.1, γ.2.1, γ.2.2, hbit⟩
  calc
    Q Efull = Q (⋃ γ : T, {p | p.1 γ.1 = true}) := by rw [hunion]
    _ ≤ ∑' γ : T, Q {p | p.1 γ.1 = true} := measure_iUnion_le _
    _ ≤ ∑' γ : T, (contourBoltzmannActivity β γ.1 : ENNReal) :=
      ENNReal.tsum_le_tsum hcoord
    _ ≤ ENNReal.ofReal (C * Real.exp (-c * (k : ℝ) * β)) := by
      exact hactivity β hβ n Θ₁ Θ₂ M v k

/-- Almost surely, each fixed cube is filled by only finitely many contours whenever the
per-cube exponential large-filling tail holds. The countable intersection is simultaneous over
all quotient cubes (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorContourField_ae_finiteFillings_of_tail
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (β C c : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (Q : Measure
      ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool)))
    [IsProbabilityMeasure Q]
    (hbound : ∀ (v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) (k : ℕ),
      Q {p | ∃ γ : MatchingSectorContour n Θ₁ Θ₂ M,
        MatchingCylinder.filling γ v = true ∧ k < MatchingCylinder.mass γ ∧
          p.1 γ = true} ≤ ENNReal.ofReal (C * Real.exp (-c * (k : ℝ)))) :
    ∀ᵐ p ∂Q, ∀ v,
      ({γ : MatchingSectorContour n Θ₁ Θ₂ M |
        MatchingCylinder.filling γ v = true ∧ p.1 γ = true} :
          Set (MatchingSectorContour n Θ₁ Θ₂ M)).Finite := by
  letI : Countable Cube := by dsimp [Cube]; infer_instance
  letI : Countable (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :=
    QuotientAddGroup.mk_surjective.countable
  let E : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → ℕ → Set
      ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool)) := fun v k =>
    {p | ∃ γ : MatchingSectorContour n Θ₁ Θ₂ M,
      MatchingCylinder.filling γ v = true ∧ k < MatchingCylinder.mass γ ∧ p.1 γ = true}
  have htail : ∀ v k, Q (E v k) ≤ ENNReal.ofReal (C * Real.exp (-c * (k : ℝ))) := by
    intro v k
    exact hbound v k
  have hAE := ae_forall_eventually_outside_exponential_tail Q E C c hc htail
  filter_upwards [hAE] with p hp
  intro v
  obtain ⟨k, hk⟩ := hp v
  have hsub :
      {γ : MatchingSectorContour n Θ₁ Θ₂ M |
        MatchingCylinder.filling γ v = true ∧ p.1 γ = true} ⊆
      {γ : MatchingSectorContour n Θ₁ Θ₂ M |
        MatchingCylinder.filling γ v = true ∧ MatchingCylinder.mass γ ≤ k} := by
    intro γ hγ
    refine ⟨hγ.1, ?_⟩
    by_contra hmass
    have : p ∈ E v k := ⟨γ, hγ.1, Nat.lt_of_not_ge hmass, hγ.2⟩
    exact hk this
  exact (matchingSectorSmallFillingContours_finite n Θ₁ Θ₂ M v k).subset hsub

/-- For the actual contour exhaustion limit, every cube has only finitely many present fillings
almost surely, and the reconstructed spin is their parity, simultaneously in the countable
quotient lattice (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorContourFieldLocalLimit_ae_reconstruction
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (β : ℝ) (hβ : 1000000 ≤ β)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (Q : Measure
      ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool)))
    (hQ : IsProbabilityMeasure Q)
    (hlocal : jointLimitLocally
      (fun m => matchingSectorCutoffContourJointMeasure β n Θ₁ Θ₂ M m reference) Q) :
    ∀ᵐ p ∂Q, ∀ v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M),
      ∃ F : Finset (MatchingSectorContour n Θ₁ Θ₂ M),
        (∀ γ, γ ∈ F ↔
          MatchingCylinder.filling γ v = true ∧ p.1 γ = true) ∧
        matchingSectorLimitSpinFromContours M reference p.1 v =
          Bool.xor (reference v) (decide (F.card % 2 = 1)) := by
  obtain ⟨C, c, hC, hc, htail⟩ :=
    matchingSectorContourFieldLocalLimit_largeFilling_probability_le
  have hcβ : 0 < c * β := mul_pos hc (by linarith)
  have hbound : ∀ (v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) (k : ℕ),
      Q {p | ∃ γ : MatchingSectorContour n Θ₁ Θ₂ M,
        MatchingCylinder.filling γ v = true ∧ k < MatchingCylinder.mass γ ∧
          p.1 γ = true} ≤ ENNReal.ofReal (C * Real.exp (-(c * β) * (k : ℝ))) := by
    intro v k
    have h := htail β hβ n Θ₁ Θ₂ M reference Q hQ hlocal v k
    have hExp : -(c * β) * (k : ℝ) = -c * (k : ℝ) * β := by ring
    rw [hExp]
    exact h
  letI : IsProbabilityMeasure Q := hQ
  have hfinite := matchingSectorContourField_ae_finiteFillings_of_tail
    M β C (c * β) hcβ (le_of_lt hC) reference Q hbound
  filter_upwards [hfinite] with p hp
  intro v
  let S : Set (MatchingSectorContour n Θ₁ Θ₂ M) :=
    {γ | MatchingCylinder.filling γ v = true ∧ p.1 γ = true}
  let F : Finset (MatchingSectorContour n Θ₁ Θ₂ M) := (hp v).toFinset
  have hpar := matchingSectorLimitSpinFromContours_eq_parity M reference p.1 hp
  have hmem : ∀ γ, γ ∈ F ↔
      MatchingCylinder.filling γ v = true ∧ p.1 γ = true := by
    intro γ
    change γ ∈ (hp v).toFinset ↔ γ ∈ S
    simp [S]
  refine ⟨F, hmem, ?_⟩
  simpa [F, S] using hpar v

end TiltedIsing.Impl.Ising
end

