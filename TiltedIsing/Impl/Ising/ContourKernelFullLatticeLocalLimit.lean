-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.PlanarContourRestrictedGasRadius
public import TiltedIsing.Impl.Ising.ContourKernelLocalLimitExistence

import Mathlib.Tactic

/-! # Full-lattice contour-kernel local limit

The three-coordinate box exhaustion is compared with one finite window-restricted contour gas
(Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

namespace TiltedIsing.Impl.Ising

private theorem fullLatticeCubeBox_coordinate_bounds {m : ℕ} {x : Cube}
    (hx : x ∈ fullLatticeCubeBox m) :
    |x.1| ≤ (m : ℤ) ∧ |x.2.1| ≤ (m : ℤ) ∧ |x.2.2| ≤ (m : ℤ) := by
  change x ∈ (Finset.Icc (-(m : ℤ)) (m : ℤ)).product
    ((Finset.Icc (-(m : ℤ)) (m : ℤ)).product (Finset.Icc (-(m : ℤ)) (m : ℤ))) at hx
  rcases Finset.mem_product.mp hx with ⟨hx₁, hx₂⟩
  rcases Finset.mem_product.mp hx₂ with ⟨hx₂₁, hx₂₂⟩
  exact ⟨abs_le.mpr (Finset.mem_Icc.mp hx₁),
    abs_le.mpr (Finset.mem_Icc.mp hx₂₁),
    abs_le.mpr (Finset.mem_Icc.mp hx₂₂)⟩

private theorem fullLatticeCubeBox_near {m r : ℕ} {x y : Cube}
    (hx : x ∈ fullLatticeCubeBox m) (hxy : planarDistanceWithin x y r) :
    y ∈ fullLatticeCubeBox (m + r) := by
  have hcoords := fullLatticeCubeBox_coordinate_bounds hx
  have hxy₁ : |y.1 - x.1| ≤ (r : ℤ) := by simpa [abs_sub_comm] using hxy.1
  have hxy₂ : |y.2.1 - x.2.1| ≤ (r : ℤ) := by
    simpa [abs_sub_comm] using hxy.2.1
  have hxy₃ : |y.2.2 - x.2.2| ≤ (r : ℤ) := by
    simpa [abs_sub_comm] using hxy.2.2
  have h₁ : y.1.natAbs ≤ m + r := by
    have hbound : |y.1| ≤ ((m + r : ℕ) : ℤ) := by
      have heq : y.1 = (y.1 - x.1) + x.1 := by ring
      rw [heq]
      calc
        |y.1 - x.1 + x.1| ≤ |y.1 - x.1| + |x.1| := abs_add_le _ _
        _ ≤ (r : ℤ) + (m : ℤ) := add_le_add hxy₁ hcoords.1
        _ = ((m + r : ℕ) : ℤ) := by simp [Nat.cast_add, add_comm]
    have hcast : (y.1.natAbs : ℤ) ≤ ((m + r : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact hbound
    exact_mod_cast hcast
  have h₂ : y.2.1.natAbs ≤ m + r := by
    have hbound : |y.2.1| ≤ ((m + r : ℕ) : ℤ) := by
      have heq : y.2.1 = (y.2.1 - x.2.1) + x.2.1 := by ring
      rw [heq]
      calc
        |y.2.1 - x.2.1 + x.2.1| ≤ |y.2.1 - x.2.1| + |x.2.1| := abs_add_le _ _
        _ ≤ (r : ℤ) + (m : ℤ) := add_le_add hxy₂ hcoords.2.1
        _ = ((m + r : ℕ) : ℤ) := by simp [Nat.cast_add, add_comm]
    have hcast : (y.2.1.natAbs : ℤ) ≤ ((m + r : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact hbound
    exact_mod_cast hcast
  have h₃ : y.2.2.natAbs ≤ m + r := by
    have hbound : |y.2.2| ≤ ((m + r : ℕ) : ℤ) := by
      have heq : y.2.2 = (y.2.2 - x.2.2) + x.2.2 := by ring
      rw [heq]
      calc
        |y.2.2 - x.2.2 + x.2.2| ≤ |y.2.2 - x.2.2| + |x.2.2| := abs_add_le _ _
        _ ≤ (r : ℤ) + (m : ℤ) := add_le_add hxy₃ hcoords.2.2
        _ = ((m + r : ℕ) : ℤ) := by simp [Nat.cast_add, add_comm]
    have hcast : (y.2.2.natAbs : ℤ) ≤ ((m + r : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact hbound
    exact_mod_cast hcast
  have hradius : fullLatticeCubeRadius y ≤ m + r := by
    dsimp [fullLatticeCubeRadius]
    exact max_le h₁ (max_le h₂ h₃)
  exact fullLatticeCubeBox_mono hradius (fullLatticeCube_mem_box_radius y)

/-- Every planar contour whose enlarged support lies in a finite cube neighborhood belongs to
a sufficiently large coordinate box. -/
theorem planarContourAllowedNear_eventually_in_box (A : Finset Cube) (r : ℕ)
    (γ : PlanarContour) (hγ : planarContourAllowedNear A r γ) :
    γ ∈ fullLatticeContourBox
      (Classical.choose (fullLatticeCubeBox_eventually_contains A) + r) := by
  apply (mem_fullLatticeContourBox).2
  intro x hx
  have hxhat : x ∈ planarContourHat γ := by
    exact ⟨x, Or.inl hx, by simp [planarDistanceWithin]
      ⟩
  obtain ⟨v, hvA, hvx⟩ := hγ hxhat
  have hA := Classical.choose_spec (fullLatticeCubeBox_eventually_contains A) hvA
  exact fullLatticeCubeBox_near hA hvx

/-- The finite family of reference-compatible contours retained by a local neighborhood. -/
@[expose] def fullLatticeReferenceLocalContours (reference : Cube → Bool)
    (A : Finset Cube) (r : ℕ) : Finset PlanarContour :=
  (fullLatticeContourBox
    (Classical.choose (fullLatticeCubeBox_eventually_contains A) + r)).filter
      (fun γ => fullLatticeContourCompatibleWithReference reference γ ∧
        planarContourAllowedNear A r γ)

theorem mem_fullLatticeReferenceLocalContours
    (reference : Cube → Bool) (A : Finset Cube) (r : ℕ) (γ : PlanarContour) :
    γ ∈ fullLatticeReferenceLocalContours reference A r ↔
      fullLatticeContourCompatibleWithReference reference γ ∧
        planarContourAllowedNear A r γ := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨hcompat, hnear⟩
    apply Finset.mem_filter.mpr
    exact ⟨planarContourAllowedNear_eventually_in_box A r γ hnear, ⟨hcompat, hnear⟩⟩

private theorem planarBondEndpoints_near_adjacent {p q : Bond}
    (h : p = q ∨ TiltedIsing.PlaquetteAdj p q) :
    planarDistanceWithin p.1 q.1 1 ∧
      planarDistanceWithin p.1 (q.1 + TiltedIsing.unitVec q.2) 1 := by
  rcases h with rfl | hadj
  · rcases p with ⟨x, i⟩
    fin_cases i <;>
      norm_num [planarDistanceWithin, TiltedIsing.unitVec]
  · obtain ⟨hne, c, i, j, hij, hp, hq⟩ := hadj
    rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq
    all_goals subst p q
    all_goals fin_cases i <;> fin_cases j <;>
      simp_all [planarDistanceWithin, TiltedIsing.unitVec] <;> omega

private theorem fullLatticeReferenceDisagreement_iff_of_near
    (reference reference' : Cube → Bool) (A : Finset Cube) (r : ℕ)
    (hagree : ∀ x ∈ planarCubeNeighborhood A r, reference x = reference' x)
    (p : Bond) (hnear : p.1 ∈ planarCubeNeighborhood A r)
    (hnearEnd : (p.1 + TiltedIsing.unitVec p.2) ∈ planarCubeNeighborhood A r) :
    p ∈ fullLatticeReferenceDisagreement reference ↔
      p ∈ fullLatticeReferenceDisagreement reference' := by
  simp only [fullLatticeReferenceDisagreement, Set.mem_setOf_eq]
  rw [hagree p.1 hnear, hagree (p.1 + TiltedIsing.unitVec p.2) hnearEnd]

/-- Reference compatibility of a locally retained contour reads only the reference spins in
its enlarged neighborhood. -/
theorem fullLatticeContourCompatibleWithReference_eq_of_agree_near
    (reference reference' : Cube → Bool) (A : Finset Cube) (r : ℕ)
    (γ : PlanarContour) (hnear : planarContourAllowedNear A r γ)
    (hagree : ∀ x ∈ planarCubeNeighborhood A r, reference x = reference' x) :
    fullLatticeContourCompatibleWithReference reference γ ↔
      fullLatticeContourCompatibleWithReference reference' γ := by
  unfold fullLatticeContourCompatibleWithReference
  constructor
  · intro hcompat hbad
    apply hcompat
    obtain ⟨p, hp, q, hq, htouch⟩ := hbad
    have hpRegion : p.1 ∈ planarContourRegion γ := Or.inr ⟨p, hp, rfl⟩
    have hendpoints := planarBondEndpoints_near_adjacent htouch
    have hqnear : q.1 ∈ planarCubeNeighborhood A r := hnear ⟨p.1, hpRegion,
      hendpoints.1⟩
    have hqendnear : q.1 + TiltedIsing.unitVec q.2 ∈ planarCubeNeighborhood A r :=
      hnear ⟨p.1, hpRegion, hendpoints.2⟩
    have hq' : q ∈ fullLatticeReferenceDisagreement reference :=
      (fullLatticeReferenceDisagreement_iff_of_near reference reference' A r
        hagree q hqnear hqendnear).mpr hq
    exact ⟨p, hp, q, hq', htouch⟩
  · intro hcompat hbad
    apply hcompat
    obtain ⟨p, hp, q, hq, htouch⟩ := hbad
    have hpRegion : p.1 ∈ planarContourRegion γ := Or.inr ⟨p, hp, rfl⟩
    have hendpoints := planarBondEndpoints_near_adjacent htouch
    have hqnear : q.1 ∈ planarCubeNeighborhood A r := hnear ⟨p.1, hpRegion,
      hendpoints.1⟩
    have hqendnear : q.1 + TiltedIsing.unitVec q.2 ∈ planarCubeNeighborhood A r :=
      hnear ⟨p.1, hpRegion, hendpoints.2⟩
    have hq' : q ∈ fullLatticeReferenceDisagreement reference' :=
      (fullLatticeReferenceDisagreement_iff_of_near reference reference' A r
        hagree q hqnear hqendnear).mp hq
    exact ⟨p, hp, q, hq', htouch⟩

theorem fullLatticeReferenceLocalContours_eq_of_agree_near
    (reference reference' : Cube → Bool) (A : Finset Cube) (r : ℕ)
    (hagree : ∀ x ∈ planarCubeNeighborhood A r, reference x = reference' x) :
    fullLatticeReferenceLocalContours reference A r =
      fullLatticeReferenceLocalContours reference' A r := by
  ext γ
  rw [mem_fullLatticeReferenceLocalContours, mem_fullLatticeReferenceLocalContours]
  constructor
  · rintro ⟨hcompat, hnear⟩
    exact ⟨(fullLatticeContourCompatibleWithReference_eq_of_agree_near
      reference reference' A r γ hnear hagree).mp hcompat, hnear⟩
  · rintro ⟨hcompat, hnear⟩
    exact ⟨(fullLatticeContourCompatibleWithReference_eq_of_agree_near
      reference reference' A r γ hnear hagree).mpr hcompat, hnear⟩

/-- A cutoff box contains the same locally restricted gas once it contains the finite local
carrier. -/
theorem fullLatticeCompatibleContourBox_filterAllowedNear_eq
    (reference : Cube → Bool) (A : Finset Cube) (r m : ℕ)
    (hm : Classical.choose (fullLatticeCubeBox_eventually_contains A) + r ≤ m) :
    (fullLatticeCompatibleContourBox m reference).filter
      (planarContourAllowedNear A r) = fullLatticeReferenceLocalContours reference A r := by
  ext γ
  constructor
  · intro h
    rcases Finset.mem_filter.mp h with ⟨hcut, hnear⟩
    have hcompat := (Finset.mem_filter.mp hcut).2
    apply (mem_fullLatticeReferenceLocalContours reference A r γ).2
    exact ⟨hcompat, hnear⟩
  · intro h
    have hh := (mem_fullLatticeReferenceLocalContours reference A r γ).mp h
    have hbox := planarContourAllowedNear_eventually_in_box A r γ hh.2
    have hboxm := fullLatticeContourBox_mono hm hbox
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_filter.mpr ⟨hboxm, hh.1⟩, hh.2⟩

private theorem fullLatticeContourGas_eventExpectation_bounds
    {z : PlanarContour → NNReal} {L : Set PlanarContour}
    (π : ContourGas.Law (G := fullLatticeContourGas) z L)
    (E : Set (Finset PlanarContour)) :
    0 ≤ ContourGas.expectation π (ContourGas.eventObservable E) ∧
      ContourGas.expectation π (ContourGas.eventObservable E) ≤ 1 := by
  constructor
  · unfold ContourGas.expectation
    apply tsum_nonneg
    intro F
    exact mul_nonneg ENNReal.toReal_nonneg (by
      dsimp [ContourGas.eventObservable]
      split_ifs <;> norm_num)
  · have hpoint (F : ContourGas.GasAllowedFamily (G := fullLatticeContourGas) L) :
        ContourGas.probability π F * ContourGas.eventObservable E F.val.val ≤
          ContourGas.probability π F := by
      change ContourGas.probability π F *
        (if F.val.val ∈ E then 1 else 0) ≤ ContourGas.probability π F
      by_cases hF : F.val.val ∈ E
      · simp [hF]
      · simp [hF, ContourGas.probability]
    have hleft : Summable (fun F : ContourGas.GasAllowedFamily
        (G := fullLatticeContourGas) L =>
        ContourGas.probability π F * ContourGas.eventObservable E F.val.val) :=
      Summable.of_nonneg_of_le
        (fun F => mul_nonneg ENNReal.toReal_nonneg (by
          dsimp [ContourGas.eventObservable]
          split_ifs <;> norm_num))
        hpoint (ContourGas.probability_summable π)
    calc
      ContourGas.expectation π (ContourGas.eventObservable E) ≤
          ∑' F : ContourGas.GasAllowedFamily (G := fullLatticeContourGas) L,
            ContourGas.probability π F :=
        hleft.tsum_le_tsum hpoint (ContourGas.probability_summable π)
      _ = 1 := ContourGas.probability_sum π

/-- Event-sup switching TV bounds the full finite-window total variation. -/
theorem planarFiniteGasWindowTV_le_jointLimitTV
    {z : PlanarContour → NNReal} {S T : Finset PlanarContour}
    (π : ContourGas.Law (G := fullLatticeContourGas) z (S : Set PlanarContour))
    (ρ : ContourGas.Law (G := fullLatticeContourGas) z (T : Set PlanarContour))
    (reference : Cube → Bool) (A : Finset Cube) :
    jointLimitTV
      (finiteGasObservablePMF π (planarContourWindowSpins reference A)).toMeasure
      (finiteGasObservablePMF ρ (planarContourWindowSpins reference A)).toMeasure ≤
        (Fintype.card (A → Bool) : ℝ) * planarContourWindowTV π ρ reference A := by
  classical
  have hatom (x : A → Bool) :
      |(finiteGasObservablePMF π (planarContourWindowSpins reference A)).toMeasure.real {x} -
        (finiteGasObservablePMF ρ (planarContourWindowSpins reference A)).toMeasure.real {x}|
          ≤ planarContourWindowTV π ρ reference A := by
    calc
      _ = |ContourGas.expectation π (ContourGas.eventObservable
            (finiteGasObservableEvent (planarContourWindowSpins reference A) {x})) -
          ContourGas.expectation ρ (ContourGas.eventObservable
            (finiteGasObservableEvent (planarContourWindowSpins reference A) {x}))| := by
          rw [finiteGasObservable_atom_eq_expectation π
                (planarContourWindowSpins reference A) x,
            finiteGasObservable_atom_eq_expectation ρ
                (planarContourWindowSpins reference A) x]
      _ ≤ planarContourWindowTV π ρ reference A := by
          unfold planarContourWindowTV
          apply le_csSup
          · refine ⟨1, ?_⟩
            rintro _ ⟨E, rfl⟩
            obtain ⟨hπ₀, hπ₁⟩ :=
              fullLatticeContourGas_eventExpectation_bounds π
                (planarContourSpinEvent reference A E)
            obtain ⟨hρ₀, hρ₁⟩ :=
              fullLatticeContourGas_eventExpectation_bounds ρ
                (planarContourSpinEvent reference A E)
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · exact ⟨{x}, rfl⟩
  unfold jointLimitTV
  rw [tsum_fintype]
  calc
    _ ≤ ∑ x : A → Bool, planarContourWindowTV π ρ reference A :=
      Finset.sum_le_sum (fun x hx => hatom x)
    _ = (Fintype.card (A → Bool) : ℝ) * planarContourWindowTV π ρ reference A := by
      simp

/-- The full spin field in the `m`th box, paired with a trivial auxiliary coordinate. -/
@[expose] def fullLatticeContourBoxJointMeasure
    (β : ℝ) (m : ℕ) (reference : Cube → Bool) :
    Measure ((Cube → Bool) × (Empty → Bool)) :=
  (fullLatticeContourBoxSpinPMF β m reference).toMeasure.map
    (fun σ => (σ, matchingSectorTrivialBase))

instance fullLatticeContourBoxJointMeasure_probability
    (β : ℝ) (m : ℕ) (reference : Cube → Bool) :
    IsProbabilityMeasure (fullLatticeContourBoxJointMeasure β m reference) := by
  unfold fullLatticeContourBoxJointMeasure
  infer_instance

/-- The fixed finite restricted gas gives the local full-lattice spin window law. -/
@[expose] def fullLatticeContourBoltzmannActivity (β : ℝ) : PlanarContour → NNReal :=
  fun γ => ⟨Real.exp (-β * (planarContourSize γ : ℝ)), by positivity⟩

@[expose] def fullLatticeReferenceLocalWindowPMF
    (β : ℝ) (reference : Cube → Bool) (A : Finset Cube) (r : ℕ) : PMF (A → Bool) := by
  let z : PlanarContour → NNReal := planarContourBoltzmannActivity β
  exact finiteGasObservablePMF
    (ContourGas.finiteLaw (G := fullLatticeContourGas) z
      (fullLatticeReferenceLocalContours reference A r))
    (planarContourWindowSpins reference A)

/-- The measure of an observable event in a finite gas is its normalized gas expectation. -/
theorem finiteGasObservable_measureReal_apply_eq_expectation
    {G : ContourGasCarrier} {z : G.Carrier → NNReal} {L : Set G.Carrier}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (π : ContourGas.Law (G := G) z L) (f : Finset G.Carrier → Ω) (E : Set Ω) :
    (finiteGasObservablePMF π f).toMeasure.real E =
      ContourGas.expectation π
        (ContourGas.eventObservable (finiteGasObservableEvent f E)) := by
  classical
  rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure, finiteGasObservablePMF,
    PMF.toOuterMeasure_map_apply]
  rw [PMF.toOuterMeasure_apply]
  rw [ENNReal.tsum_toReal_eq (fun F => by
    by_cases h : f F.val.val ∈ E
    · simp [h, (ContourGas.lawPMF π).apply_ne_top]
    · simp [h])]
  unfold ContourGas.expectation
  apply tsum_congr
  intro F
  by_cases h : f F.val.val ∈ E
  · simp [ContourGas.probability, ContourGas.eventObservable,
      finiteGasObservableEvent, h]
  · simp [ContourGas.probability, ContourGas.eventObservable,
      finiteGasObservableEvent, h]

/-- A finite-spin event discrepancy is bounded by the switching distance directly,
without summing over individual spin states. -/
theorem planarFiniteGasWindow_eventDifference_le
    {z : PlanarContour → NNReal} {S T : Finset PlanarContour}
    (π : ContourGas.Law (G := fullLatticeContourGas) z (S : Set PlanarContour))
    (ρ : ContourGas.Law (G := fullLatticeContourGas) z (T : Set PlanarContour))
    (reference : Cube → Bool) (A : Finset Cube) (E : Set (A → Bool)) :
    |(finiteGasObservablePMF π (planarContourWindowSpins reference A)).toMeasure.real E -
      (finiteGasObservablePMF ρ (planarContourWindowSpins reference A)).toMeasure.real E| ≤
        planarContourWindowTV π ρ reference A := by
  rw [finiteGasObservable_measureReal_apply_eq_expectation
      (G := fullLatticeContourGas) (π := π)
      (f := planarContourWindowSpins reference A) (E := E),
    finiteGasObservable_measureReal_apply_eq_expectation
      (G := fullLatticeContourGas) (π := ρ)
      (f := planarContourWindowSpins reference A) (E := E)]
  change |ContourGas.expectation π
      (ContourGas.eventObservable (planarContourSpinEvent reference A E)) -
    ContourGas.expectation ρ
      (ContourGas.eventObservable (planarContourSpinEvent reference A E))| ≤ _
  unfold planarContourWindowTV
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro _ ⟨E', rfl⟩
    obtain ⟨hπ₀, hπ₁⟩ := fullLatticeContourGas_eventExpectation_bounds π
      (planarContourSpinEvent reference A E')
    obtain ⟨hρ₀, hρ₁⟩ := fullLatticeContourGas_eventExpectation_bounds ρ
      (planarContourSpinEvent reference A E')
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact ⟨E, rfl⟩

@[expose] def fullLatticeReferenceLocalWindowMeasure
    (β : ℝ) (reference : Cube → Bool) (A : Finset Cube) (r : ℕ) : Measure (A → Bool) :=
  (fullLatticeReferenceLocalWindowPMF β reference A r).toMeasure

instance fullLatticeReferenceLocalWindowMeasure_probability
    (β : ℝ) (reference : Cube → Bool) (A : Finset Cube) (r : ℕ) :
    IsProbabilityMeasure (fullLatticeReferenceLocalWindowMeasure β reference A r) := by
  unfold fullLatticeReferenceLocalWindowMeasure
  infer_instance

/-- The finite restricted spin laws agree exactly when the references agree on the enlarged
window (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem fullLatticeReferenceLocalWindowPMF_eq_of_agree_near
    (β : ℝ) (reference reference' : Cube → Bool) (A : Finset Cube) (r : ℕ)
    (hagree : ∀ x ∈ planarCubeNeighborhood A r, reference x = reference' x) :
    fullLatticeReferenceLocalWindowPMF β reference A r =
      fullLatticeReferenceLocalWindowPMF β reference' A r := by
  have hcarrier := fullLatticeReferenceLocalContours_eq_of_agree_near
    reference reference' A r hagree
  have hrefA (v : A) : reference v = reference' v := by
    apply hagree v.1
    exact ⟨v.1, v.2, by simp [planarDistanceWithin]⟩
  have hspins : planarContourWindowSpins reference A =
      planarContourWindowSpins reference' A := by
    funext F
    funext v
    simp [planarContourWindowSpins, hrefA v]
  simp [fullLatticeReferenceLocalWindowPMF, hcarrier, hspins]

theorem fullLatticeReferenceLocalWindowMeasure_eq_of_agree_near
    (β : ℝ) (reference reference' : Cube → Bool) (A : Finset Cube) (r : ℕ)
    (hagree : ∀ x ∈ planarCubeNeighborhood A r, reference x = reference' x) :
    fullLatticeReferenceLocalWindowMeasure β reference A r =
      fullLatticeReferenceLocalWindowMeasure β reference' A r := by
  exact congrArg PMF.toMeasure
    (fullLatticeReferenceLocalWindowPMF_eq_of_agree_near
      β reference reference' A r hagree)

/-- The finite box spin window is the observable law of its compatible contour gas. -/
theorem fullLatticeContourBoxWindowPMF_eq_finiteGasObservablePMF
    (β : ℝ) (m : ℕ) (reference : Cube → Bool) (A : Finset Cube) :
    fullLatticeContourBoxWindowPMF β m reference A =
      finiteGasObservablePMF (fullLatticeCompatibleContourBoxGasLaw β m reference)
        (planarContourWindowSpins reference A) := by
  classical
  let z : PlanarContour → NNReal := fullLatticeContourBoltzmannActivity β
  change ((ContourGas.lawPMF (G := fullLatticeContourGas)
      (ContourGas.finiteLaw (G := fullLatticeContourGas) z
        (fullLatticeCompatibleContourBox m reference))).map
        (fullLatticeContourFamilySpin (m := m) reference)).map A.restrict =
    (ContourGas.lawPMF (G := fullLatticeContourGas)
      (ContourGas.finiteLaw (G := fullLatticeContourGas) z
        (fullLatticeCompatibleContourBox m reference))).map
      (fun F => planarContourWindowSpins reference A F.val.val)
  unfold fullLatticeContourGas
  let p := ContourGas.lawPMF
    (ContourGas.finiteLaw (G := fullLatticeContourGas) z
      (fullLatticeCompatibleContourBox m reference))
  let f := fullLatticeContourFamilySpin (m := m) reference
  have hfun : A.restrict ∘ f =
      (fun F => planarContourWindowSpins reference A F.val.val) := by
    funext F
    funext x
    simp [f, fullLatticeContourFamilySpin, planarContourWindowSpins]
    rfl
  change (p.map f).map A.restrict =
    p.map (fun F => planarContourWindowSpins reference A F.val.val)
  calc
    _ = p.map (A.restrict ∘ f) := PMF.map_comp f p A.restrict
    _ = _ := by rw [hfun]; rfl

/-- The finite-box window law is exponentially close to its stabilized restricted gas. -/
theorem fullLatticeContourBoxWindowTV_le_local
    (β₀ C c : ℝ) (hβ₀ : 0 < β₀) (hC : 0 < C) (hc : 0 < c)
    (hbound : ∀ β : ℝ, β₀ ≤ β →
      ∀ S : Finset PlanarContour, ∀ A : Finset Cube, ∀ r : ℕ,
        ∀ reference : Cube → Bool,
          planarContourWindowTV
            (ContourGas.finiteLaw (G := fullLatticeContourGas)
              (planarContourBoltzmannActivity β) S)
            (ContourGas.finiteLaw (G := fullLatticeContourGas)
              (planarContourBoltzmannActivity β) (planarContoursNear S A r))
            reference A ≤ C * (A.card : ℝ) * Real.exp (-c * β * r))
    (β : ℝ) (hβ : β₀ ≤ β) (reference : Cube → Bool)
    (A : Finset Cube) (r m : ℕ)
    (hm : Classical.choose (fullLatticeCubeBox_eventually_contains A) + r ≤ m) :
    jointLimitTV
      (fullLatticeContourBoxWindowPMF β m reference A).toMeasure
      (fullLatticeReferenceLocalWindowMeasure β reference A r) ≤
        (Fintype.card (A → Bool) : ℝ) *
          (C * (A.card : ℝ) * Real.exp (-c * β * r)) := by
  classical
  let z : PlanarContour → NNReal := planarContourBoltzmannActivity β
  let S := fullLatticeCompatibleContourBox m reference
  let π := ContourGas.finiteLaw (G := fullLatticeContourGas) z S
  let U := fullLatticeReferenceLocalContours reference A r
  let ρ := ContourGas.finiteLaw (G := fullLatticeContourGas) z U
  have hnearEq : planarContoursNear S A r = U := by
    exact fullLatticeCompatibleContourBox_filterAllowedNear_eq reference A r m hm
  have htv := planarFiniteGasWindowTV_le_jointLimitTV π ρ reference A
  have hlocalPMF : fullLatticeReferenceLocalWindowPMF β reference A r =
      finiteGasObservablePMF ρ (planarContourWindowSpins reference A) := by
    unfold fullLatticeReferenceLocalWindowPMF
    rfl
  have hlocalMeasure : fullLatticeReferenceLocalWindowMeasure β reference A r =
      (finiteGasObservablePMF ρ (planarContourWindowSpins reference A)).toMeasure :=
    congrArg PMF.toMeasure hlocalPMF
  rw [fullLatticeContourBoxWindowPMF_eq_finiteGasObservablePMF, hlocalMeasure]
  change jointLimitTV
      (finiteGasObservablePMF π (planarContourWindowSpins reference A)).toMeasure
      (finiteGasObservablePMF ρ (planarContourWindowSpins reference A)).toMeasure ≤ _
  have hswitch := hbound β hβ
    (fullLatticeCompatibleContourBox m reference) A r reference
  rw [hnearEq] at hswitch
  have hswitch' : planarContourWindowTV π ρ reference A ≤
      C * (A.card : ℝ) * Real.exp (-c * β * r) := by
    change planarContourWindowTV
      (ContourGas.finiteLaw (G := fullLatticeContourGas)
        (planarContourBoltzmannActivity β)
        (fullLatticeCompatibleContourBox m reference))
      (ContourGas.finiteLaw (G := fullLatticeContourGas)
        (planarContourBoltzmannActivity β) U) reference A ≤ _
    exact hswitch
  have hresult := htv.trans
    (mul_le_mul_of_nonneg_left hswitch' (Nat.cast_nonneg _))
  convert hresult using 1 <;> rfl

/-- A finite-box spin event differs from the common local restricted gas by the source
`C |A| exp(-c β r)` bound, with no cardinality-of-state-space loss. -/
theorem fullLatticeContourBoxWindow_eventDifference_le_local
    (β₀ C c : ℝ) (hβ₀ : 0 < β₀) (hC : 0 < C) (hc : 0 < c)
    (hbound : ∀ β : ℝ, β₀ ≤ β →
      ∀ S : Finset PlanarContour, ∀ A : Finset Cube, ∀ r : ℕ,
        ∀ reference : Cube → Bool,
          planarContourWindowTV
            (ContourGas.finiteLaw (G := fullLatticeContourGas)
              (planarContourBoltzmannActivity β) S)
            (ContourGas.finiteLaw (G := fullLatticeContourGas)
              (planarContourBoltzmannActivity β) (planarContoursNear S A r))
            reference A ≤ C * (A.card : ℝ) * Real.exp (-c * β * r))
    (β : ℝ) (hβ : β₀ ≤ β) (reference : Cube → Bool)
    (A : Finset Cube) (r m : ℕ)
    (hm : Classical.choose (fullLatticeCubeBox_eventually_contains A) + r ≤ m)
    (E : Set (A → Bool)) :
    |(fullLatticeContourBoxWindowPMF β m reference A).toMeasure.real E -
      (fullLatticeReferenceLocalWindowMeasure β reference A r).real E| ≤
        C * (A.card : ℝ) * Real.exp (-c * β * r) := by
  let z : PlanarContour → NNReal := planarContourBoltzmannActivity β
  let S := fullLatticeCompatibleContourBox m reference
  let U := fullLatticeReferenceLocalContours reference A r
  let π := ContourGas.finiteLaw (G := fullLatticeContourGas) z S
  let ρ := ContourGas.finiteLaw (G := fullLatticeContourGas) z U
  have hnearEq : planarContoursNear S A r = U :=
    fullLatticeCompatibleContourBox_filterAllowedNear_eq reference A r m hm
  have hswitch := hbound β hβ S A r reference
  rw [hnearEq] at hswitch
  have hbox : fullLatticeContourBoxWindowPMF β m reference A =
      finiteGasObservablePMF π (planarContourWindowSpins reference A) := by
    exact fullLatticeContourBoxWindowPMF_eq_finiteGasObservablePMF β m reference A
  have hlocal : fullLatticeReferenceLocalWindowPMF β reference A r =
      finiteGasObservablePMF ρ (planarContourWindowSpins reference A) := by
    unfold fullLatticeReferenceLocalWindowPMF
    rfl
  calc
    _ = |(finiteGasObservablePMF π (planarContourWindowSpins reference A)).toMeasure.real E -
        (finiteGasObservablePMF ρ (planarContourWindowSpins reference A)).toMeasure.real E| := by
      rw [hbox, fullLatticeReferenceLocalWindowMeasure, hlocal]
    _ ≤ planarContourWindowTV π ρ reference A :=
      planarFiniteGasWindow_eventDifference_le π ρ reference A E
    _ ≤ C * (A.card : ℝ) * Real.exp (-c * β * r) := by
      change planarContourWindowTV
        (ContourGas.finiteLaw (G := fullLatticeContourGas)
          (planarContourBoltzmannActivity β)
          (fullLatticeCompatibleContourBox m reference))
        (ContourGas.finiteLaw (G := fullLatticeContourGas)
          (planarContourBoltzmannActivity β) U) reference A ≤ _
      exact hswitch

private instance fullLatticeLocalLimitCube_countable : Countable Cube := by
  dsimp [Cube]
  infer_instance

/-- The constant conditional kernel of a finite full-lattice box, given the empty base field. -/
@[expose] noncomputable def fullLatticeContourBoxKernel
    (β : ℝ) (m : ℕ) (reference : Cube → Bool) (A : Finset Cube) :
    Kernel (Empty → Bool) (A → Bool) :=
  Kernel.const _ ((fullLatticeContourBoxWindowPMF β m reference A).toMeasure)

instance fullLatticeContourBoxKernel_markov
    (β : ℝ) (m : ℕ) (reference : Cube → Bool) (A : Finset Cube) :
    IsMarkovKernel (fullLatticeContourBoxKernel β m reference A) := by
  unfold fullLatticeContourBoxKernel
  infer_instance

/-- The constant conditional kernel of the finite restricted local gas. -/
@[expose] noncomputable def fullLatticeReferenceLocalKernel
    (β : ℝ) (reference : Cube → Bool) (A : Finset Cube) (r : ℕ) :
    Kernel (Empty → Bool) (A → Bool) :=
  Kernel.const _ (fullLatticeReferenceLocalWindowMeasure β reference A r)

instance fullLatticeReferenceLocalKernel_markov
    (β : ℝ) (reference : Cube → Bool) (A : Finset Cube) (r : ℕ) :
    IsMarkovKernel (fullLatticeReferenceLocalKernel β reference A r) := by
  unfold fullLatticeReferenceLocalKernel
  infer_instance

/-- Factorization of a box law over the trivial base and the finite spin window. -/
theorem fullLatticeContourBoxFactorization
    (β : ℝ) (m : ℕ) (reference : Cube → Bool) (A : Finset Cube) :
    (fullLatticeContourBoxJointMeasure β m reference).map
        (fun p => (p.2, A.restrict p.1)) =
      ((fullLatticeContourBoxJointMeasure β m reference).map Prod.snd) ⊗ₘ
        fullLatticeContourBoxKernel β m reference A := by
  classical
  let spin := (fullLatticeContourBoxSpinPMF β m reference).toMeasure
  let base := matchingSectorTrivialBase
  have hrestr : Measurable
      (fun s : Cube → Bool => A.restrict s) := by
    refine measurable_pi_iff.mpr ?_
    intro v
    exact measurable_pi_apply v.1
  have hspinWindow : spin.map (fun s => A.restrict s) =
      (fullLatticeContourBoxWindowPMF β m reference A).toMeasure := by
    unfold spin
    rw [PMF.toMeasure_map (fun s => A.restrict s)
      (fullLatticeContourBoxSpinPMF β m reference) hrestr]
    rfl
  have hbase :
      (fullLatticeContourBoxJointMeasure β m reference).map Prod.snd =
        Measure.dirac base := by
    unfold fullLatticeContourBoxJointMeasure
    rw [Measure.map_map measurable_snd measurable_prodMk_right]
    rw [show (fun p : (Cube → Bool) × (Empty → Bool) => p.2) ∘
        (fun s : Cube → Bool => (s, matchingSectorTrivialBase)) =
          fun _ => matchingSectorTrivialBase by
      funext s
      rfl]
    rw [Measure.map_const]
    simp [base]
  have hwindow :
      (fullLatticeContourBoxJointMeasure β m reference).map
        (fun p => (p.2, A.restrict p.1)) =
          (Measure.dirac base).prod
            (fullLatticeContourBoxWindowPMF β m reference A).toMeasure := by
    unfold fullLatticeContourBoxJointMeasure
    calc
      Measure.map (fun p => (p.2, A.restrict p.1))
          (Measure.map (fun s => (s, base)) spin) =
          Measure.map (fun s => (base, A.restrict s)) spin := by
        calc
          _ = Measure.map ((fun p => (p.2, A.restrict p.1)) ∘
                (fun s => (s, base))) spin :=
              Measure.map_map
                (Measurable.prodMk measurable_snd (hrestr.comp measurable_fst))
                measurable_prodMk_right
          _ = _ := by rfl
      _ = (Measure.map (fun s => A.restrict s) spin).map (Prod.mk base) := by
        simpa only [Function.comp_def] using
          (Measure.map_map measurable_prodMk_left hrestr).symm
      _ = (Measure.dirac base).prod
          (fullLatticeContourBoxWindowPMF β m reference A).toMeasure := by
        rw [hspinWindow, Measure.dirac_prod]
  calc
    _ = (Measure.dirac base).prod
        (fullLatticeContourBoxWindowPMF β m reference A).toMeasure := hwindow
    _ = ((fullLatticeContourBoxJointMeasure β m reference).map Prod.snd) ⊗ₘ
        fullLatticeContourBoxKernel β m reference A := by
      rw [hbase]
      simp [fullLatticeContourBoxKernel, Measure.compProd_const]

/-- The proved full-lattice approximation data passed to the countable-window limit theorem. -/
noncomputable def fullLatticeConcreteJointLimitHypotheses
    (β β₀ C c : ℝ) (hβ₀ : 0 < β₀) (hC : 0 < C) (hc : 0 < c)
    (hβ : β₀ ≤ β) (reference : Cube → Bool)
    (hwindow : ∀ (A : Finset Cube) (r m : ℕ),
      Classical.choose (fullLatticeCubeBox_eventually_contains A) + r ≤ m →
      jointLimitTV (fullLatticeContourBoxWindowPMF β m reference A).toMeasure
        (fullLatticeReferenceLocalWindowMeasure β reference A r) ≤
        (Fintype.card (A → Bool) : ℝ) *
          (C * (A.card : ℝ) * Real.exp (-c * β * r))) :
    JointLimitHypotheses Empty Cube Bool Bool := by
  classical
  let P : ℕ → Measure ((Cube → Bool) × (Empty → Bool)) :=
    fun m => fullLatticeContourBoxJointMeasure β m reference
  let localKernel : (A : Finset Cube) → ℕ →
      Kernel (↑(∅ : Finset Empty) → Bool) (A → Bool) :=
    fun A r => Kernel.const _
      (fullLatticeReferenceLocalWindowMeasure β reference A r)
  let δ : Finset Cube → ℕ → ℝ := fun A r =>
    (Fintype.card (A → Bool) : ℝ) *
      (C * (A.card : ℝ) * Real.exp (-c * β * (r : ℝ)))
  refine {
    P := P
    probability := fun m => fullLatticeContourBoxJointMeasure_probability β m reference
    baseLimit := Measure.dirac matchingSectorTrivialBase
    baseProbability := by infer_instance
    baseConverges := ?_
    B := fun _ _ => ∅
    K := localKernel
    markov := by intro A r; infer_instance
    delta := δ
    delta_zero := ?_
    annealed := ?_ }
  · intro C₀ η
    have hC₀empty : C₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro i hi
      cases i)
    subst C₀
    have hseq : (fun m => P m {p | ∀ i ∈ (∅ : Finset Empty), p.2 i = η i}) =
        fun _ => (1 : ℝ≥0∞) := by
      funext m
      simp [P]
    have hlimit : (Measure.dirac matchingSectorTrivialBase)
        {φ | ∀ i ∈ (∅ : Finset Empty), φ i = η i} = 1 := by simp
    rw [hseq, hlimit]
    exact tendsto_const_nhds
  · intro A
    let D : ℝ := (Fintype.card (A → Bool) : ℝ) * (C * (A.card : ℝ))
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
      dsimp [δ, D, q]
      rw [show -c * β * (r : ℝ) = -(c * β) * (r : ℝ) by ring]
      ring
    change Tendsto (fun r => δ A r) atTop (𝓝 0)
    rw [heq]
    simpa using hexp.const_mul D
  · intro A r ε hε
    let m₀ := Classical.choose (fullLatticeCubeBox_eventually_contains A) + r
    filter_upwards [eventually_atTop.2 ⟨m₀, fun m hm => hm⟩] with m hm
    letI : IsProbabilityMeasure (P m) := by
      simpa [P] using
        (fullLatticeContourBoxJointMeasure_probability β m reference)
    let cutoffKernel := fullLatticeContourBoxKernel β m reference A
    let localK := localKernel A r
    let localBaseK : Kernel (Empty → Bool) (A → Bool) :=
      Kernel.const _ (fullLatticeReferenceLocalWindowMeasure β reference A r)
    have hfactor : (P m).map (fun p => (p.2, A.restrict p.1)) =
        ((P m).map Prod.snd) ⊗ₘ cutoffKernel := by
      simpa [P, cutoffKernel] using
        fullLatticeContourBoxFactorization β m reference A
    have hid := jointLimitConditional_ae_eq_of_compProdFactorization
      (P m) A cutoffKernel hfactor
    have hid' : ∀ᵐ p ∂P m,
        jointLimitConditional (P m) A p.2 = cutoffKernel p.2 :=
      ae_of_ae_map measurable_snd.aemeasurable hid
    have htv : jointLimitTV
        (fullLatticeContourBoxWindowPMF β m reference A).toMeasure
        (fullLatticeReferenceLocalWindowMeasure β reference A r) ≤ δ A r := by
      have h := hwindow A r m (by simpa [m₀] using hm)
      simpa [δ] using h
    have hswitchBase : ∀ᵐ p ∂P m, jointLimitTV
        (jointLimitConditional (P m) A p.2)
        (localBaseK p.2) ≤ δ A r + ε := by
      filter_upwards [hid'] with p hp
      rw [hp]
      have hconst : jointLimitTV (cutoffKernel p.2)
          (localBaseK p.2) =
          jointLimitTV
            (fullLatticeContourBoxWindowPMF β m reference A).toMeasure
            (fullLatticeReferenceLocalWindowMeasure β reference A r) := by
        simp [cutoffKernel, localBaseK, fullLatticeContourBoxKernel,
          Kernel.const_apply]
      rw [hconst]
      linarith
    have hswitch : ∀ᵐ p ∂P m, jointLimitTV
        (jointLimitConditional (P m) A p.2)
        (localK ((∅ : Finset Empty).restrict p.2)) ≤ δ A r + ε := by
      filter_upwards [hswitchBase] with p hp
      simpa [localK, localKernel, localBaseK, Kernel.const_apply] using hp
    have hmeas : Measurable (fun p : ((Cube → Bool) × (Empty → Bool)) =>
        jointLimitTV (jointLimitConditional (P m) A p.2)
          (localBaseK p.2)) := by
      exact (matchingSectorConcreteTV_kernel_measurable
        (jointLimitConditional (P m) A) localBaseK).comp
          measurable_snd
    have hint : Integrable (fun p : ((Cube → Bool) × (Empty → Bool)) =>
        jointLimitTV (jointLimitConditional (P m) A p.2)
          (localBaseK p.2)) (P m) := by
      apply Integrable.mono' (integrable_const (2 : ℝ)) hmeas.aestronglyMeasurable
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (matchingSectorConcreteTV_nonneg _ _)]
      exact matchingSectorConcreteTV_le_two _ _
    change (∫ p, jointLimitTV (jointLimitConditional (P m) A p.2)
          (localBaseK p.2) ∂P m) ≤ δ A r + ε
    calc
      _ ≤ ∫ _p, δ A r + ε ∂P m :=
        integral_mono_ae hint (integrable_const _) hswitchBase
      _ = δ A r + ε := by simp

/-- The box exhaustion in all three lattice directions has a unique local spin limit. The
finite-box laws are the parity reconstructions of compatible planar contour gases, and the
uniform radius switching bound supplies the local Cauchy estimate
(Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem fullLatticeContourKernel_localLimit_existsUnique :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ (reference : Cube → Bool),
        (∃! Q : Measure ((Cube → Bool) × (Empty → Bool)),
          IsProbabilityMeasure Q ∧ jointLimitLocally
            (fun m => fullLatticeContourBoxJointMeasure β m reference) Q) ∧
        ∀ (Q : Measure ((Cube → Bool) × (Empty → Bool))),
          IsProbabilityMeasure Q → jointLimitLocally
            (fun m => fullLatticeContourBoxJointMeasure β m reference) Q →
          ∀ (A : Finset Cube) (C₀ : Finset Empty),
            Tendsto (fun m => jointLimitTV
              (jointLimitWindowLaw
                (fullLatticeContourBoxJointMeasure β m reference) A C₀)
              (jointLimitWindowLaw Q A C₀)) atTop (𝓝 0) := by
  obtain ⟨β₀, C, c, hβ₀, hC, hc, hbound⟩ :=
    planarContourRestrictedGasTV_radius
  refine ⟨β₀, C, c, hβ₀, hC, hc, ?_⟩
  intro β hβ reference
  let hwindow : ∀ (A : Finset Cube) (r m : ℕ),
      Classical.choose (fullLatticeCubeBox_eventually_contains A) + r ≤ m →
      jointLimitTV (fullLatticeContourBoxWindowPMF β m reference A).toMeasure
        (fullLatticeReferenceLocalWindowMeasure β reference A r) ≤
        (Fintype.card (A → Bool) : ℝ) *
          (C * (A.card : ℝ) * Real.exp (-c * β * r)) := by
    intro A r m hm
    apply fullLatticeContourBoxWindowTV_le_local β₀ C c hβ₀ hC hc
      (fun β' hβ' S A' r' reference' => ?_) β hβ reference A r m hm
    simpa using hbound β' hβ' S A' r' reference'
  let D := fullLatticeConcreteJointLimitHypotheses
    β β₀ C c hβ₀ hC hc hβ reference hwindow
  have hlimit := isingContourKernel_localLimitExistence_of_jointLimitHypotheses D
  simpa [D, fullLatticeConcreteJointLimitHypotheses,
    fullLatticeContourBoxJointMeasure] using hlimit

/-- The uniform low-temperature threshold selected by the full-lattice exhaustion theorem. -/
noncomputable def fullLatticeContourKernelThreshold : ℝ :=
  Classical.choose fullLatticeContourKernel_localLimit_existsUnique

/-- The uniform switching constant selected by the full-lattice exhaustion theorem. -/
noncomputable def fullLatticeContourKernelTVConstant : ℝ :=
  Classical.choose (Classical.choose_spec
    fullLatticeContourKernel_localLimit_existsUnique)

/-- The uniform switching rate selected by the full-lattice exhaustion theorem. -/
noncomputable def fullLatticeContourKernelDecayRate : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    fullLatticeContourKernel_localLimit_existsUnique))

theorem fullLatticeContourKernelData :
    0 < fullLatticeContourKernelThreshold ∧
      0 < fullLatticeContourKernelTVConstant ∧
      0 < fullLatticeContourKernelDecayRate ∧
      ∀ β : ℝ, fullLatticeContourKernelThreshold ≤ β →
        ∀ (reference : Cube → Bool),
          (∃! Q : Measure ((Cube → Bool) × (Empty → Bool)),
            IsProbabilityMeasure Q ∧ jointLimitLocally
              (fun m => fullLatticeContourBoxJointMeasure β m reference) Q) ∧
          ∀ Q, IsProbabilityMeasure Q → jointLimitLocally
              (fun m => fullLatticeContourBoxJointMeasure β m reference) Q →
            ∀ (A : Finset Cube) (C₀ : Finset Empty),
              Tendsto (fun m => jointLimitTV
                (jointLimitWindowLaw
                  (fullLatticeContourBoxJointMeasure β m reference) A C₀)
                (jointLimitWindowLaw Q A C₀)) atTop (𝓝 0) := by
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    fullLatticeContourKernel_localLimit_existsUnique))

theorem fullLatticeContourKernelThreshold_pos :
    0 < fullLatticeContourKernelThreshold :=
  fullLatticeContourKernelData.1

theorem fullLatticeContourKernelTVConstant_pos :
    0 < fullLatticeContourKernelTVConstant :=
  fullLatticeContourKernelData.2.1

theorem fullLatticeContourKernelDecayRate_pos :
    0 < fullLatticeContourKernelDecayRate :=
  fullLatticeContourKernelData.2.2.1

/-- The unique joint law obtained from the three-coordinate full-lattice box exhaustion. -/
noncomputable def fullLatticeContourKernelJointLimit
    (β : ℝ) (hβ : fullLatticeContourKernelThreshold ≤ β)
    (reference : Cube → Bool) :
    Measure ((Cube → Bool) × (Empty → Bool)) :=
  Classical.choose
    ((fullLatticeContourKernelData.2.2.2 β hβ reference).1)

theorem fullLatticeContourKernelJointLimit_probability
    (β : ℝ) (hβ : fullLatticeContourKernelThreshold ≤ β)
    (reference : Cube → Bool) :
    IsProbabilityMeasure (fullLatticeContourKernelJointLimit β hβ reference) :=
  (fullLatticeContourKernelData.2.2.2 β hβ reference).1.choose_spec.1.1

theorem fullLatticeContourKernelJointLimit_locally
    (β : ℝ) (hβ : fullLatticeContourKernelThreshold ≤ β)
    (reference : Cube → Bool) :
    jointLimitLocally (fun m => fullLatticeContourBoxJointMeasure β m reference)
      (fullLatticeContourKernelJointLimit β hβ reference) :=
  (fullLatticeContourKernelData.2.2.2 β hβ reference).1.choose_spec.1.2

/-- The full-lattice kernel law at a fixed interface is the spin marginal of the unique joint
exhaustion limit (Proposition 6.25 [`prop:ising-contour-kernel`]). -/
@[expose] noncomputable def fullLatticeContourKernelLaw
    (β : ℝ) (hβ : fullLatticeContourKernelThreshold ≤ β)
    (reference : Cube → Bool) : Measure (Cube → Bool) :=
  (fullLatticeContourKernelJointLimit β hβ reference).map Prod.fst

instance fullLatticeContourKernelLaw_probability
    (β : ℝ) (hβ : fullLatticeContourKernelThreshold ≤ β)
    (reference : Cube → Bool) : IsProbabilityMeasure
      (fullLatticeContourKernelLaw β hβ reference) := by
  letI := fullLatticeContourKernelJointLimit_probability β hβ reference
  unfold fullLatticeContourKernelLaw
  infer_instance

/-- A finite-window marginal of the full-lattice contour kernel. -/
@[expose] def fullLatticeContourKernelWindowMeasure
    (β : ℝ) (hβ : fullLatticeContourKernelThreshold ≤ β)
    (reference : Cube → Bool) (A : Finset Cube) : Measure (A → Bool) :=
  (fullLatticeContourKernelLaw β hβ reference).map A.restrict

instance fullLatticeContourKernelWindowMeasure_probability
    (β : ℝ) (hβ : fullLatticeContourKernelThreshold ≤ β)
    (reference : Cube → Bool) (A : Finset Cube) : IsProbabilityMeasure
      (fullLatticeContourKernelWindowMeasure β hβ reference A) := by
  unfold fullLatticeContourKernelWindowMeasure
  infer_instance

/-- The finite spin-window laws of the box exhaustion converge in the project's full-`ℓ¹`
total-variation convention to the corresponding marginal of the full-lattice kernel. -/
theorem fullLatticeContourKernelWindow_converges
    (β : ℝ) (hβ : fullLatticeContourKernelThreshold ≤ β)
    (reference : Cube → Bool) (A : Finset Cube) :
    Tendsto (fun m => jointLimitTV
      ((jointLimitWindowLaw (fullLatticeContourBoxJointMeasure β m reference) A ∅).map
        Prod.fst)
      (fullLatticeContourKernelWindowMeasure β hβ reference A)) atTop (𝓝 0) := by
  classical
  let Q := fullLatticeContourKernelJointLimit β hβ reference
  letI : IsProbabilityMeasure Q :=
    fullLatticeContourKernelJointLimit_probability β hβ reference
  have hlim := (fullLatticeContourKernelData.2.2.2 β hβ reference).2 Q
      (fullLatticeContourKernelJointLimit_probability β hβ reference)
      (fullLatticeContourKernelJointLimit_locally β hβ reference)
  have hjoint : Tendsto (fun m => jointLimitTV
      (jointLimitWindowLaw (fullLatticeContourBoxJointMeasure β m reference) A ∅)
      (jointLimitWindowLaw Q A ∅)) atTop (𝓝 0) := hlim A ∅
  have hcontract m : jointLimitTV
      ((jointLimitWindowLaw (fullLatticeContourBoxJointMeasure β m reference) A ∅).map
        Prod.fst)
      ((jointLimitWindowLaw Q A ∅).map Prod.fst) ≤
        jointLimitTV
          (jointLimitWindowLaw (fullLatticeContourBoxJointMeasure β m reference) A ∅)
          (jointLimitWindowLaw Q A ∅) := by
    have h := jointLimitTV_kernel_contraction
      (jointLimitWindowLaw (fullLatticeContourBoxJointMeasure β m reference) A ∅)
      (jointLimitWindowLaw Q A ∅)
      (Kernel.deterministic Prod.fst measurable_fst)
    simpa only [Measure.deterministic_comp_eq_map] using h
  have hmap : ((jointLimitWindowLaw Q A ∅).map Prod.fst) =
      fullLatticeContourKernelWindowMeasure β hβ reference A := by
    rw [fullLatticeContourKernelWindowMeasure, fullLatticeContourKernelLaw]
    change Measure.map Prod.fst (Measure.map (jointLimitProjection A ∅) Q) =
      Measure.map A.restrict (Measure.map Prod.fst Q)
    rw [Measure.map_map measurable_fst (jointLimitProjection_measurable A ∅),
      Measure.map_map (Finset.measurable_restrict A) measurable_fst]
    rfl
  rw [← hmap]
  exact squeeze_zero (fun m => tsum_nonneg (fun _ => abs_nonneg _)) hcontract hjoint

/-- The projected box joint law is exactly the contour box spin-window law. -/
theorem fullLatticeContourBoxWindowMeasure_eq_jointProjection
    (β : ℝ) (m : ℕ) (reference : Cube → Bool) (A : Finset Cube) :
    ((jointLimitWindowLaw (fullLatticeContourBoxJointMeasure β m reference) A ∅).map
      Prod.fst) = (fullLatticeContourBoxWindowPMF β m reference A).toMeasure := by
  classical
  have hrestr : Measurable (fun s : Cube → Bool => A.restrict s) := by
    refine measurable_pi_iff.mpr ?_
    intro v
    exact measurable_pi_apply v.1
  have hwindowMeas : Measurable
      (fun p : (Cube → Bool) × (Empty → Bool) => A.restrict p.1) :=
    hrestr.comp measurable_fst
  change ((fullLatticeContourBoxJointMeasure β m reference).map
      (jointLimitProjection A ∅)).map Prod.fst = _
  rw [Measure.map_map measurable_fst (jointLimitProjection_measurable A ∅)]
  have hfirst : Prod.fst ∘ jointLimitProjection A ∅ =
      fun p : (Cube → Bool) × (Empty → Bool) => A.restrict p.1 := by
    funext p
    rfl
  rw [hfirst, fullLatticeContourBoxJointMeasure]
  rw [Measure.map_map hwindowMeas measurable_prodMk_right]
  have hcomp : (fun p : (Cube → Bool) × (Empty → Bool) => A.restrict p.1) ∘
      (fun s : Cube → Bool => (s, matchingSectorTrivialBase)) =
        fun s => A.restrict s := by
    funext s
    rfl
  rw [hcomp, PMF.toMeasure_map (fun s : Cube → Bool => A.restrict s)
    (fullLatticeContourBoxSpinPMF β m reference) hrestr]
  rfl

/-- Event probabilities in the full-lattice box exhaustion converge to those of the kernel. -/
theorem fullLatticeContourKernelWindow_event_converges
    (β : ℝ) (hβ : fullLatticeContourKernelThreshold ≤ β)
    (reference : Cube → Bool) (A : Finset Cube) (E : Set (A → Bool)) :
    Tendsto (fun m => (fullLatticeContourBoxWindowPMF β m reference A).toMeasure.real E)
      atTop (𝓝 ((fullLatticeContourKernelWindowMeasure β hβ reference A).real E)) := by
  have hconv : Tendsto (fun m => jointLimitTV
      ((fullLatticeContourBoxWindowPMF β m reference A).toMeasure)
      (fullLatticeContourKernelWindowMeasure β hβ reference A)) atTop (𝓝 0) := by
    simpa only [fullLatticeContourBoxWindowMeasure_eq_jointProjection] using
      fullLatticeContourKernelWindow_converges β hβ reference A
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hconv ε hε] with m hm
  have hfinite := jointLimitTV_finiteEvent_le
    (fullLatticeContourBoxWindowPMF β m reference A).toMeasure
    (fullLatticeContourKernelWindowMeasure β hβ reference A) E
  have hnonneg : 0 ≤ jointLimitTV
      ((fullLatticeContourBoxWindowPMF β m reference A).toMeasure)
      (fullLatticeContourKernelWindowMeasure β hβ reference A) := by
    unfold jointLimitTV
    exact tsum_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hfinite (by
    simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hm)

/-- Reference locality for the full-lattice spin kernel, in the event-sup total-variation
convention used by the contour switching estimate. -/
theorem fullLatticeContourKernel_referenceLocality :
    ∃ β₀ : ℝ, ∃ hβ₀ : fullLatticeContourKernelThreshold ≤ β₀,
      ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, ∀ hβ : β₀ ≤ β, ∀ (reference reference' : Cube → Bool)
        (A : Finset Cube) (r : ℕ),
        (∀ x ∈ planarCubeNeighborhood A r, reference x = reference' x) →
        ∀ E : Set (A → Bool),
          |(fullLatticeContourKernelWindowMeasure β
                (le_trans hβ₀ hβ) reference A).real E -
            (fullLatticeContourKernelWindowMeasure β
                (le_trans hβ₀ hβ) reference' A).real E| ≤
              2 * C * (A.card : ℝ) * Real.exp (-c * β * r) := by
  obtain ⟨βp, C, c, hβp, hC, hc, hswitch⟩ := planarContourRestrictedGasTV_radius
  let β₀ := max βp fullLatticeContourKernelThreshold
  let hβ₀ : fullLatticeContourKernelThreshold ≤ β₀ :=
    le_max_right βp fullLatticeContourKernelThreshold
  refine ⟨β₀, hβ₀, C, c, lt_of_lt_of_le hβp
    (le_max_left βp fullLatticeContourKernelThreshold), hC, hc, ?_⟩
  intro β hβ reference reference' A r hagree E
  have hβmax : max βp fullLatticeContourKernelThreshold ≤ β := by
    simpa [β₀] using hβ
  have hβp' : βp ≤ β := le_trans
    (le_max_left βp fullLatticeContourKernelThreshold) hβmax
  have hβkernel : fullLatticeContourKernelThreshold ≤ β := le_trans hβ₀ hβ
  let M := Classical.choose (fullLatticeCubeBox_eventually_contains A) + r
  have hfiniteEvent : ∀ᶠ m : ℕ in atTop,
      |(fullLatticeContourBoxWindowPMF β m reference A).toMeasure.real E -
        (fullLatticeContourBoxWindowPMF β m reference' A).toMeasure.real E| ≤
          2 * C * (A.card : ℝ) * Real.exp (-c * β * r) := by
    refine eventually_atTop.2 ⟨M, ?_⟩
    intro m hm
    have hbox := fullLatticeContourBoxWindow_eventDifference_le_local
      βp C c hβp hC hc hswitch β hβp' reference A r m (by simpa [M] using hm) E
    have hbox' := fullLatticeContourBoxWindow_eventDifference_le_local
      βp C c hβp hC hc hswitch β hβp' reference' A r m (by simpa [M] using hm) E
    have hlocal := fullLatticeReferenceLocalWindowMeasure_eq_of_agree_near
      β reference reference' A r hagree
    have hbox'' :
        |(fullLatticeContourBoxWindowPMF β m reference A).toMeasure.real E -
          (fullLatticeContourBoxWindowPMF β m reference' A).toMeasure.real E| ≤
            2 * C * (A.card : ℝ) * Real.exp (-c * β * r) := by
      have hbox''₁ := hbox
      have hbox''₂ := hbox'
      rw [← hlocal] at hbox''₂
      have hbox''₂' :
          |(fullLatticeReferenceLocalWindowMeasure β reference A r).real E -
            (fullLatticeContourBoxWindowPMF β m reference' A).toMeasure.real E| ≤
              C * (A.card : ℝ) * Real.exp (-c * β * r) := by
        simpa [abs_sub_comm] using hbox''₂
      calc
        _ = |((fullLatticeContourBoxWindowPMF β m reference A).toMeasure.real E -
              (fullLatticeReferenceLocalWindowMeasure β reference A r).real E) +
            ((fullLatticeReferenceLocalWindowMeasure β reference A r).real E -
              (fullLatticeContourBoxWindowPMF β m reference' A).toMeasure.real E)| := by
                congr 1 <;> ring
        _ ≤ |(fullLatticeContourBoxWindowPMF β m reference A).toMeasure.real E -
              (fullLatticeReferenceLocalWindowMeasure β reference A r).real E| +
            |(fullLatticeReferenceLocalWindowMeasure β reference A r).real E -
              (fullLatticeContourBoxWindowPMF β m reference' A).toMeasure.real E| :=
                abs_add_le _ _
        _ ≤ C * (A.card : ℝ) * Real.exp (-c * β * r) +
              C * (A.card : ℝ) * Real.exp (-c * β * r) := add_le_add hbox''₁ hbox''₂'
        _ = _ := by ring
    exact hbox''
  have hleft := fullLatticeContourKernelWindow_event_converges
    β hβkernel reference A E
  have hright := fullLatticeContourKernelWindow_event_converges
    β hβkernel reference' A E
  have hdiff : Tendsto (fun m =>
      |(fullLatticeContourBoxWindowPMF β m reference A).toMeasure.real E -
        (fullLatticeContourBoxWindowPMF β m reference' A).toMeasure.real E|)
      atTop (𝓝 |(fullLatticeContourKernelWindowMeasure β hβkernel reference A).real E -
        (fullLatticeContourKernelWindowMeasure β hβkernel reference' A).real E|) := by
    exact (hleft.sub hright).abs
  exact le_of_tendsto_of_tendsto hdiff tendsto_const_nhds hfiniteEvent

/-- Cutoff-to-restricted-gas event bound on the periodic cylinder. -/
theorem matchingSectorCutoffWindow_eventDifference_le_local :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r m : ℕ),
          matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
            matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference →
          ∀ E : Set (A → Bool),
            |(matchingSectorFixedReferenceCutoffWindowPMF
                β n Θ₁ Θ₂ M m reference A).toMeasure.real E -
              (matchingSectorFixedReferenceLocalWindowMeasure
                β n Θ₁ Θ₂ M reference A r).real E| ≤
              C * (A.card : ℝ) * Real.exp (-c * β * r) := by
  obtain ⟨β₀, C, c, hβ₀, hC, hc, hrestricted⟩ := isingContourKernel_restrictedGasTV
  refine ⟨β₀, C, c, hβ₀, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M reference A r m hlocal E
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal :=
    fun γ => contourBoltzmannActivity β γ
  let S := matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference
  let U := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
  let π := ContourGas.finiteLaw (G := G) z S
  let ρ := ContourGas.finiteLaw (G := G) z U
  have hnear : matchingSectorContoursNear n Θ₁ Θ₂ M S A r = U :=
    matchingSectorContoursNear_fixedInterfaceCutoff_eq
      n Θ₁ Θ₂ M reference A r m hlocal
  have hgas := hrestricted β hβ n Θ₁ Θ₂ M S r A reference
  have hgas' : contourWindowTV π ρ reference A ≤
      C * (A.card : ℝ) * Real.exp (-c * β * r) := by
    simpa [G, z, S, U, hnear] using hgas
  have htv := matchingSectorContourWindowTV_event_le π ρ reference A E
  unfold matchingSectorFixedReferenceLocalWindowMeasure
  rw [matchingSectorFixedReferenceCutoffWindowPMF_eq_finiteGas β n Θ₁ Θ₂ M m reference A,
    matchingSectorFixedReferenceLocalWindowPMF_eq_finiteGas β n Θ₁ Θ₂ M reference A r]
  change |(finiteGasObservablePMF π (contourWindowSpins reference A)).toMeasure.real E -
      (finiteGasObservablePMF ρ (contourWindowSpins reference A)).toMeasure.real E| ≤ _
  rw [finiteGasObservable_measureReal_apply_eq_expectation
      (G := G) (π := π) (f := contourWindowSpins reference A) (E := E),
    finiteGasObservable_measureReal_apply_eq_expectation
      (G := G) (π := ρ) (f := contourWindowSpins reference A) (E := E)]
  exact htv.trans hgas'

/-- Finite-cylinder cutoff window measure as the spin projection of its joint window law. -/
theorem matchingSectorCutoffWindowMeasure_eq_jointProjection
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (m : ℕ) (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) :
    ((jointLimitWindowLaw
      (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference) A ∅).map
        Prod.fst) =
      (matchingSectorFixedReferenceCutoffWindowPMF
        β n Θ₁ Θ₂ M m reference A).toMeasure := by
  classical
  have hrestr : Measurable
      (fun s : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool => A.restrict s) := by
    refine measurable_pi_iff.mpr ?_
    intro v
    exact measurable_pi_apply v.1
  have hwindowMeas : Measurable (fun p :
      ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool)) =>
        A.restrict p.1) := hrestr.comp measurable_fst
  change ((matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference).map
      (jointLimitProjection A ∅)).map Prod.fst = _
  rw [Measure.map_map measurable_fst (jointLimitProjection_measurable A ∅)]
  have hfirst : Prod.fst ∘ jointLimitProjection A ∅ =
      fun p : (CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool) =>
        A.restrict p.1 := by
    funext p
    rfl
  rw [hfirst, matchingSectorFixedReferenceJointMeasure]
  rw [Measure.map_map hwindowMeas measurable_prodMk_right]
  have hcomp : (fun p : (CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) ×
      (Empty → Bool) => A.restrict p.1) ∘
      (fun s => (s, matchingSectorTrivialBase)) = fun s => A.restrict s := by
    funext s
    rfl
  rw [hcomp, matchingSectorFixedReferenceSpinMeasure,
    PMF.toMeasure_map (fun s => A.restrict s)
      (matchingSectorFixedReferenceSpinPMF β n Θ₁ Θ₂ M m reference) hrestr]
  rfl

/-- Event probabilities of the finite-cylinder exhaustion converge to the local-limit kernel. -/
theorem matchingSectorLocalLimitWindow_event_converges
    (β : ℝ) (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β)
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (E : Set (A → Bool)) :
    Tendsto (fun m => (matchingSectorFixedReferenceCutoffWindowPMF
      β n Θ₁ Θ₂ M m reference A).toMeasure.real E) atTop
      (𝓝 (((matchingSectorFixedReferenceLocalLimitJointMeasure
        β hβ n Θ₁ Θ₂ M reference).map
          (fun p => A.restrict p.1)).real E)) := by
  let Q := matchingSectorFixedReferenceLocalLimitJointMeasure β hβ n Θ₁ Θ₂ M reference
  letI : IsProbabilityMeasure Q :=
    matchingSectorFixedReferenceLocalLimitJointMeasure_probability
      β hβ n Θ₁ Θ₂ M reference
  have hlimit : Tendsto (fun m => jointLimitTV
      ((jointLimitWindowLaw
        (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference) A ∅).map
          Prod.fst)
      ((jointLimitWindowLaw Q A ∅).map Prod.fst)) atTop (𝓝 0) := by
    have hTV := matchingSectorFixedReferenceLocalLimitKernel_windowConverges
      β hβ n Θ₁ Θ₂ M reference A
    have hcontract m := jointLimitTV_kernel_contraction
      (jointLimitWindowLaw
        (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference) A ∅)
      (jointLimitWindowLaw Q A ∅)
      (Kernel.deterministic Prod.fst measurable_fst)
    have hcontract' m : jointLimitTV
        ((jointLimitWindowLaw
          (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference) A ∅).map
            Prod.fst)
        ((jointLimitWindowLaw Q A ∅).map Prod.fst) ≤ jointLimitTV
          (jointLimitWindowLaw
            (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference) A ∅)
          (jointLimitWindowLaw Q A ∅) := by
      simpa only [Measure.deterministic_comp_eq_map] using hcontract m
    exact squeeze_zero (fun m => tsum_nonneg (fun _ => abs_nonneg _)) hcontract' hTV
  have hbox m := matchingSectorCutoffWindowMeasure_eq_jointProjection
    β n Θ₁ Θ₂ M m reference A
  have hlimitMap :
      (jointLimitWindowLaw Q A ∅).map Prod.fst = Q.map (fun p => A.restrict p.1) := by
    change Measure.map Prod.fst (Measure.map (jointLimitProjection A ∅) Q) = _
    rw [Measure.map_map measurable_fst (jointLimitProjection_measurable A ∅)]
    congr 1
  have hconv : Tendsto (fun m => jointLimitTV
      ((matchingSectorFixedReferenceCutoffWindowPMF
        β n Θ₁ Θ₂ M m reference A).toMeasure)
      (Q.map (fun p => A.restrict p.1))) atTop (𝓝 0) := by
    simpa only [hbox, hlimitMap] using hlimit
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hconv ε hε] with m hm
  have hfinite := jointLimitTV_finiteEvent_le
    (matchingSectorFixedReferenceCutoffWindowPMF
      β n Θ₁ Θ₂ M m reference A).toMeasure
    (Q.map (fun p => A.restrict p.1)) E
  have hnonneg : 0 ≤ jointLimitTV
      ((matchingSectorFixedReferenceCutoffWindowPMF
        β n Θ₁ Θ₂ M m reference A).toMeasure)
      (Q.map (fun p => A.restrict p.1)) := by
    unfold jointLimitTV
    exact tsum_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hfinite (by
    simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hm)

/-- Cutoff and infinite-height cylinder kernel locality via their common restricted gas. -/
theorem matchingSectorCutoffWindow_to_localLimit_eventDistance :
    ∃ β₀ : ℝ,
      ∃ hβ₀ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
        ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
          ∀ β : ℝ, ∀ hβ : β₀ ≤ β,
            ∀ (n Θ₁ Θ₂ : ℕ+)
              (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
              (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
              (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
              (r m : ℕ),
              matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
                matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference →
              ∀ E : Set (A → Bool),
                |(matchingSectorFixedReferenceCutoffWindowPMF
                    β n Θ₁ Θ₂ M m reference A).toMeasure.real E -
                  ((matchingSectorFixedReferenceLocalLimitJointMeasure
                    β (le_trans hβ₀ hβ) n Θ₁ Θ₂ M reference).map
                      (fun p => A.restrict p.1)).real E| ≤
                  2 * C * (A.card : ℝ) * Real.exp (-c * β * r) := by
  obtain ⟨βp, C, c, hβp, hC, hc, hcutoff⟩ :=
    matchingSectorCutoffWindow_eventDifference_le_local
  let β₀ := max βp matchingSectorFixedReferenceLocalLimitThreshold
  let hβ₀ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀ :=
    le_max_right βp matchingSectorFixedReferenceLocalLimitThreshold
  refine ⟨β₀, hβ₀, C, c, lt_of_lt_of_le hβp
    (le_max_left βp matchingSectorFixedReferenceLocalLimitThreshold), hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M reference A r m hlocal E
  have hβmax : max βp matchingSectorFixedReferenceLocalLimitThreshold ≤ β := by
    simpa [β₀] using hβ
  have hβp' : βp ≤ β :=
    (le_max_left βp matchingSectorFixedReferenceLocalLimitThreshold).trans hβmax
  have hβlimit : matchingSectorFixedReferenceLocalLimitThreshold ≤ β := hβ₀.trans hβ
  let U := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
  let localLaw := matchingSectorFixedReferenceLocalWindowMeasure
    β n Θ₁ Θ₂ M reference A r
  let cutoffLaw := fun k =>
    (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M k reference A).toMeasure
  let limitLaw := (matchingSectorFixedReferenceLocalLimitJointMeasure
    β hβlimit n Θ₁ Θ₂ M reference).map (fun p => A.restrict p.1)
  obtain ⟨m₀, hm₀, hlocal₀⟩ :=
    matchingSectorFixedInterfaceLocalContours_eventually_subset
      n Θ₁ Θ₂ M reference A r
  have hlocalEventually : ∀ᶠ k : ℕ in atTop, U ⊆
      matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M k reference := by
    refine eventually_atTop.2 ⟨m₀, ?_⟩
    intro k hmk
    exact hlocal₀.trans
      (matchingSectorFixedInterfaceCutoff_mono n Θ₁ Θ₂ M reference hmk)
  have hfiniteBound : ∀ᶠ k : ℕ in atTop,
      |(cutoffLaw k).real E - localLaw.real E| ≤
        C * (A.card : ℝ) * Real.exp (-c * β * r) := by
    filter_upwards [hlocalEventually] with k hk
    exact hcutoff β hβp' n Θ₁ Θ₂ M reference A r k hk E
  have hconv := matchingSectorLocalLimitWindow_event_converges
    β hβlimit n Θ₁ Θ₂ M reference A E
  have hdiff : Tendsto (fun k => |(cutoffLaw k).real E - localLaw.real E|)
      atTop (𝓝 |limitLaw.real E - localLaw.real E|) := by
    have hconv' : Tendsto (fun k => (cutoffLaw k).real E - localLaw.real E)
        atTop (𝓝 (limitLaw.real E - localLaw.real E)) := by
      simpa [cutoffLaw, localLaw, limitLaw] using hconv.sub tendsto_const_nhds
    exact hconv'.abs
  have hlimitBound : |limitLaw.real E - localLaw.real E| ≤
      C * (A.card : ℝ) * Real.exp (-c * β * r) :=
    le_of_tendsto_of_tendsto hdiff tendsto_const_nhds hfiniteBound
  have hcut := hcutoff β hβp' n Θ₁ Θ₂ M reference A r m hlocal E
  have hmid : |localLaw.real E - limitLaw.real E| ≤
      C * (A.card : ℝ) * Real.exp (-c * β * r) := by
    simpa [abs_sub_comm] using hlimitBound
  change |(cutoffLaw m).real E - limitLaw.real E| ≤ _
  calc
    _ = |((cutoffLaw m).real E - localLaw.real E) +
        (localLaw.real E - limitLaw.real E)| := by congr 1 <;> ring
    _ ≤ |(cutoffLaw m).real E - localLaw.real E| +
        |localLaw.real E - limitLaw.real E| := abs_add_le _ _
    _ ≤ C * (A.card : ℝ) * Real.exp (-c * β * r) +
        C * (A.card : ℝ) * Real.exp (-c * β * r) := add_le_add hcut hmid
    _ = _ := by ring

/- Statement — `fullLatticeContourKernel_localLimit_existsUnique`
(Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem fullLatticeContourKernel_localLimit_existsUnique :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ (reference : Cube → Bool),
        (∃! Q : Measure ((Cube → Bool) × (Empty → Bool)),
          IsProbabilityMeasure Q ∧ jointLimitLocally
            (fun m => fullLatticeContourBoxJointMeasure β m reference) Q) ∧
        ∀ (Q : Measure ((Cube → Bool) × (Empty → Bool))),
          IsProbabilityMeasure Q → jointLimitLocally
            (fun m => fullLatticeContourBoxJointMeasure β m reference) Q →
          ∀ (A : Finset Cube) (C₀ : Finset Empty),
            Tendsto (fun m => jointLimitTV
              (jointLimitWindowLaw
                (fullLatticeContourBoxJointMeasure β m reference) A C₀)
              (jointLimitWindowLaw Q A C₀)) atTop (𝓝 0)
```

- `β₀,C,c` are uniform constants from the planar path switching estimate.
- `β` and `reference` are the inverse temperature and fixed full-lattice interface spins.
- The unique probability coupling is the local limit of the three-coordinate box exhaustion.
- Every finite spin window converges in full-`ℓ¹` total variation.
- This is the full-lattice construction clause; the cylinder version and its parity bridge are
  supplied by `isingContourKernel_localLimitExistence`. -/

/- Statement — `fullLatticeContourKernel_referenceLocality`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]; event form of the reference-locality clause).

Verbatim Lean statement:

```lean
theorem fullLatticeContourKernel_referenceLocality :
    ∃ β₀ : ℝ, ∃ hβ₀ : fullLatticeContourKernelThreshold ≤ β₀,
      ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, ∀ hβ : β₀ ≤ β, ∀ (reference reference' : Cube → Bool)
        (A : Finset Cube) (r : ℕ),
        (∀ x ∈ planarCubeNeighborhood A r, reference x = reference' x) →
        ∀ E : Set (A → Bool),
          |(fullLatticeContourKernelWindowMeasure β
                (le_trans hβ₀ hβ) reference A).real E -
            (fullLatticeContourKernelWindowMeasure β
                (le_trans hβ₀ hβ) reference' A).real E| ≤
              2 * C * (A.card : ℝ) * Real.exp (-c * β * r)
```

- The reference agreement hypothesis is the common-neighborhood clause.
- The conclusion is the finite-window event total-variation bound, obtained by comparing both
  exhaustion laws with the same restricted planar gas.
- This is a proved subclaim; it does not include the periodic quotient, cutoff, measurability,
  or translation-covariance clauses of the graph node. -/

/- Statement — `matchingSectorCutoffWindow_to_localLimit_eventDistance`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]; event form of the cutoff clause).

Verbatim Lean statement:

```lean
theorem matchingSectorCutoffWindow_to_localLimit_eventDistance :
    ∃ β₀ : ℝ,
      ∃ hβ₀ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
        ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
          ∀ β : ℝ, ∀ hβ : β₀ ≤ β,
            ∀ (n Θ₁ Θ₂ : ℕ+)
              (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
              (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
              (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
              (r m : ℕ),
              matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
                matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference →
              ∀ E : Set (A → Bool),
                |(matchingSectorFixedReferenceCutoffWindowPMF
                    β n Θ₁ Θ₂ M m reference A).toMeasure.real E -
                  ((matchingSectorFixedReferenceLocalLimitJointMeasure
                    β (le_trans hβ₀ hβ) n Θ₁ Θ₂ M reference).map
                      (fun p => A.restrict p.1)).real E| ≤
                  2 * C * (A.card : ℝ) * Real.exp (-c * β * r)
```

- The cutoff containment hypothesis places the shared restricted gas inside the cutoff family.
- The conclusion compares the cutoff window law with the infinite-height cylinder kernel.
- This is the cylinder cutoff subclaim; periodic-to-full-lattice pullback is not part of it. -/

end TiltedIsing.Impl.Ising
end

