-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.JointCutoffTranslateError
public import TiltedIsing.Impl.Ising.OneSheetProposition
public import TiltedIsing.Impl.Ising.OneSheetSummable
import Mathlib

/-!
# Node-facing translate-tail estimates

This module transports the finite-cylinder one-sheet tail bound to every allowed physical
vertical translate. The support and quotient-distance bridge is in
`JointCutoffTranslateError.lean` (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]).
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.RGExternalDraft

/-- The physical disagreement plaquettes of a rooted interface, transported to its matching
sector. This is the fixed infinite-height support used in the source rooted weight. -/
@[expose] noncomputable def physicalMatchingRootSupport
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) :=
  (physicalInterfaceRootSupport n Θ₁ Θ₂ I).map
    (physicalMatchingPlaquetteEquiv M hM).toEmbedding

private theorem physicalMatchingPlaquetteEquiv_verticalShift
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (k : ℤ)
    (p : PhysicalQuotientPlaquette n Θ₁ Θ₂) :
    physicalMatchingPlaquetteEquiv M hM
        (physicalQuotientVerticalShift n Θ₁ Θ₂ k p) =
      matchingSectorPlaquetteTranslation M (0, 0, k)
        (physicalMatchingPlaquetteEquiv M hM p) := by
  rcases p with ⟨q, i⟩
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
  change physicalMatchingPlaquetteEquiv M hM
      (QuotientAddGroup.mk (c + (0, 0, k)), i) = _
  simp [matchingSectorPlaquetteTranslation, physicalMatchingPlaquetteEquiv_mk,
    ← QuotientAddGroup.mk_add]

private theorem physicalMatchingShiftedSupport_eq_rootSupportTranslate
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (k : ℤ) :
    physicalMatchingShiftedSupport M hM I k =
      (physicalMatchingRootSupport M hM I).map
        (matchingSectorPlaquetteTranslation M (0, 0, k)).toEmbedding := by
  classical
  ext p
  change p ∈ (physicalQuotientShiftedSupport n Θ₁ Θ₂ k
      (physicalInterfaceRootSupport n Θ₁ Θ₂ I)).map
        (physicalMatchingPlaquetteEquiv M hM).toEmbedding ↔
    p ∈ (physicalMatchingRootSupport M hM I).map
      (matchingSectorPlaquetteTranslation M (0, 0, k)).toEmbedding
  constructor
  · intro hp
    rcases Finset.mem_map.mp hp with ⟨q, hq, hqp⟩
    rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, hqshift⟩
    have hroot : physicalMatchingPlaquetteEquiv M hM q₀ ∈
        physicalMatchingRootSupport M hM I := by
      change physicalMatchingPlaquetteEquiv M hM q₀ ∈
        (physicalInterfaceRootSupport n Θ₁ Θ₂ I).map
          (physicalMatchingPlaquetteEquiv M hM).toEmbedding
      exact Finset.mem_map.mpr ⟨q₀, hq₀, rfl⟩
    have hEq : matchingSectorPlaquetteTranslation M (0, 0, k)
        (physicalMatchingPlaquetteEquiv M hM q₀) = p := by
      calc
        _ = physicalMatchingPlaquetteEquiv M hM
            (physicalQuotientVerticalShift n Θ₁ Θ₂ k q₀) :=
              (physicalMatchingPlaquetteEquiv_verticalShift M hM k q₀).symm
        _ = physicalMatchingPlaquetteEquiv M hM q := by rw [hqshift]
        _ = p := hqp
    exact Finset.mem_map.mpr ⟨physicalMatchingPlaquetteEquiv M hM q₀,
      hroot, hEq⟩
  · intro hp
    rcases Finset.mem_map.mp hp with ⟨q, hq, hqp⟩
    rcases Finset.mem_map.mp hq with ⟨q₀, hq₀, hqroot⟩
    have hEq : physicalMatchingPlaquetteEquiv M hM
        (physicalQuotientVerticalShift n Θ₁ Θ₂ k q₀) = p := by
      calc
        _ = matchingSectorPlaquetteTranslation M (0, 0, k)
            (physicalMatchingPlaquetteEquiv M hM q₀) :=
              physicalMatchingPlaquetteEquiv_verticalShift M hM k q₀
        _ = matchingSectorPlaquetteTranslation M (0, 0, k) q :=
              congrArg (matchingSectorPlaquetteTranslation M (0, 0, k)) hqroot
        _ = p := hqp
    change p ∈ (physicalQuotientShiftedSupport n Θ₁ Θ₂ k
      (physicalInterfaceRootSupport n Θ₁ Θ₂ I)).map
        (physicalMatchingPlaquetteEquiv M hM).toEmbedding
    exact Finset.mem_map.mpr ⟨physicalQuotientVerticalShift n Θ₁ Θ₂ k q₀,
      Finset.mem_image.mpr ⟨q₀, hq₀, rfl⟩,
      hEq⟩

/-- **Statement — finite-band potential error for one translate**
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]).

Verbatim Lean statement:

```lean
theorem physicalBandCorrection_boundary_error (hP : RootedPolymerConvergenceInput) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
        (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
        (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
        (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (k : ℤ)
        (hk : InterfaceFitsBand n Θ₁ Θ₂ I.1.1 N k),
        |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N
            (physicalBandErasureInterface
              (physicalInterfaceBandOfShift I ⟨k, hk⟩)) -
          clusterPotential (matchingSectorUrsellTupleTerm β)
            matchingSectorUrsellTupleTouches (physicalMatchingRootSupport M hM I)| ≤
          C * Real.exp (-c * β) *
            Real.exp (-(β / 24) *
              matchingSectorInterfaceBoundaryDistance
                (physicalMatchingShiftedSupport M hM I k)
                (matchingSectorUrsellTupleBoundary M N)) *
            (physicalMatchingShiftedSupport M hM I k).card
```

* Large inverse temperature and constants: `β₀`, `β`, `C`, and `c`.
* Periodic matching sector and fixed root: `M`, `hM`, and `I`.
* A translate fitting the finite band: `k` and `hk`.
* Finite normalized correction: `oneSheetNormalizedLogCorrection` on the actual band config.
* Infinite rooted potential: `clusterPotential` on the transported root support.
* Boundary-tail factor: the quotient distance to the matching-cylinder slab boundary. -/
theorem physicalBandCorrection_boundary_error (hP : RootedPolymerConvergenceInput) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
        (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
        (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
        (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (k : ℤ)
        (hk : InterfaceFitsBand n Θ₁ Θ₂ I.1.1 N k),
        |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N
            (physicalBandErasureInterface
              (physicalInterfaceBandOfShift I ⟨k, hk⟩)) -
          clusterPotential (matchingSectorUrsellTupleTerm β)
            matchingSectorUrsellTupleTouches (physicalMatchingRootSupport M hM I)| ≤
          C * Real.exp (-c * β) *
            Real.exp (-(β / 24) *
              matchingSectorInterfaceBoundaryDistance
                (physicalMatchingShiftedSupport M hM I k)
                (matchingSectorUrsellTupleBoundary M N)) *
            (physicalMatchingShiftedSupport M hM I k).card := by
  classical
  obtain ⟨C, c, β₁, hC, hc, hβ₁, hOne⟩ := prop_ising_one_sheet_contours hP
  obtain ⟨β₂, hβ₂, hU⟩ := ising_U_clusters_summable hP
  let β₀ := max β₁ β₂
  refine ⟨C, c, β₀, hC, hc, lt_of_lt_of_le hβ₁ (le_max_left _ _), ?_⟩
  intro β hβ n Θ₁ Θ₂ N M hM I k hk
  let J := physicalInterfaceBandOfShift I ⟨k, hk⟩
  let Iₖ := physicalBandErasureInterface J
  let F := oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N Iₖ M hM
  have hβ₁' : β₁ ≤ β := le_trans (le_max_left _ _) hβ
  have hβ₂' : β₂ ≤ β := le_trans (le_max_right _ _) hβ
  have hdata := hOne β hβ₁' n Θ₁ Θ₂ N M hM Iₖ Iₖ
  rcases hdata with ⟨_, hAbs, _, _, _, _, hBoundary, _, _⟩
  have hUeq := hU β hβ₂' n Θ₁ Θ₂ N Iₖ
  have hcut := isingNormalizedCorrection_eq_commonCutoffPotential
    N β Iₖ M hM hUeq.2 hAbs
  have hspin : Iₖ.1.1 = interfaceVerticalTranslate I.1.1 k := by
    rfl
  have hSupport : physicalMatchingShiftedSupport M hM I k = F.support :=
    physicalMatchingFiniteInterface_support_eq_shiftedRoot M hM N Iₖ I k hspin
  have hInfinite :
      clusterPotential (matchingSectorUrsellTupleTerm β)
        matchingSectorUrsellTupleTouches F.support =
      clusterPotential (matchingSectorUrsellTupleTerm β)
        matchingSectorUrsellTupleTouches (physicalMatchingRootSupport M hM I) := by
    calc
      clusterPotential (matchingSectorUrsellTupleTerm β)
          matchingSectorUrsellTupleTouches F.support =
        clusterPotential (matchingSectorUrsellTupleTerm β)
          matchingSectorUrsellTupleTouches (physicalMatchingShiftedSupport M hM I k) := by
            rw [hSupport]
      _ = clusterPotential (matchingSectorUrsellTupleTerm β)
          matchingSectorUrsellTupleTouches
            ((physicalMatchingRootSupport M hM I).map
              (matchingSectorPlaquetteTranslation M (0, 0, k)).toEmbedding) := by
            rw [physicalMatchingShiftedSupport_eq_rootSupportTranslate]
      _ = clusterPotential (matchingSectorUrsellTupleTerm β)
          matchingSectorUrsellTupleTouches (physicalMatchingRootSupport M hM I) :=
            matchingSectorUrsellPotential_translationCovariant M β
              (physicalMatchingRootSupport M hM I) (0, 0, k)
  have htail := hBoundary F.support N
  have hdist : matchingSectorInterfaceBoundaryDistance F.support
      (matchingSectorUrsellTupleBoundary M N) =
        matchingSectorInterfaceBoundaryDistance
          (physicalMatchingShiftedSupport M hM I k)
          (matchingSectorUrsellTupleBoundary M N) := by rw [hSupport]
  have hcard : F.support.card = (physicalMatchingShiftedSupport M hM I k).card :=
    congrArg Finset.card hSupport.symm
  calc
    |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N Iₖ -
        clusterPotential (matchingSectorUrsellTupleTerm β)
          matchingSectorUrsellTupleTouches (physicalMatchingRootSupport M hM I)| =
      |clusterPotentialAtCutoff (matchingSectorUrsellTupleTerm β)
          matchingSectorUrsellTupleTouches (matchingSectorUrsellTupleAdmitted M)
          F.support N -
        clusterPotential (matchingSectorUrsellTupleTerm β)
          matchingSectorUrsellTupleTouches F.support| := by rw [hcut, hInfinite]
    _ ≤ C * Real.exp (-c * β) *
        Real.exp (-(β / 24) *
          matchingSectorInterfaceBoundaryDistance F.support
            (matchingSectorUrsellTupleBoundary M N)) * F.support.card := htail
    _ = C * Real.exp (-c * β) *
        Real.exp (-(β / 24) *
          matchingSectorInterfaceBoundaryDistance (physicalMatchingShiftedSupport M hM I k)
            (matchingSectorUrsellTupleBoundary M N)) *
        (physicalMatchingShiftedSupport M hM I k).card := by rw [hdist, hcard]

/-- Uniform geometric bound for the finite-band boundary factors
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). The slope bound makes the tilted height
Lipschitz constant uniform; the endpoint-clearance lemma then makes the sum independent
of the interface and of the band height. -/
theorem physicalBand_boundaryTail_sum
    (s β : ℝ) (hs : 0 ≤ s)
    {n Θ₁ Θ₂ : ℕ+} (hθ₁ : ((Θ₁ : ℕ) : ℝ) / (n : ℕ) ≤ s)
    (hθ₂ : ((Θ₂ : ℕ) : ℝ) / (n : ℕ) ≤ s)
    (hβ : 48 * (1 + 2 * s) ≤ β)
    (N : ℕ) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    (∑ k : PhysicalInterfaceBandShifts I N,
      Real.exp (-(β / 24) *
        (matchingSectorInterfaceBoundaryDistance
          (physicalMatchingShiftedSupport M hM I k.1)
          (matchingSectorUrsellTupleBoundary M N) : ℝ))) ≤
      2 * Real.exp (2 * (1 + 2 * s)) / (1 - Real.exp (-1)) := by
  classical
  let Kmax : ℝ := 1 + 2 * s
  let f : ℕ → ℝ := fun j => Real.exp (-(j : ℝ))
  let r : ℝ := Real.exp (-1)
  have hKmax : 0 < Kmax := by dsimp [Kmax]; linarith
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := by
    dsimp [r]
    rw [Real.exp_lt_one_iff]
    norm_num
  have hpow (j : ℕ) : f j = r ^ j := by
    dsimp [f, r]
    rw [← Real.exp_nat_mul (-1) j]
    congr 1
    push_cast
    ring
  have hfsumm : Summable f := by
    convert summable_geometric_of_lt_one hr0 hr1 using 1
    ext j
    exact hpow j
  have hftsum : (∑' j : ℕ, f j) = (1 - r)⁻¹ := by
    rw [show (fun j : ℕ => f j) = fun j => r ^ j by funext j; exact hpow j]
    exact tsum_geometric_of_lt_one hr0 hr1
  obtain ⟨lo, hi, hinterval⟩ := physicalInterfaceBandShifts_isInterval I N
  letI := physicalInterfaceBandShiftsFintype I N
  let leftIndex : PhysicalInterfaceBandShifts I N → ℕ := fun k => (k.1 - lo).toNat
  let rightIndex : PhysicalInterfaceBandShifts I N → ℕ := fun k => (hi - k.1).toNat
  have hleftInj : Function.Injective leftIndex := by
    intro a b hab
    apply Subtype.ext
    have ha : 0 ≤ a.1 - lo := by
      have h := (hinterval a.1).mp a.2
      omega
    have hb : 0 ≤ b.1 - lo := by
      have h := (hinterval b.1).mp b.2
      omega
    have hab' : (a.1 - lo).toNat = (b.1 - lo).toNat := by
      simpa [leftIndex] using hab
    have hab'' : ((a.1 - lo).toNat : ℤ) = ((b.1 - lo).toNat : ℤ) :=
      congrArg (fun x : ℕ => (x : ℤ)) hab'
    rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb] at hab''
    omega
  have hrightInj : Function.Injective rightIndex := by
    intro a b hab
    apply Subtype.ext
    have ha : 0 ≤ hi - a.1 := by
      have h := (hinterval a.1).mp a.2
      omega
    have hb : 0 ≤ hi - b.1 := by
      have h := (hinterval b.1).mp b.2
      omega
    have hab' : (hi - a.1).toNat = (hi - b.1).toNat := by
      simpa [rightIndex] using hab
    have hab'' : ((hi - a.1).toNat : ℤ) = ((hi - b.1).toNat : ℤ) :=
      congrArg (fun x : ℕ => (x : ℤ)) hab'
    rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb] at hab''
    omega
  have hleftSum :
      (∑ k : PhysicalInterfaceBandShifts I N, f (leftIndex k)) ≤ ∑' j : ℕ, f j := by
    let e : PhysicalInterfaceBandShifts I N ↪ ℕ := ⟨leftIndex, hleftInj⟩
    calc
      (∑ k : PhysicalInterfaceBandShifts I N, f (leftIndex k)) =
          ∑ j ∈ Finset.map e Finset.univ, f j := by
        symm
        rw [Finset.sum_map]
        simp [e]
      _ ≤ ∑' j : ℕ, f j := hfsumm.sum_le_tsum _ (by
        intro j hj
        exact le_of_lt (Real.exp_pos _))
  have hrightSum :
      (∑ k : PhysicalInterfaceBandShifts I N, f (rightIndex k)) ≤ ∑' j : ℕ, f j := by
    let e : PhysicalInterfaceBandShifts I N ↪ ℕ := ⟨rightIndex, hrightInj⟩
    calc
      (∑ k : PhysicalInterfaceBandShifts I N, f (rightIndex k)) =
          ∑ j ∈ Finset.map e Finset.univ, f j := by
        symm
        rw [Finset.sum_map]
        simp [e]
      _ ≤ ∑' j : ℕ, f j := hfsumm.sum_le_tsum _ (by
        intro j hj
        exact le_of_lt (Real.exp_pos _))
  have hpoint (k : PhysicalInterfaceBandShifts I N) :
      Real.exp (-(β / 24) *
        (matchingSectorInterfaceBoundaryDistance
          (physicalMatchingShiftedSupport M hM I k.1)
          (matchingSectorUrsellTupleBoundary M N) : ℝ)) ≤
        Real.exp (2 * Kmax) * (f (leftIndex k) + f (rightIndex k)) := by
    have hkInt := (hinterval k.1).mp k.2
    have hlo : lo ≤ k.1 := hkInt.1
    have hhi : k.1 ≤ hi := hkInt.2
    have hfitLo : InterfaceFitsBand n Θ₁ Θ₂ I.1.1 N lo :=
      (hinterval lo).mpr ⟨le_rfl, le_trans hlo hhi⟩
    have hfitHi : InterfaceFitsBand n Θ₁ Θ₂ I.1.1 N hi :=
      (hinterval hi).mpr ⟨le_trans hlo hhi, le_rfl⟩
    let Ik := physicalBandErasureInterface (physicalInterfaceBandOfShift I k)
    have hspin : Ik.1.1 = interfaceVerticalTranslate I.1.1 k.1 := rfl
    have hSupport := physicalMatchingFiniteInterface_support_eq_shiftedRoot
      M hM N Ik I k.1 hspin
    have hclear := physicalMatchingRoot_shift_boundaryDistance
      M hM N Ik I k.1 lo hi hspin hlo hhi hfitLo hfitHi
    let d := matchingSectorInterfaceBoundaryDistance
      (physicalMatchingShiftedSupport M hM I k.1)
      (matchingSectorUrsellTupleBoundary M N)
    have hclear' :
        (min (k.1 - lo) (hi - k.1) : ℝ) ≤ Kmax * (d : ℝ) + Kmax := by
      have hK :
          1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ) ≤ Kmax := by
        dsimp [Kmax]
        linarith
      have hdn : 0 ≤ (matchingSectorInterfaceBoundaryDistance
          (oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N Ik M hM).support
          (matchingSectorUrsellTupleBoundary M N) : ℝ) := by positivity
      have hclearD :
          (min (k.1 - lo) (hi - k.1) : ℝ) ≤
            (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) *
              (d : ℝ) +
            (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) := by
        simpa [d, hSupport] using hclear
      refine le_trans hclearD ?_
      nlinarith [mul_nonneg (sub_nonneg.mpr hK) hdn]
    have hleftNat : 0 ≤ k.1 - lo := by omega
    have hrightNat : 0 ≤ hi - k.1 := by omega
    let jn := min (leftIndex k) (rightIndex k)
    let j : ℝ := jn
    have hminZ : (min (leftIndex k) (rightIndex k) : ℤ) =
        min (k.1 - lo) (hi - k.1) := by
      calc
        (min (leftIndex k) (rightIndex k) : ℤ) =
            min ((leftIndex k : ℕ) : ℤ) ((rightIndex k : ℕ) : ℤ) := by norm_cast
        _ = min (k.1 - lo) (hi - k.1) := by
          dsimp [leftIndex, rightIndex]
          rw [Int.toNat_of_nonneg hleftNat, Int.toNat_of_nonneg hrightNat]
    have hmincast : (min (k.1 - lo) (hi - k.1) : ℝ) = j := by
      dsimp [j, jn]
      exact_mod_cast hminZ.symm
    have hjbound : j ≤ Kmax * (d : ℝ) + Kmax := by
      simpa [hmincast, j] using hclear'
    have hdNonneg : 0 ≤ (d : ℝ) := by positivity
    have hβK : 2 * Kmax ≤ β / 24 := by
      change 2 * (1 + 2 * s) ≤ β / 24
      linarith
    have hbase :
        Real.exp (-(β / 24) * (d : ℝ)) ≤ Real.exp (2 * Kmax) * Real.exp (-j) := by
      by_cases hj : j ≤ 2 * Kmax
      · have hleft : Real.exp (-(β / 24) * (d : ℝ)) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have hβnonneg : 0 ≤ β / 24 := by linarith
          nlinarith
        have hright : 1 ≤ Real.exp (2 * Kmax) * Real.exp (-j) := by
          rw [← Real.exp_zero, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        exact le_trans hleft hright
      · have hmul : j ≤ 2 * Kmax * (d : ℝ) := by
          have : Kmax * (d : ℝ) ≥ j - Kmax := by linarith
          nlinarith [hKmax]
        have hexpArg : -(β / 24) * (d : ℝ) ≤ 2 * Kmax - j := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hβK) hdNonneg]
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr hexpArg
    have hminExp : Real.exp (-j) ≤ f (leftIndex k) + f (rightIndex k) := by
      by_cases hab : leftIndex k ≤ rightIndex k
      · have hj' : jn = leftIndex k := min_eq_left hab
        have hjReal : j = (leftIndex k : ℝ) := by
          dsimp [j, jn]
          exact_mod_cast hj'
        rw [hjReal]
        dsimp [f]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · have hba : rightIndex k ≤ leftIndex k := Nat.le_of_lt (lt_of_not_ge hab)
        have hj' : jn = rightIndex k := min_eq_right hba
        have hjReal : j = (rightIndex k : ℝ) := by
          dsimp [j, jn]
          exact_mod_cast hj'
        rw [hjReal]
        dsimp [f]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
    calc
      _ ≤ Real.exp (2 * Kmax) * Real.exp (-j) := hbase
      _ ≤ Real.exp (2 * Kmax) * (f (leftIndex k) + f (rightIndex k)) :=
        mul_le_mul_of_nonneg_left hminExp (Real.exp_nonneg _)
  calc
    _ ≤ ∑ k : PhysicalInterfaceBandShifts I N,
        Real.exp (2 * Kmax) * (f (leftIndex k) + f (rightIndex k)) :=
          Finset.sum_le_sum fun k _ => hpoint k
    _ = Real.exp (2 * Kmax) *
        ((∑ k : PhysicalInterfaceBandShifts I N, f (leftIndex k)) +
          ∑ k : PhysicalInterfaceBandShifts I N, f (rightIndex k)) := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ Real.exp (2 * Kmax) * (2 * (∑' j : ℕ, f j)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
          calc
            (∑ k : PhysicalInterfaceBandShifts I N, f (leftIndex k)) +
                ∑ k : PhysicalInterfaceBandShifts I N, f (rightIndex k) ≤
              (∑' j : ℕ, f j) + ∑' j : ℕ, f j := add_le_add hleftSum hrightSum
            _ = 2 * (∑' j : ℕ, f j) := by ring
    _ = 2 * Real.exp (2 * (1 + 2 * s)) / (1 - Real.exp (-1)) := by
          rw [hftsum]
          dsimp [Kmax, r]
          ring

/-- The slope-uniform constant for the geometric series of boundary factors. -/
@[expose] def physicalBandBoundaryTailConstant (s : ℝ) : ℝ :=
  2 * Real.exp (2 * (1 + 2 * s)) / (1 - Real.exp (-1))

/-- **Statement — `prop:ising-joint-cutoff#translate-error`**
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]).

Verbatim Lean statement:

```lean
theorem prop_ising_joint_cutoff_translate_error (hP : RootedPolymerConvergenceInput) :
    ∀ s : ℝ, 0 ≤ s →
      ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
        ∀ β : ℝ, β₀ ≤ β → ∀ (n Θ₁ Θ₂ : ℕ+)
          (hθ₁ : ((Θ₁ : ℕ) : ℝ) / (n : ℕ) ≤ s)
          (hθ₂ : ((Θ₂ : ℕ) : ℝ) / (n : ℕ) ≤ s) (N : ℕ)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
          (I : PhysicalInterfaceRoot n Θ₁ Θ₂),
          (∃ lo hi : ℤ,
            ∀ k : ℤ, InterfaceFitsBand n Θ₁ Θ₂ I.1.1 N k ↔ lo ≤ k ∧ k ≤ hi) ∧
          (∑ k : PhysicalInterfaceBandShifts I N,
            |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N
                (physicalBandErasureInterface (physicalInterfaceBandOfShift I k)) -
              clusterPotential (matchingSectorUrsellTupleTerm β)
                matchingSectorUrsellTupleTouches (physicalMatchingRootSupport M hM I)| ≤
            C * Real.exp (-c * β) * (physicalMatchingRootSupport M hM I).card)
```

* The large-`β` threshold and one-sheet constants: `β₀`, `C`, `c`, and `hP`.
* The compact slope range: `s`, `hθ₁`, and `hθ₂`.
* The actual periodic sector and rooted interface: `M`, `hM`, and `I`.
* The interval of fitting shifts: the first conjunct.
* The sum of finite-to-infinite potential errors: the second conjunct, using the uniform
  geometric tail and the common interface support cardinality. -/
theorem prop_ising_joint_cutoff_translate_error
    (hP : RootedPolymerConvergenceInput) :
    ∀ s : ℝ, 0 ≤ s →
      ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
        ∀ β : ℝ, β₀ ≤ β → ∀ (n Θ₁ Θ₂ : ℕ+)
          (hθ₁ : ((Θ₁ : ℕ) : ℝ) / (n : ℕ) ≤ s)
          (hθ₂ : ((Θ₂ : ℕ) : ℝ) / (n : ℕ) ≤ s) (N : ℕ)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
          (I : PhysicalInterfaceRoot n Θ₁ Θ₂),
          (∃ lo hi : ℤ,
            ∀ k : ℤ, InterfaceFitsBand n Θ₁ Θ₂ I.1.1 N k ↔ lo ≤ k ∧ k ≤ hi) ∧
          (∑ k : PhysicalInterfaceBandShifts I N,
            |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N
                (physicalBandErasureInterface (physicalInterfaceBandOfShift I k)) -
              clusterPotential (matchingSectorUrsellTupleTerm β)
                matchingSectorUrsellTupleTouches (physicalMatchingRootSupport M hM I)| ≤
            C * Real.exp (-c * β) * (physicalMatchingRootSupport M hM I).card) := by
  obtain ⟨C₀, c₀, β₁, hC₀, hc₀, hβ₁, hOne⟩ :=
    physicalBandCorrection_boundary_error hP
  intro s hs
  let Ctail := physicalBandBoundaryTailConstant s
  let C := C₀ * Ctail
  let β₀ := max β₁ (48 * (1 + 2 * s))
  have hr : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have htailPos : 0 < Ctail := by
    dsimp [Ctail, physicalBandBoundaryTailConstant]
    positivity
  have hβ₀pos : 0 < β₀ := by
    dsimp [β₀]
    positivity
  refine ⟨C, c₀, β₀, mul_pos hC₀ htailPos, hc₀, hβ₀pos, ?_⟩
  intro β hβ n Θ₁ Θ₂ hθ₁ hθ₂ N M hM I
  have hβOne : β₁ ≤ β := le_trans (le_max_left _ _) hβ
  have hβTail : 48 * (1 + 2 * s) ≤ β := by
    dsimp [β₀] at hβ
    exact le_trans (le_max_right _ _) hβ
  have hInterval := physicalInterfaceBandShifts_isInterval I N
  refine ⟨hInterval, ?_⟩
  have hsumTail := physicalBand_boundaryTail_sum s β hs hθ₁ hθ₂ hβTail N M hM I
  have hrootCard : ∀ k : PhysicalInterfaceBandShifts I N,
      (physicalMatchingShiftedSupport M hM I k.1).card =
        (physicalMatchingRootSupport M hM I).card := by
    intro k
    rw [physicalMatchingShiftedSupport_eq_rootSupportTranslate]
    simp
  have hpoint (k : PhysicalInterfaceBandShifts I N) :
      |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N
          (physicalBandErasureInterface (physicalInterfaceBandOfShift I k)) -
        clusterPotential (matchingSectorUrsellTupleTerm β)
          matchingSectorUrsellTupleTouches (physicalMatchingRootSupport M hM I)| ≤
        C₀ * Real.exp (-c₀ * β) *
          Real.exp (-(β / 24) *
            (matchingSectorInterfaceBoundaryDistance
              (physicalMatchingShiftedSupport M hM I k.1)
              (matchingSectorUrsellTupleBoundary M N) : ℝ)) *
          (physicalMatchingRootSupport M hM I).card := by
    rw [← hrootCard k]
    exact hOne β hβOne n Θ₁ Θ₂ N M hM I k.1 k.2
  have hArea : 0 ≤ (physicalMatchingRootSupport M hM I).card := by positivity
  calc
    _ ≤ ∑ k : PhysicalInterfaceBandShifts I N,
        C₀ * Real.exp (-c₀ * β) *
          Real.exp (-(β / 24) *
            (matchingSectorInterfaceBoundaryDistance
              (physicalMatchingShiftedSupport M hM I k.1)
              (matchingSectorUrsellTupleBoundary M N) : ℝ)) *
          (physicalMatchingRootSupport M hM I).card :=
        Finset.sum_le_sum fun k _ => hpoint k
    _ = C₀ * Real.exp (-c₀ * β) *
        (physicalMatchingRootSupport M hM I).card *
          (∑ k : PhysicalInterfaceBandShifts I N,
            Real.exp (-(β / 24) *
              (matchingSectorInterfaceBoundaryDistance
                (physicalMatchingShiftedSupport M hM I k.1)
                (matchingSectorUrsellTupleBoundary M N) : ℝ))) := by
          calc
            _ = ∑ k : PhysicalInterfaceBandShifts I N,
                (C₀ * Real.exp (-c₀ * β) *
                  (physicalMatchingRootSupport M hM I).card) *
                  Real.exp (-(β / 24) *
                    (matchingSectorInterfaceBoundaryDistance
                      (physicalMatchingShiftedSupport M hM I k.1)
                      (matchingSectorUrsellTupleBoundary M N) : ℝ)) := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  ring
            _ = _ := (Finset.mul_sum Finset.univ _ _).symm
    _ ≤ C₀ * Real.exp (-c₀ * β) *
        (physicalMatchingRootSupport M hM I).card * Ctail := by
          exact mul_le_mul_of_nonneg_left hsumTail (by positivity)
    _ = C * Real.exp (-c₀ * β) * (physicalMatchingRootSupport M hM I).card := by
          dsimp [C, Ctail, physicalBandBoundaryTailConstant]
          ring

end TiltedIsing.Impl.Ising

end
