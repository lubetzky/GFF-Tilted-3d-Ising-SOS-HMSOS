-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.IsingTheoremConditionalNormalization
public import TiltedIsing.Impl.Transfer.PhysicalInterfacePartitionIdentity
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetParent
public import TiltedIsing.Impl.Interface.InterfacePerturbationInstance
public import TiltedIsing.Impl.Sos.ConditionalLocalityImageReference
import TiltedIsing.Impl.Interface.ProjectionReferenceArea
import TiltedIsing.Impl.Ising.RestrictedGasNode

/-! # Partition and area estimates on the physical Ising root carrier -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing TiltedIsing.Impl.Ising TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open TiltedIsing.Impl.RGExternalDraft
open Filter Topology
open scoped ENNReal

/-- The empty-contact instance of the area-moment statement (the proof of Proposition 6.19 [`prop:physical-interface-law`]).
The normalized atom masses and area observable are those of the physical law. -/
def IsingUnperturbedEnergyMomentStatement : Prop :=
  ∃ C β₀ : ℝ, 0 < C ∧ ∀ {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) (β : ℝ), β₀ ≤ β →
    (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
      physicalInterfaceRootProbability emptyInterfacePerturbation β hn φ hφ I *
        (isingEnergy n I.1.1 : ℝ≥0∞)) ≤
      ENNReal.ofReal (C * torusArea n Θ₁ Θ₂)

/-- Exact type of the `physicalInterfaceMatchingFiber_unperturbedBudgetIdentity`.
This is the carrier reindexing needed to use the positive-budget fiber bound in
the physical partition identity at zero perturbation (the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
def IsingUnperturbedMatchingFiberBudgetIdentity : Prop :=
  ∀ {n Θ₁ Θ₂ : ℕ+} (_hn : 3 ≤ (n : ℕ))
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (t : ℝ),
    (∑' J : InterfaceMatchingFiber M.1,
      ENNReal.ofReal (Real.exp (-t *
        ((isingEnergy n J.1.1 : ℝ) - torusArea n Θ₁ Θ₂)))) =
      interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t
        (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M)

/-- Sum the positive-budget upper bound over the actual matching fibers. The
common-strip ratio converts this sum to the physical ground-state count. -/
theorem isingUnperturbedRootPartition_budgetBound_of_matchingFiber
    (hFiber : IsingUnperturbedMatchingFiberBudgetIdentity) : ∃ C t₀ : ℝ, 0 < C ∧ ∀ {n Θ₁ Θ₂ : ℕ+}
      (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
      (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) (t : ℝ), t₀ ≤ t →
      physicalInterfaceRootPartitionENN emptyInterfacePerturbation t hn φ hφ ≤
        ENNReal.ofReal ((Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
          Real.exp (interfacePositiveBudgetRate C t * torusArea n Θ₁ Θ₂)) := by
  obtain ⟨C, tB, hC, hbudget⟩ := interfacePositiveBudget_prop
  obtain ⟨tP, hpartition⟩ := physicalInterface_partitionIdentity
    emptyInterfacePerturbation
  let t₀ := max tB tP
  refine ⟨C, t₀, hC, ?_⟩
  intro n Θ₁ Θ₂ hn φ hφ t ht
  have htB : tB ≤ t := le_trans (le_max_left _ _) ht
  have htP : tP ≤ t := le_trans (le_max_right _ _) ht
  let r : ℝ := ((n : ℕ) : ℝ)^2 /
    ((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpartitionAt := hpartition (n:=n) (Θ₁:=Θ₁) (Θ₂:=Θ₂) hn φ hφ t htP
  have hfaceArea (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      (interfaceQuotientFaces n Θ₁ Θ₂ (sosPhysicalImageReference M).1).ncard =
        torusArea n Θ₁ Θ₂ := by
    have hfinite := interfaceQuotientFaces_finite_area n Θ₁ Θ₂
      ((sosPhysicalImageReference M).2.choose) (sosPhysicalImageReference M).1
      (sosPhysicalImageReference M).2.choose_spec
    rw [hfinite.2, interfaceMonotoneReference_area
      (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M)]
  have himageBound (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      interfaceImageWeight emptyInterfacePerturbation t hn M.1 M.2 ≤
        ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t *
          torusArea n Θ₁ Θ₂)) := by
    have hbudgetM := hbudget t htB n Θ₁ Θ₂ (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M)
    rcases hbudgetM with ⟨_, _, _, hupper, _⟩
    have himageEq : interfaceImageWeight emptyInterfacePerturbation t hn M.1 M.2 =
        interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t
          (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) := by
      rw [interfaceImageWeight_eq]
      calc
        _ = ∑' J : InterfaceMatchingFiber M.1,
            ENNReal.ofReal (Real.exp (-t *
              ((TiltedIsing.isingEnergy n J.1.1 : ℝ) - torusArea n Θ₁ Θ₂))) := by
                apply tsum_congr
                intro J
                have hU :
                    (interfaceContactFunctional emptyInterfacePerturbation.family t
                      (interfacePhysicalContactWorld emptyInterfacePerturbation hn M.1)).U
                      (interfacePhysicalContactFaces emptyInterfacePerturbation hn M.1 M.2
                        J.1.periodicSurface) = 0 := by
                  classical
                  change (∑' x : PEmpty, _) = 0
                  simp
                change ENNReal.ofReal (Real.exp (-t *
                  ((TiltedIsing.isingEnergy n J.1.1 : ℝ) - torusArea n Θ₁ Θ₂) + _)) = _
                rw [hU]
                simp
        _ = _ := hFiber hn M t
    rw [← himageEq, hfaceArea M] at hupper
    exact hupper
  letI : Fintype (RootingVolumeTorusTiling n Θ₁ Θ₂) := Fintype.ofFinite _
  have hsum :
      (∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
        interfaceImageWeight emptyInterfacePerturbation t hn M.1 M.2) ≤
        ENNReal.ofReal ((Fintype.card (RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ) *
          Real.exp (interfacePositiveBudgetRate C t * torusArea n Θ₁ Θ₂)) := by
    calc
      _ ≤ ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
          ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t *
            torusArea n Θ₁ Θ₂)) :=
        ENNReal.tsum_le_tsum himageBound
      _ = _ := by
        rw [tsum_fintype]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity)]
        simp [Nat.cast_ofNat]
  have hground := (physicalInterfaceGroundStateCount
    (n:=n) (Θ₁:=Θ₁) (Θ₂:=Θ₂)).2
  have hcard : (Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) =
      r * (Fintype.card (RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ) := by
    simpa [r, Nat.card_eq_fintype_card] using hground
  rw [hpartitionAt]
  calc
    ENNReal.ofReal r *
        (∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
          interfaceImageWeight emptyInterfacePerturbation t hn M.1 M.2) ≤
      ENNReal.ofReal r * ENNReal.ofReal
        ((Fintype.card (RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ) *
          Real.exp (interfacePositiveBudgetRate C t * torusArea n Θ₁ Θ₂)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ENNReal.ofReal r)
    _ = ENNReal.ofReal (r *
        ((Fintype.card (RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ) *
          Real.exp (interfacePositiveBudgetRate C t * torusArea n Θ₁ Θ₂))) := by
      rw [← ENNReal.ofReal_mul hr]
    _ = ENNReal.ofReal (r *
        (Fintype.card (RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ) *
          Real.exp (interfacePositiveBudgetRate C t * torusArea n Θ₁ Θ₂)) := by
      congr 1
      ring
    _ = ENNReal.ofReal ((Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
        Real.exp (interfacePositiveBudgetRate C t * torusArea n Θ₁ Θ₂)) := by
      rw [hcard]

private theorem isingUnperturbedAtom_eq
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) (β : ℝ) (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    interfacePerturbedWeight emptyInterfacePerturbation β hn φ hφ I.1 =
      ENNReal.ofReal (isingRootedUnperturbedWeight β I) := by
  have hU : (interfaceContactFunctional emptyInterfacePerturbation.family β
      (interfacePhysicalContactWorld emptyInterfacePerturbation hn φ)).U
      (interfacePhysicalContactFaces emptyInterfacePerturbation hn φ hφ
        I.1.periodicSurface) = 0 := by
    classical
    change (∑' x : PEmpty, _) = 0
    simp
  simp [interfacePerturbedWeight, isingRootedUnperturbedWeight, hU]

/-- The empty-contact partition is the real unperturbed partition lifted to ENNReal. -/
theorem isingUnperturbedPartitionENN_eq
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) (β : ℝ)
    (hsum : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      isingRootedUnperturbedWeight β I)) :
    physicalInterfaceRootPartitionENN emptyInterfacePerturbation β hn φ hφ =
      ENNReal.ofReal (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedUnperturbedWeight β I) := by
  unfold physicalInterfaceRootPartitionENN
  simp_rw [isingUnperturbedAtom_eq hn φ hφ β]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hsum).symm

/-- Convert the normalized moment bound to the unnormalized sum in the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]. -/
theorem isingUnperturbedAreaWeight_tsum_le_of_energyMoment
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) (β C : ℝ) (hC : 0 ≤ C)
    (hsum : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      isingRootedUnperturbedWeight β I))
    (hArea : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      isingRootedUnperturbedAreaWeight β I))
    (hMoment : (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
      physicalInterfaceRootProbability emptyInterfacePerturbation β hn φ hφ I *
        (isingEnergy n I.1.1 : ℝ≥0∞)) ≤
      ENNReal.ofReal (C * torusArea n Θ₁ Θ₂)) :
    (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedUnperturbedAreaWeight β I) ≤
      (C + 1) * (torusArea n Θ₁ Θ₂ + 1) *
        ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedUnperturbedWeight β I := by
  let Z := ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedUnperturbedWeight β I
  have hnonneg (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
      0 ≤ isingRootedUnperturbedWeight β I := (Real.exp_pos _).le
  have hZ : 0 < Z := by
    obtain ⟨σ, hσ, hNB⟩ := tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂ 1
    let I := physicalInterfaceRootOf (physicalInterfaceBandInclusion ⟨⟨σ, hσ⟩, hNB⟩)
    exact lt_of_lt_of_le (Real.exp_pos _) (hsum.le_tsum I fun J _ => hnonneg J)
  let f (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :=
    (isingEnergy n I.1.1 : ℝ) * isingRootedUnperturbedWeight β I
  have hf : Summable f :=
    Summable.of_nonneg_of_le (fun I => mul_nonneg (by positivity) (hnonneg I))
      (fun I => mul_le_mul_of_nonneg_right (by norm_num) (hnonneg I)) hArea
  have hterm (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
      physicalInterfaceRootProbability emptyInterfacePerturbation β hn φ hφ I *
          (isingEnergy n I.1.1 : ℝ≥0∞) = ENNReal.ofReal (f I / Z) := by
    rw [physicalInterfaceRootProbability, isingUnperturbedAtom_eq,
      isingUnperturbedPartitionENN_eq hn φ hφ β hsum, ← ENNReal.ofReal_div_of_pos hZ]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (div_nonneg (hnonneg I) hZ.le)]
    congr 1
    dsimp [f]
    ring
  simp_rw [hterm] at hMoment
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun I => div_nonneg (mul_nonneg (by positivity) (hnonneg I)) hZ.le)
    (hf.div_const Z), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hMoment
  have hsumF : ∑' I, f I ≤ C * torusArea n Θ₁ Θ₂ * Z := by
    apply (div_le_iff₀ hZ).mp
    simpa [tsum_div_const] using hMoment
  have heq (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
      isingRootedUnperturbedAreaWeight β I = f I + isingRootedUnperturbedWeight β I := by
    unfold isingRootedUnperturbedAreaWeight f
    ring
  simp_rw [heq]
  rw [hf.tsum_add hsum]
  change (∑' I, f I) + Z ≤ _
  calc
    _ ≤ C * torusArea n Θ₁ Θ₂ * Z + Z := add_le_add_left hsumF _
    _ ≤ _ := by
      rw [← add_one_mul]
      apply mul_le_mul_of_nonneg_right _ hZ.le
      nlinarith [show 0 ≤ (torusArea n Θ₁ Θ₂ : ℝ) by positivity]

/-- The infinite-height contour size estimate on the same root carrier as the weights. -/
theorem isingRootClusterPotential_abs_le (hP : RootedPolymerConvergenceInput) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (I : PhysicalInterfaceRoot n Θ₁ Θ₂),
        |physicalRootClusterPotential β I| ≤
          C * Real.exp (-c * β) * (isingEnergy n I.1.1 : ℝ) := by
  classical
  obtain ⟨C, c, β₀, hC, hc, hβ₀, h⟩ := st_ising_restricted_gas hP
  refine ⟨C, c, β₀, hC, hc, hβ₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ I
  have hsize := ((h β hβ (physicalRootGammaMatching n Θ₁ Θ₂)
    (physicalRootGammaMatching_mem n Θ₁ Θ₂)).1 (physicalRootMatchingSupport I)).1
  exact hsize.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast physicalRootMatchingSupport_card_le_energy I) (by positivity))

/-- Every zero-excess root contributes at least the exponential of minus
the contour size rate times the ground-state area (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
theorem isingInfiniteRootPartition_ge_ground
    {n Θ₁ Θ₂ : ℕ+} (β ε : ℝ)
    (hsum : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ => isingRootedInfiniteHeightWeight β I))
    (hsize : ∀ I : PhysicalInterfaceRoot n Θ₁ Θ₂,
      |physicalRootClusterPotential β I| ≤ ε * (isingEnergy n I.1.1 : ℝ)) :
    (Nat.card (PhysicalInterfaceGroundStates n Θ₁ Θ₂) : ℝ) *
        Real.exp (-ε * torusArea n Θ₁ Θ₂) ≤
      ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedInfiniteHeightWeight β I := by
  classical
  by_cases hfin : Finite (PhysicalInterfaceGroundStates n Θ₁ Θ₂)
  · letI : Fintype (PhysicalInterfaceGroundStates n Θ₁ Θ₂) := Fintype.ofFinite _
    let T := Finset.univ.map
      (⟨Subtype.val, Subtype.val_injective⟩ :
        PhysicalInterfaceGroundStates n Θ₁ Θ₂ ↪ PhysicalInterfaceRoot n Θ₁ Θ₂)
    calc
      _ = ∑ I : PhysicalInterfaceGroundStates n Θ₁ Θ₂,
          Real.exp (-ε * torusArea n Θ₁ Θ₂) := by
        simp [Nat.card_eq_fintype_card, nsmul_eq_mul]
      _ ≤ ∑ I : PhysicalInterfaceGroundStates n Θ₁ Θ₂, isingRootedInfiniteHeightWeight β I.1 := by
        apply Finset.sum_le_sum
        intro I _
        have hzero : (isingEnergy n I.1.1.1 : ℝ) - torusArea n Θ₁ Θ₂ = 0 := I.2
        have he := sub_eq_zero.mp hzero
        have hU := (abs_le.mp (hsize I.1)).1
        unfold isingRootedInfiniteHeightWeight
        apply Real.exp_le_exp.mpr
        rw [hzero]
        rw [he] at hU
        simpa using hU
      _ = ∑ I ∈ T, isingRootedInfiniteHeightWeight β I := by simp [T]
      _ ≤ _ := hsum.sum_le_tsum T fun _ _ => (Real.exp_pos _).le
  · letI : Infinite (PhysicalInterfaceGroundStates n Θ₁ Θ₂) := not_finite_iff_infinite.mp hfin
    rw [Nat.card_eq_zero_of_infinite]
    simpa using (tsum_nonneg (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      show 0 ≤ isingRootedInfiniteHeightWeight β I from (Real.exp_pos _).le))

end TiltedIsing.Impl.Transfer
end
