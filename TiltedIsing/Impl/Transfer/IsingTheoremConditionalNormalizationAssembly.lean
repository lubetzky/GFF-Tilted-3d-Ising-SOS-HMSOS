-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.IsingTheoremConditionalPartitionBounds
import TiltedIsing.Impl.Transfer.PhysicalInterfaceRootedFiniteness

/-! # Assembly of the Ising relative normalization estimate, the proof of Proposition 6.26 [`prop:ising-joint-cutoff`] -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.RGExternalDraft
open Filter Topology
open scoped ENNReal

private theorem oneSheetCutoffWeight_summable (β : ℝ) (n Θ₁ Θ₂ N : ℕ+) :
    Summable (isingRootedOneSheetCutoffWeight β n Θ₁ Θ₂ N) := by
  classical
  let e := physicalInterfaceBandEquiv n Θ₁ Θ₂ (N : ℕ)
  haveI : Finite (InterfaceCylinderConfig n Θ₁ Θ₂ (N : ℕ)) :=
    Set.finite_coe_iff.mp (tiltedConfigs_finite n Θ₁ Θ₂ N)
  haveI : Finite (BubbleFreeInterfaceConfig n Θ₁ Θ₂ (N : ℕ)) :=
    Finite.of_injective (fun I : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (N : ℕ) => I.1)
      Subtype.val_injective
  let f : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (N : ℕ) → PhysicalInterfaceRoot n Θ₁ Θ₂ :=
    fun I => (e I).1
  apply summable_of_hasFiniteSupport
  apply (Set.finite_range f).subset
  intro I hI
  by_contra h
  have hshift (k : PhysicalInterfaceBandShifts I (N : ℕ)) : False :=
    h ⟨e.symm ⟨I, k⟩, congrArg Sigma.fst (e.apply_symm_apply ⟨I, k⟩)⟩
  haveI : IsEmpty (PhysicalInterfaceBandShifts I (N : ℕ)) := ⟨hshift⟩
  exact hI (by simp [isingRootedOneSheetCutoffWeight])

private theorem unperturbedAreaWeight_summable
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    (hsum : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      isingRootedUnperturbedWeight (β - 1) I)) :
    Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ => isingRootedUnperturbedAreaWeight β I) := by
  apply Summable.of_nonneg_of_le _ _ (hsum.mul_left (Real.exp (torusArea n Θ₁ Θ₂)))
  · intro I
    unfold isingRootedUnperturbedAreaWeight isingRootedUnperturbedWeight
    positivity
  · intro I
    unfold isingRootedUnperturbedAreaWeight isingRootedUnperturbedWeight
    calc
      _ ≤ Real.exp (isingEnergy n I.1.1) * _ :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-- The proof of Proposition 6.26 [`prop:ising-joint-cutoff`], with the two statements used at zero contact and
the frozen rooted-polymer input used for the Ising contour bounds. -/
theorem isingJointCutoffNormalization_of_energyMoment_and_matchingFiber
    (hAreaMoment : IsingUnperturbedEnergyMomentStatement)
    (hFiber : IsingUnperturbedMatchingFiberBudgetIdentity)
    (hP : RootedPolymerConvergenceInput) : IsingJointCutoffNormalizationStatement := by
  intro K hK
  obtain ⟨_, L, _, _, hL, hslopes⟩ := compactPositiveSlopes_bounds K hK
  let s := L + 1
  let κ := 1 + 2 * s
  have hs : 0 < s := by dsimp [s]; linarith
  have hκ : 0 < κ := by dsimp [κ]; linarith
  obtain ⟨Cw, bw, hCw, _, hw⟩ := eq_ising_cutoff_weight_error hP s hs.le
  obtain ⟨Ca, ba, hCa, ha⟩ := hAreaMoment
  obtain ⟨Ci, bi, hCi, hi⟩ := isingUnperturbedRootPartition_budgetBound_of_matchingFiber hFiber
  obtain ⟨Cu, cu, bu, hCu, hcu, _, hu⟩ := isingRootClusterPotential_abs_le hP
  obtain ⟨bs, _, hsum⟩ := physicalInterfaceRoot_unperturbed_summable
  obtain ⟨bn, _, hn⟩ := physicalRootClusterPotential_nonpos hP
  let εI (β : ℝ) := interfacePositiveBudgetRate Ci β
  let εU (β : ℝ) := Cu * Real.exp (-cu * β)
  let δ (β : ℝ) := εI β + εU β
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have hI : Tendsto εI atTop (𝓝 0) := by
      have h := ((Real.tendsto_exp_neg_atTop_nhds_zero).comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 64))).const_mul Ci
      simpa [εI, interfacePositiveBudgetRate, neg_div] using h
    have hU : Tendsto εU atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_const_mul_atTop_of_pos hcu).mpr tendsto_id)).const_mul Cu
      simpa [εU, neg_mul] using h
    simpa [δ] using hI.add hU
  have hδnonneg (β : ℝ) : 0 ≤ δ β := by
    unfold δ εI εU interfacePositiveBudgetRate
    positivity
  have hδevent := (by simpa using hδlim.mul_const κ :
    Tendsto (fun β => δ β * κ) atTop (𝓝 0)).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨bd, hd⟩ := eventually_atTop.mp hδevent
  let B := max 1 (max bw (max ba (max bi (max bu (max (bs + 1) (max bn bd))))))
  refine ⟨Cw * (Ca + 1), B, by positivity, zero_lt_one.trans_le (le_max_left _ _),
    δ, hδlim, ?_⟩
  intro β hβ θ₁ θ₂ hθ Θ hΘ
  change max 1 (max bw (max ba (max bi (max bu (max (bs + 1) (max bn bd)))))) ≤ β at hβ
  simp only [max_le_iff] at hβ
  obtain ⟨_, hβw, hβa, hβi, hβu, hβs, hβn, hβd⟩ := hβ
  have hbase (n : ℕ+) : Summable (fun I : PhysicalInterfaceRoot n (Θ n).1 (Θ n).2 =>
      isingRootedUnperturbedWeight β I) :=
    hsum β (by linarith)
  have hinf (n : ℕ+) : Summable (isingJointInfiniteWeights β (fun m => (Θ m).1)
      (fun m => (Θ m).2) n) := by
    apply Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) _ (hbase n)
    intro I
    unfold isingRootedUnperturbedWeight
    exact Real.exp_le_exp.mpr (add_le_of_nonpos_right (hn β hβn I))
  have hpos (n : ℕ+) : 0 < ∑' I, isingJointInfiniteWeights β (fun m => (Θ m).1)
      (fun m => (Θ m).2) n I := by
    obtain ⟨σ, hσ, hNB⟩ := tiltedConfigs_bubbleFree_nonempty n (Θ n).1 (Θ n).2 1
    let I := physicalInterfaceRootOf (physicalInterfaceBandInclusion ⟨⟨σ, hσ⟩, hNB⟩)
    exact lt_of_lt_of_le (Real.exp_pos _) ((hinf n).le_tsum I fun _ _ => (Real.exp_pos _).le)
  have hsl := hslopes (θ₁, θ₂) hθ
  have h₁ : ∀ᶠ n : ℕ+ in atTop, (((Θ n).1 : ℕ) : ℝ) / (n : ℕ) ≤ s :=
    hΘ.1.eventually (eventually_le_nhds (by dsimp [s]; linarith [hsl.2.1]))
  have h₂ : ∀ᶠ n : ℕ+ in atTop, (((Θ n).2 : ℕ) : ℝ) / (n : ℕ) ≤ s :=
    hΘ.2.eventually (eventually_le_nhds (by dsimp [s]; linarith [hsl.2.2]))
  have hArea : ∀ᶠ n : ℕ+ in atTop,
      (torusArea n (Θ n).1 (Θ n).2 : ℝ) ≤ κ * ((n : ℕ) : ℝ)^2 := by
    filter_upwards [h₁, h₂] with n hn₁ hn₂
    have hN : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
    have hA₁ := (div_le_iff₀ hN).mp hn₁
    have hA₂ := (div_le_iff₀ hN).mp hn₂
    simp only [torusArea, Nat.cast_mul, Nat.cast_add]
    unfold κ
    calc
      _ ≤ (n : ℕ) * (1 + 2 * s) * (n : ℕ) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) hN.le
      _ = _ := by ring
  have hBound : ∀ᶠ n : ℕ+ in atTop, isingJointCutoffRelativeError β Θ n ≤
      (Cw * (Ca + 1) * (torusArea n (Θ n).1 (Θ n).2 + 1) /
        (isingJointCutoffHeight n : ℕ)) *
        Real.exp (δ β * torusArea n (Θ n).1 (Θ n).2) := by
    filter_upwards [h₁, h₂, eventually_atTop.2 ⟨(3 : ℕ+), fun n hn => hn⟩]
      with n hn₁ hn₂ hn
    have hThree : 3 ≤ (n : ℕ) := hn
    let φ := physicalRootGammaMatching n (Θ n).1 (Θ n).2
    have hφ := physicalRootGammaMatching_mem n (Θ n).1 (Θ n).2
    have hAreaSum := unperturbedAreaWeight_summable β (hsum (β - 1) (by linarith) :
      Summable (fun I : PhysicalInterfaceRoot n (Θ n).1 (Θ n).2 =>
        isingRootedUnperturbedWeight (β - 1) I))
    have hm := isingUnperturbedAreaWeight_tsum_le_of_energyMoment hThree φ hφ β Ca
      hCa.le (hbase n) hAreaSum (ha hThree φ hφ β hβa)
    have hUpper := hi hThree φ hφ β hβi
    rw [isingUnperturbedPartitionENN_eq hThree φ hφ β (hbase n)] at hUpper
    have hlo := isingInfiniteRootPartition_ge_ground β (εU β) (hinf n) (hu β hβu)
    refine isingJointCutoffRelativeError_le_of_partition_bounds β Cw (Ca + 1)
      (εI β) (εU β) (Nat.card (PhysicalInterfaceGroundStates n (Θ n).1 (Θ n).2))
      Θ n hCw.le (by positivity) hAreaSum hm ?_ hlo (hpos n) ?_
    · exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hUpper
    · intro I
      calc
        _ ≤ _ := hw β hβw n (Θ n).1 (Θ n).2 hn₁ hn₂ (isingJointCutoffHeight n) I
        _ = _ := by
          unfold isingRootedUnperturbedAreaWeight isingRootedUnperturbedWeight
          ring
  exact ⟨fun n => oneSheetCutoffWeight_summable β n (Θ n).1 (Θ n).2 (isingJointCutoffHeight n),
    hinf, hpos, hBound, isingJointCutoffRelativeError_tendsto_of_bound β _ (δ β) κ
      (by positivity) (hδnonneg β) hκ.le (hd β hβd) Θ hArea hBound⟩

end TiltedIsing.Impl.Transfer
end
