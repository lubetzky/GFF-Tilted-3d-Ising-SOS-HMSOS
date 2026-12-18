-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrack
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrack

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- At one shell, all retained children of a fixed incoming connected
tuple are dominated by the product of its incoming word majorants.
The retained-subset sum is inside the bound, so the estimate keeps the
ordinary activity factor without paying again for the subsets. -/
theorem selectedEarlierJoinConnectedGroup_mass_le_of_wordMajorants
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let T := packet7InitialRadius D / 2 * L
      let R := ((2 : ℝ)^j)⁻¹
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      letI : Fact (0 < (R/2)*T) := ⟨mul_pos (by positivity) Fact.out⟩
      ‖nativeStepRatio D g j‖ ≤ 1/201 → 1 ≤ R*L →
      ∀ (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 100 * Real.sqrt Γ ≤ ρ →
      ∀ {I : Type} (a : NativeEarlierJoinWord 2) (ordinary : I → NativeEarlierJoinWord 0)
        (M : ℝ≥0∞) (E : I → ℝ≥0∞),
      M < ⊤ → (∀ v, E v < ⊤) →
      nativeJetMass T κ ρ R R a.dirs a.measure ≤ M →
      (∀ v, nativeJetMass T κ ρ R R (ordinary v).dirs (ordinary v).measure ≤ E v) →
      ∀ (n : ℕ) (p : Fin (n+1) → I),
        let words := earlierJoinWords a ordinary p
        let divided := earlierJoinWords
          {a with measure := (nativeDivisor D g j)⁻¹^(a.degree/2) • a.measure} ordinary p
        let K := NativePositionRetainedSubset (fun k => (words k).degree) (fun k => (words k).colors)
        let dirs k := (words k).dirs
        nativeJetFamilyMass (fun k : K => k.degree) T κ ρ (R/2) (R/2) (fun k => k.directions dirs)
          (fun k => k.coefficient (nativePositionShellGeometryT D g j L) 0 dirs
            (twoSourceTransferRootSlots (n+1)) (fun l => (divided l).measure) (fun _ => 1) 1) ≤
          128 * ENNReal.ofReal θ ^ (n+1) * (M * ∏ k, E (p k)) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hConnected⟩ := selectedFiniteWindowTwoSourceConnectedNativeStep_mass_le P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j L hL D T R hz hSide κ ρ hκ hcap hρΓ I a ordinary M E hM hE hA hOrd n p words divided K dirs
  have hR : 0 < R := by dsimp [R]; positivity
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
  have hρ : 0 < ρ := (mul_pos (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  let d := (nativeDivisor D g j)⁻¹
  have hVar (k : Fin (n+2)) :
      (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(words k).measure.variation) < ⊤ := by
    refine Fin.cases ?_ (fun l => ?_) k
    · exact earlierJoinMass_lt_top_weight a T κ ρ R hR hρ (hA.trans_lt hM)
    · exact earlierJoinMass_lt_top_weight (ordinary (p l)) T κ ρ R hR hρ
        ((hOrd (p l)).trans_lt (hE (p l)))
  have hDiv (k : Fin (n+2)) :
      (if k = 0 then d else 1)^((words k).degree/2) • (words k).measure =
        (divided k).measure := by
    refine Fin.cases ?_ (fun l => ?_) k
    · rfl
    · simp only [Fin.succ_ne_zero, if_false, one_pow, one_smul]
      rfl
  have h := hConnected i g j L hL hz hSide κ ρ hκ hcap hρΓ
    (fun k => (words k).colors) n.succ_pos 0 (fun k => (words k).dirs)
    (twoSourceTransferRootSlots (n+1)) (fun k => (words k).measure)
    (fun k => (words k).dirs_length) (fun k => (words k).positive) hVar
  let U := fun k : Fin (n+2) => (if k = 0 then d else 1)^((words k).degree/2) • (words k).measure
  change nativeJetFamilyMass (fun k : K => k.degree) T κ ρ (R/2) (R/2) (fun k => k.directions dirs)
    (fun k => k.coefficient (nativePositionShellGeometryT D g j L) 0 dirs
      (twoSourceTransferRootSlots (n+1)) U (fun _ => 1) 1) ≤
    128 * ENNReal.ofReal θ ^ (n+1) * ∏ k, nativeJetMass T κ ρ R R (words k).dirs (words k).measure at h
  have hMeasure : U = fun k => (divided k).measure := funext hDiv
  rw [hMeasure, Fin.prod_univ_succ] at h
  have hHead : nativeJetMass T κ ρ R R (words 0).dirs (words 0).measure ≤ M := hA
  have hTail : (∏ k : Fin (n+1), nativeJetMass T κ ρ R R
      (words k.succ).dirs (words k.succ).measure) ≤ ∏ k, E (p k) :=
    Finset.prod_le_prod fun k _ => hOrd (p k)
  exact h.trans (mul_le_mul' le_rfl (mul_le_mul' hHead hTail))

/-- The unary and connected block prices are linear in incoming root mass.
Their explicit factors allow a whole finite fibre of roots to share one
price before summing the next retained subsets. -/
theorem selectedEarlierJoinStep_linearGroupedPrices_of_wordMajorants
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
    ∀ {I : Type} (M : ℝ≥0∞) (E : I → ℝ≥0∞),
      M < ⊤ → ENNReal.ofReal θ * (∑' v, E v) ≤ ENNReal.ofReal (1/4096 : ℝ) →
        ∀ (L : ℝ) (hL : 0 < L),
          let D := packet7C3SelectedChart P i
          let T := packet7InitialRadius D / 2 * L
          let R := ((2 : ℝ)^j)⁻¹
          letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
          letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
          letI : Fact (0 < (R/2)*T) := ⟨mul_pos (by positivity) Fact.out⟩
          ‖nativeStepRatio D g j‖ ≤ 1/201 → 1 ≤ R*L →
          ∀ (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 100 * Real.sqrt Γ ≤ ρ →
          ∀ (a : NativeEarlierJoinWord 2) (ordinary : I → NativeEarlierJoinWord 0),
          nativeJetMass T κ ρ R R a.dirs a.measure ≤ M →
          (∀ v, nativeJetMass T κ ρ R R (ordinary v).dirs (ordinary v).measure ≤ E v) →
          let mass (p : earlierJoinChildren ordinary a) :=
            let word := earlierJoinChild D g L j ordinary a p
            nativeJetMass T κ ρ (R/2) (R/2) word.dirs word.measure
          mass (.inl (.inl ())) + (∑' K, mass (.inl (.inr K))) ≤ (52/100 : ℝ≥0∞) * M ∧
          ∀ n p, (∑' K, mass (.inr ⟨n, p, K⟩)) ≤ (128 * ENNReal.ofReal θ ^ (n+1) * ∏ k, E (p k)) * M := by
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ := selectedFiniteWindowTwoSourceUnaryNativeStep_mass_le P
  obtain ⟨θ, Γc, κc, hθ, _, hκc, hConnected⟩ :=
    selectedEarlierJoinConnectedGroup_mass_le_of_wordMajorants P
  refine ⟨θ, max Γu Γc, min κu κc, hθ, hΓu.trans (le_max_left ..), lt_min hκu hκc, ?_⟩
  intro i g j I M E hM hSmall
  intro L hL D T R hz hSide κ ρ hκ hCap hρ a ordinary hA hOrd mass
  have hR : 0 < R := by dsimp [R]; positivity
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  have hρu : 100 * Real.sqrt Γu ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left ..)) (by norm_num)).trans hρ
  have hρc : 100 * Real.sqrt Γc ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right ..)) (by norm_num)).trans hρ
  have hρpos : 0 < ρ :=
    (mul_pos (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓu))).trans_le hρu
  have hE : ∀ v, E v < ⊤ := fun v =>
    (ENNReal.le_tsum v).trans_lt (ENNReal.lt_top_of_mul_ne_top_right
      (hSmall.trans_lt ENNReal.ofReal_lt_top).ne (ENNReal.ofReal_pos.mpr hθ).ne')
  refine ⟨?_, fun n p => ?_⟩
  · have h := (hUnary i g j L hL hz hSide κ ρ hκ (hCap.trans (min_le_left ..))
      hρu a.colors a.even a.positive a.dirs a.measure a.dirs_length
      (earlierJoinMass_lt_top_weight a T κ ρ R hR hρpos (hA.trans_lt hM))).2
    exact h.trans (mul_le_mul' le_rfl hA)
  · have h := hConnected i g j L hL hz hSide κ ρ hκ (hCap.trans (min_le_right ..))
      hρc a ordinary M E hM hE hA hOrd n p
    have hCost : 128 * ENNReal.ofReal θ ^ (n+1) * (M * ∏ k, E (p k)) =
        (128 * ENNReal.ofReal θ ^ (n+1) * ∏ k, E (p k)) * M := by ac_rfl
    rw [← hCost]
    simpa only [mass, earlierJoinChild, earlierJoinConnectedWord, nativeJetFamilyMass] using h

/-- The unary block and the connected tuple blocks admit one summable
price at a propagation step. Each block sums over its actual retained
subsets, and the prices depend only on the incoming word bounds. -/
theorem selectedEarlierJoinStep_groupedPrices_of_wordMajorants
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
    ∀ {I : Type} (M : ℝ≥0∞) (E : I → ℝ≥0∞),
      M < ⊤ → ENNReal.ofReal θ * (∑' v, E v) ≤ ENNReal.ofReal (1/4096 : ℝ) →
      ∃ U : ℝ≥0∞, ∃ C : (n : ℕ) → (Fin (n+1) → I) → ℝ≥0∞,
        U + (∑' n, ∑' p, C n p) ≤ ENNReal.ofReal (9/16 : ℝ) * M ∧
        ∀ (L : ℝ) (hL : 0 < L),
          let D := packet7C3SelectedChart P i
          let T := packet7InitialRadius D / 2 * L
          let R := ((2 : ℝ)^j)⁻¹
          letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
          letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
          letI : Fact (0 < (R/2)*T) := ⟨mul_pos (by positivity) Fact.out⟩
          ‖nativeStepRatio D g j‖ ≤ 1/201 → 1 ≤ R*L →
          ∀ (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 100 * Real.sqrt Γ ≤ ρ →
          ∀ (a : NativeEarlierJoinWord 2) (ordinary : I → NativeEarlierJoinWord 0),
          nativeJetMass T κ ρ R R a.dirs a.measure ≤ M →
          (∀ v, nativeJetMass T κ ρ R R (ordinary v).dirs (ordinary v).measure ≤ E v) →
          let mass (p : earlierJoinChildren ordinary a) :=
            let word := earlierJoinChild D g L j ordinary a p
            nativeJetMass T κ ρ (R/2) (R/2) word.dirs word.measure
          mass (.inl (.inl ())) + (∑' K, mass (.inl (.inr K))) ≤ U ∧
          ∀ n p, (∑' K, mass (.inr ⟨n, p, K⟩)) ≤ C n p := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ := selectedEarlierJoinStep_linearGroupedPrices_of_wordMajorants P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j I M E hM hSmall
  let U := (52/100 : ℝ≥0∞) * M
  let C (n : ℕ) (p : Fin (n+1) → I) := (128 * ENNReal.ofReal θ ^ (n+1) * ∏ k, E (p k)) * M
  refine ⟨U, C, twoSourceNativeStep_mass_le_of_orderBounds E M (ENNReal.ofReal θ) _
    U C le_rfl hSmall le_rfl (fun _ _ => ?_), hStep i g j M E hM hSmall⟩
  dsimp [C]
  exact le_of_eq (by ac_rfl)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
