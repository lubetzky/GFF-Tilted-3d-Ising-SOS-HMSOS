-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionFixedDepthLipschitz
public import TiltedIsing.Impl.Reference.PositionShellDifferenceBudget
public import TiltedIsing.Impl.Reference.PositionShellWithContacts
import Mathlib.Tactic

/-! # The guarded position shell in the real comparison mass -/

public section

open Filter MeasureTheory
open TiltedIsing.Impl.RG
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- Pair activity after field conversion is bounded by the sum of the two
stored sector masses. The conversion spends only the degree reserve. -/
theorem nativePosition_pairActivity_le_of_degreeReserve
    {I : Type*} {m : ℕ} (f : I → ℕ) (hf : ∀ i, Even (f i))
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (T κ R A ρ : ℝ) [Fact (0 < R*T)] (hA : 0 ≤ A)
    (d : ℂ) (hReserve : A * Real.sqrt ‖d‖ ≤ ρ)
    (U V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    (∑' i, max (nativeJetMass T κ A R R (dirs i) (d^(f i/2) • U i))
      (nativeJetMass T κ A R R (dirs i) (d^(f i/2) • V i))) ≤
      nativeJetFamilyMass f T κ ρ R R dirs U + nativeJetFamilyMass f T κ ρ R R dirs V := by
  calc
    _ ≤ ∑' i, (nativeJetMass T κ A R R (dirs i) (d^(f i/2) • U i) +
        nativeJetMass T κ A R R (dirs i) (d^(f i/2) • V i)) := by
      exact ENNReal.tsum_le_tsum (fun _ => max_le (le_self_add) (le_add_self))
    _ = _ + _ := ENNReal.tsum_add
    _ ≤ _ := add_le_add
      (nativePosition_scaledInputFamilyMass_le_of_degreeReserve f hf dirs T κ R A ρ hA d hReserve U)
      (nativePosition_scaledInputFamilyMass_le_of_degreeReserve f hf dirs T κ R A ρ hA d hReserve V)

/-- Sectorwise convergence follows from convergence in the two-sector mass. -/
theorem nativePosition_sector_eventually_lt_of_comparison
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (T : ℝ → ℝ) (κ ρ R : ℝ)
    (U V : ∀ L, NativePositionPeriodWords labels (T L) κ ρ R)
    (hCompare : Tendsto (fun L => ∑ m : Fin 2,
      nativeJetFamilyRealNorm m.val (labels.degree m) (T L) κ ρ R R
        (labels.directions m) (U L m - V L m)) atTop (𝓝 0))
    (m : Fin 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, nativeJetFamilyRealNorm m.val (labels.degree m) (T L) κ ρ R R
        (labels.directions m) (U L m - V L m) < ε := by
  filter_upwards [hCompare.eventually (gt_mem_nhds hε)] with L hL
  have hSum : nativeJetFamilyRealNorm m.val (labels.degree m) (T L) κ ρ R R
      (labels.directions m) (U L m - V L m) ≤ ∑ n : Fin 2,
        nativeJetFamilyRealNorm n.val (labels.degree n) (T L) κ ρ R R
          (labels.directions n) (U L n - V L n) :=
    Finset.single_le_sum (f := fun n => nativeJetFamilyRealNorm n.val (labels.degree n)
      (T L) κ ρ R R (labels.directions n) (U L n - V L n))
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ m)
  exact hSum.trans_lt hL

/-- Summing the real sector estimates gives one Lipschitz constant
once the current-depth pair activity has a finite upper bound. -/
theorem nativePosition_pairDifference_le_of_sectorBounds
    (Δ E out : Fin 2 → ℝ) (K K' B : ℝ)
    (hΔ : ∀ m, 0 ≤ Δ m) (hK' : 0 ≤ K') (hB : 0 ≤ B)
    (hE : ∀ m, E m ≤ B)
    (hOut : ∀ m, out m ≤ K * Δ m + K' * E m * Δ 0) :
    ∑ m, out m ≤ (K + 2*K'*B) * ∑ m, Δ m := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  have hBound (m : Fin 2) : out m ≤ K * Δ m + K' * B * Δ 0 :=
    (hOut m).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hE m) hK') (hΔ 0)))
  have hCross : 0 ≤ (2*K'*B) * Δ 1 := mul_nonneg (by positivity) (hΔ 1)
  nlinarith [hBound 0, hBound 1]

/-- Finiteness of a sector gives finiteness of each weighted variation integral.
The engineering factor is strictly positive at the working weights. -/
theorem nativePosition_spatialVariation_lt_top_of_finiteFamily
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (T κ ρ R : ℝ) [Fact (0 < R*T)] (hρ : 0 < ρ) (hR : 0 < R)
    (U : NativePositionPeriodWords labels T κ ρ R) (m : Fin 2) (l : I m) :
    (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂((U m).val l).variation) < ⊤ := by
  have hMass : nativeJetFamilyMass (labels.degree m) T κ ρ R R
      (labels.directions m) (U m).val < ⊤ := by
    have h := (U m).property
    change nativeJetFamilyMassAt _ _ _ _ _ _ _ _ < ⊤ at h
    simpa only [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R*T)] using h
  have hRow := (ENNReal.le_tsum (f := fun n =>
    nativeJetMass T κ ρ R R (labels.directions m n) ((U m).val n)) l).trans_lt hMass
  let integral := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂((U m).val l).variation
  let prefactor := ENNReal.ofReal (ρ^(labels.degree m l) * (Real.sqrt R)^(labels.degree m l) *
    R^(ordinaryJetOrder (labels.directions m l) + m.val) / R^2)
  change prefactor * integral < ⊤ at hRow
  have hp : prefactor ≠ 0 := by dsimp [prefactor]; positivity
  exact lt_top_iff_ne_top.mpr (fun h => by
    change integral = ⊤ at h
    rw [h, ENNReal.mul_top hp] at hRow
    exact (lt_irrefl _ hRow))

/-- A strict bound on the embedded plane ordinary sector supplies the
eventual small-activity guard for the pair. -/
theorem nativePosition_pairActivity_eventually_small_of_plane
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (T : ℝ → ℝ) (κ ρ R θ : ℝ) (hθ : 0 < θ) (hκ : 0 ≤ κ)
    (U : ∀ L, NativePositionPeriodWords labels (T L) κ ρ R)
    (W : NativePositionPlaneWords labels κ ρ R)
    (hOrd : (nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
      (labels.directions 0) (W 0).val).toReal < 1/(4*θ))
    (hCompare : Tendsto (fun L => ∑ m : Fin 2,
      nativeJetFamilyRealNorm m.val (labels.degree m) (T L) κ ρ R R
        (labels.directions m) (U L m - nativePositionPlaneWordsAtPeriod labels (T L) κ ρ R hκ W m))
      atTop (𝓝 0)) :
    ∀ᶠ L in atTop,
      let V := nativePositionPlaneWordsAtPeriod labels (T L) κ ρ R hκ W
      nativeJetFamilyRealNorm 0 (labels.degree 0) (T L) κ ρ R R
          (labels.directions 0) (U L 0) +
        nativeJetFamilyRealNorm 0 (labels.degree 0) (T L) κ ρ R R
          (labels.directions 0) (V 0) ≤ 1/(2*θ) := by
  let b := (nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
    (labels.directions 0) (W 0).val).toReal
  let V (L : ℝ) := nativePositionPlaneWordsAtPeriod labels (T L) κ ρ R hκ W
  have hε : 0 < 1/(2*θ)-2*b := by
    change b < 1/(4*θ) at hOrd
    field_simp [hθ.ne'] at hOrd ⊢
    linarith
  filter_upwards [nativePosition_sector_eventually_lt_of_comparison labels T κ ρ R
    U V hCompare 0 hε] with L hL
  let N := nativeJetFamilyRealNorm 0 (labels.degree 0) (T L) κ ρ R R (labels.directions 0)
  have hPlane : N (V L 0) ≤ b := by
    apply ENNReal.toReal_mono (W 0).property.ne
    exact nativeJetFamilyMassAt_le_plane (labels.degree 0)
      (fun l => ⟨.inl ⟨0, labels.positive 0 l⟩⟩)
      (T L) κ ρ R R hκ (labels.directions 0) (W 0).val
  have hTriangle : N (U L 0) ≤ N (U L 0 - V L 0) + N (V L 0) := by
    simpa only [sub_zero] using
      nativeJetFamilyRealNorm_sub_le 0 (labels.degree 0) (T L) κ ρ R R
        (labels.directions 0) (U L 0) (V L 0) 0
  change N (U L 0 - V L 0) < _ at hL
  change N (U L 0) + N (V L 0) ≤ _
  linarith only [hL, hPlane, hTriangle]

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At fixed depth, the selected torus shell is Lipschitz between the incoming
native rows and the embedded plane rows. Only the ordinary plane sector
needs a small bound. The marked sector enters via a finite mass at this depth. -/
theorem selectedPositionTorusShell_lipschitz_of_planeActivity_and_comparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D/2)*L
      ∀ (hSide : 0 < packet7InitialRadius D / 2),
      ‖nativeStepRatio D g j‖ ≤ 1/2 → nativeDivisor D g (j+1) ≠ 0 →
      ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 → ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 17/16 →
      ∀ (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 20*Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      ∀ (U : ∀ L, NativePositionPeriodWords labels (T L) κ ρ R)
        (plane : NativePositionPlaneWords labels κ ρ R) (hκ : 0 ≤ κ),
      (nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
        (labels.directions 0) (plane 0).val).toReal < 1/(4*θ) →
      let V (L : ℝ) := nativePositionPlaneWordsAtPeriod labels (T L) κ ρ R hκ plane
      let Δ (L : ℝ) (m : Fin 2) := nativeJetFamilyRealNorm m.val (labels.degree m) (T L) κ ρ R R
        (labels.directions m) (U L m - V L m)
      Tendsto (fun L => ∑ m, Δ L m) atTop (𝓝 0) →
      ∃ K : ℝ, ∀ᶠ L in atTop, ∃ hL : 0 < L,
        letI : Fact (0 < T L) := ⟨mul_pos hSide hL⟩
        letI : Fact (0 < R*T L) := ⟨mul_pos (by dsimp [R]; positivity) Fact.out⟩
        letI : Fact (0 < (R/2)*T L) := ⟨mul_pos (by dsimp [R]; positivity) Fact.out⟩
        let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
        let rows (Y : NativePositionPeriodWords labels (T L) κ ρ R) :=
          nativePositionShellRowsT_withContacts labels D g j L (fun m => (Y m).val)
        let mass (m : Fin 2) := nativeJetFamilyMass (new.degree m) (T L) κ ρ (R/2) (R/2)
          (new.directions m) (rows (U L) m - rows (V L) m)
        (∀ m, mass m < ⊤) ∧ ∑ m, (mass m).toReal ≤ K * ∑ m, Δ L m := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ :=
    selectedPositionTorusShellDifference_le_of_activity_and_degreeReserves P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R T hSide hz hζne hd hζ κ ρ hκpos hκcap hDegree I labels hDirs U plane hκ hOrd V Δ hCompare
  let A := (24/25 : ℝ)*ρ
  let a := A/2
  let d (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
  let ζ (m : Fin 2) := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
  let Au (m : Fin 2) := if m = 0 then ρ else A
  have hs : 0 < Real.sqrt Γ := Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ)
  have hρ : 0 < ρ := (by positivity : 0 < 20*Real.sqrt Γ).trans_le hDegree
  have hA' : 0 < A := by dsimp [A]; positivity
  obtain ⟨_, hTree, hOrdReserve, hMarkedReserve, hMarkedDegree⟩ :=
    nativePositionShell_degree_reserves_of_inverse_divisor_guard ρ Γ hΓ hDegree _ _ hd hζ
  change ρ * Real.sqrt (‖(nativeDivisor D g (j+1))⁻¹‖/2) + 4*Real.sqrt Γ ≤ A at hTree
  have hAgram : Γ ≤ (A/4)^2 := hMarkedReserve.2
  have hHalf : a + 4*Real.sqrt Γ ≤ A := by dsimp [a, A]; linarith only [hDegree, hρ]
  have hGuards (m : Fin 2) :
      ζ m ≠ 0 ∧ ‖(ζ m)⁻¹ * d m‖ ≤ 2 ∧
        ρ * Real.sqrt (‖(ζ m)⁻¹‖/2) + 4*Real.sqrt Γ ≤ A ∧
        A * Real.sqrt ‖d m‖ ≤ ρ ∧ Au m * Real.sqrt ‖d m‖ ≤ ρ ∧
        ρ * Real.sqrt (‖(ζ m)⁻¹‖/2) + Au m/4 ≤ Au m ∧ Γ ≤ (Au m/4)^2 := by
    have hOne : ‖(1 : ℂ)‖ = 1 := norm_one
    have hRate : (17/16 : ℝ) ≤ 2 := by norm_num
    by_cases hZero : m = 0
    · simp only [d, ζ, Au, ite_eq_left hZero, mul_one, hOne, Real.sqrt_one]
      exact ⟨hζne, hζ.trans hRate, hTree, by dsimp [A]; linarith only [hρ],
        le_rfl, hOrdReserve.1, hOrdReserve.2⟩
    · simp only [d, ζ, Au, ite_eq_right hZero, inv_one, one_mul, hOne]
      have hroot : Real.sqrt (1/2 : ℝ) ≤ 3/4 :=
        (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
      have hMarkedTree : ρ * Real.sqrt (1/2 : ℝ) + 4*Real.sqrt Γ ≤ A := by
        dsimp [A]
        linarith only [mul_le_mul_of_nonneg_left hroot hρ.le, hDegree, hρ]
      exact ⟨one_ne_zero, hd.trans hRate, hMarkedTree, hMarkedDegree, hMarkedDegree,
        hMarkedReserve.1, hMarkedReserve.2⟩
  obtain ⟨K, K', hK, hK', hBudget⟩ :=
    hStep i g j hz κ ρ A ρ A a hκpos hκcap hρ hA' hρ hA' (by dsimp [a]; positivity)
      (by dsimp [a]; linarith only [hA']) hAgram hHalf hGuards
  let B : ℝ := ∑ m : Fin 2, (nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R
    (labels.directions m) (plane m).val).toReal
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  let N (L : ℝ) (Y : NativePositionPeriodWords labels (T L) κ ρ R) (m : Fin 2) :=
    nativeJetFamilyRealNorm m.val (labels.degree m) (T L) κ ρ R R (labels.directions m) (Y m)
  have hPlane (L : ℝ) : ∑ m, N L (V L) m ≤ B :=
    nativePositionPlaneWordsAtPeriod_mass_le_plane labels (T L) κ ρ R hκ plane
  have hCmpSmall : ∀ᶠ L in atTop, ∑ m, Δ L m < 1 :=
    hCompare.eventually (gt_mem_nhds zero_lt_one)
  refine ⟨K.toReal + 2*K'.toReal*(2*B+1), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hCmpSmall,
    nativePosition_pairActivity_eventually_small_of_plane labels T κ ρ R θ hθ hκ U plane hOrd hCompare]
    with L hL hCmpL hSmall
  refine ⟨hL, ?_⟩
  have hR : 0 < R := by dsimp [R]; positivity
  letI : Fact (0 < T L) := ⟨mul_pos hSide hL⟩
  letI : Fact (0 < R*T L) := ⟨mul_pos hR Fact.out⟩
  letI : Fact (0 < (R/2)*T L) := ⟨mul_pos (by positivity) Fact.out⟩
  let M (Y : NativePositionPeriodWords labels (T L) κ ρ R) (m : Fin 2) :=
    nativeJetFamilyMass (labels.degree m) (T L) κ ρ R R (labels.directions m) (Y m).val
  have hMass (Y : NativePositionPeriodWords labels (T L) κ ρ R) (m : Fin 2) :
      M Y m = ENNReal.ofReal (N L Y m) :=
    (ofReal_nativeJetFamilyRealNorm m.val (labels.degree m) (T L) κ ρ R R (labels.directions m)
      (Y m)).symm
  let price (m : Fin 2) (l : I m) (Y : NativePositionPeriodWords labels (T L) κ ρ R) :=
    nativeJetMass (T L) κ A R R (labels.directions m l) (d m ^ (labels.degree m l / 2) • (Y m).val l)
  let E (m : Fin 2) := ∑' l, max (price m l (U L)) (price m l (V L))
  have hE (m : Fin 2) : E m ≤ M (U L) m + M (V L) m :=
    nativePosition_pairActivity_le_of_degreeReserve (labels.degree m) (labels.even m)
      (labels.directions m) (T L) κ R A ρ hA'.le (d m) (hGuards m).2.2.2.1
      (U L m).val (V L m).val
  have hN (Y : NativePositionPeriodWords labels (T L) κ ρ R) (m : Fin 2) : 0 ≤ N L Y m :=
    ENNReal.toReal_nonneg
  have hEReal (m : Fin 2) : E m ≤ ENNReal.ofReal (N L (U L) m + N L (V L) m) := by
    rw [ENNReal.ofReal_add (hN (U L) m) (hN (V L) m), ← hMass, ← hMass]
    exact hE m
  have hEFin (m : Fin 2) : E m < ⊤ := (hEReal m).trans_lt ENNReal.ofReal_lt_top
  have hAct : ENNReal.ofReal θ * E 0 ≤ 1/2 := by
    change N L (U L) 0 + N L (V L) 0 ≤ 1/(2*θ) at hSmall
    have hReal : θ * (N L (U L) 0 + N L (V L) 0) ≤ 1/2 := by
      have h := (le_div_iff₀ (by positivity : 0 < 2*θ)).mp hSmall
      nlinarith only [h]
    calc
      _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (N L (U L) 0 + N L (V L) 0) :=
        mul_le_mul' le_rfl (hEReal 0)
      _ ≤ ENNReal.ofReal (1/2 : ℝ) := by
        rw [← ENNReal.ofReal_mul hθ.le]
        exact ENNReal.ofReal_le_ofReal hReal
      _ = _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hTriangle (m : Fin 2) : N L (U L) m ≤ Δ L m + N L (V L) m := by
    simpa only [sub_zero] using
      nativeJetFamilyRealNorm_sub_le m.val (labels.degree m) (T L) κ ρ R R
        (labels.directions m) (U L m) (V L m) 0
  have hTotal : (∑ m, N L (U L) m) ≤ (∑ m, Δ L m) + ∑ m, N L (V L) m := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun m _ => hTriangle m)
  have hBound (m : Fin 2) : (E m).toReal ≤ 2*B+1 := by
    have hU : N L (U L) m ≤ ∑ n, N L (U L) n :=
      Finset.single_le_sum (f := N L (U L)) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ m)
    have hV : N L (V L) m ≤ ∑ n, N L (V L) n :=
      Finset.single_le_sum (f := N L (V L)) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ m)
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hEReal m)
    rw [ENNReal.toReal_ofReal (add_nonneg (hN (U L) m) (hN (V L) m))] at h
    linarith only [h, hU, hV, hTotal, hPlane L, hCmpL]
  let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
  let rows (Y : NativePositionPeriodWords labels (T L) κ ρ R) :=
    nativePositionShellRowsT_withContacts labels D g j L (fun m => (Y m).val)
  let out (m : Fin 2) := nativeJetFamilyMass (new.degree m) (T L) κ ρ (R/2) (R/2)
    (new.directions m) (rows (U L) m - rows (V L) m)
  have hOut (m : Fin 2) : out m < ⊤ ∧ (out m).toReal ≤
      K.toReal * Δ L m + K'.toReal * (E m).toReal * Δ L 0 := by
    have h := hBudget hL labels (fun n => (U L n).val) (fun n => (V L n).val) hDirs
      (nativePosition_spatialVariation_lt_top_of_finiteFamily labels (T L) κ ρ R hρ hR (U L))
      (nativePosition_spatialVariation_lt_top_of_finiteFamily labels (T L) κ ρ R hρ hR (V L))
      hEFin hAct m
    change out m ≤ K * M (U L - V L) m + K' * E m * M (U L - V L) 0 at h
    rw [hMass, hMass] at h
    have hFirst : K * ENNReal.ofReal (Δ L m) ≠ ⊤ :=
      ENNReal.mul_ne_top hK.ne ENNReal.ofReal_ne_top
    have hSecond : K' * E m * ENNReal.ofReal (Δ L 0) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hK'.ne (hEFin m).ne) ENNReal.ofReal_ne_top
    have hFin := ENNReal.add_ne_top.mpr ⟨hFirst, hSecond⟩
    refine ⟨h.trans_lt (lt_top_iff_ne_top.mpr hFin), ?_⟩
    have hReal := ENNReal.toReal_mono hFin h
    simpa only [ENNReal.toReal_add hFirst hSecond, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (show 0 ≤ Δ L m from ENNReal.toReal_nonneg),
      ENNReal.toReal_ofReal (show 0 ≤ Δ L 0 from ENNReal.toReal_nonneg)] using hReal
  refine ⟨fun m => (hOut m).1, ?_⟩
  exact nativePosition_pairDifference_le_of_sectorBounds (Δ L) (fun m => (E m).toReal)
    (fun m => (out m).toReal) K.toReal K'.toReal (2*B+1) (fun _ => ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg (by positivity) hBound (fun m => (hOut m).2)

end TiltedIsing.Impl.Reference.Packet7R1
