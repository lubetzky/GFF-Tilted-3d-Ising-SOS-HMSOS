-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionUndividedRowBudget
public import TiltedIsing.Impl.Reference.PositionContactVariation
public import TiltedIsing.Impl.Reference.PositionKineticContactSharp
import TiltedIsing.Impl.Reference.PositionPlaneConnectedTrim
import Mathlib.Tactic

/-! # The undivided kinetic test splits into a vanishing branch error and contacts

For one untrimmed undivided torus row, the kinetic test of its Taylor
branches and its raw kinetic contact amplitude are both bounded by its
pretrim engineering mass, the first with the inverse period. Summed with
the engineering budget of `PositionUndividedRowBudget`, the
kinetic test of the native potential at depth `j+1` is a branch error of
order `1/T` plus `sqrtDisc * I` times an absolutely convergent series of
raw kinetic contacts at outgoing divisor one. -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The masses of all torus Taylor branches of one row are bounded by the
common trim constant times the pretrim mass of the row. -/
theorem NativePositionTrim.branches_mass_le_T {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) (hf : 0 < f)
    (T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ) (hρ : 0 ≤ ρ)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    (∑ b, nativeJetMass T κ ρ (r/2) (r/2) (trim.directions b)
      (trim.measure (nativePositionTrimGeometryT T r hr) U b)) ≤
      8 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * nativeJetMass T κ ρ (r/2) r dirs U := by
  have h := nativePositionTrimFamily_torus_mass_le (I := Unit) (fun _ => trim) (fun _ => hf)
    T κ ρ r hr hκ hρ 1 (fun _ => U) (fun _ => inferInstance)
  unfold nativeJetFamilyMass nativePositionTrimFamily at h
  simp only [inv_one, one_pow, one_smul, tsum_fintype] at h
  rw [Fintype.sum_sigma] at h
  simpa only [Finset.univ_unique, Finset.sum_singleton] using h

/-- The pretrim mass of a row at outgoing divisor one is at most `4/R^2`
times its engineering mass at fermion weight `ρ * sqrt (1/2)`. -/
theorem nativeJetMass_pretrim_le_engineering {f : ℕ} (hf : Even f) (dirs : Fin f → List (Fin 2))
    (T κ ρ R : ℝ) [Fact (0 < R*T)] (hρ : 0 ≤ ρ) (hR : 0 < R)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    nativeJetMass T κ ρ (R/2) R dirs U ≤
      ENNReal.ofReal (4/R^2) * (ENNReal.ofReal ((ρ * Real.sqrt (1/2) * Real.sqrt R)^f *
        R^(ordinaryJetOrder dirs)) *
        ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • z l) ∂U.variation) := by
  have h := nativePositionPretrim_weight_le f 0 (ordinaryJetOrder dirs) hf ρ R hρ hR 1
  simp only [norm_one, one_pow, mul_one, pow_zero] at h
  unfold nativeJetMass
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl

/-- **Per-row branch and contact bounds.** On the selected torus, for one
untrimmed undivided row of finite incoming rows with finite weighted
masses, the kinetic test of its torus Taylor branches is at most
`sqrtDisc * 2π/(T (R/2) ρ^2) * 8 c_T * 4/R^2` times its pretrim
engineering mass at fermion weight `a = ρ sqrt(1/2)`, and its raw kinetic
contact amplitude at outgoing divisor one is at most a constant
independent of the period times the same mass. -/
theorem selectedPositionUndividedRow_branchContact_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let c := packet7InitialRadius D
      let T (L : ℝ) := (c / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)] (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      (2 * Real.pi / c) * 2^j ≤ L → Real.pi / T L ≤ R / 2 / 2 →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ n i k, (labels.directions n i k).length ≤ 2) →
      ∀ (U : NativePositionWords labels) [∀ n i, IsFiniteMeasure (U n i).variation],
      (∀ n i, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l)
          ∂(U n i).variation) < ⊤) →
      ∀ (ρ : ℝ), 0 < ρ →
      ∀ {r : ℕ} (p : NativePositionShellTuple I 0 r)
        (k : {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
          0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k}),
      let a := ρ * Real.sqrt (1/2)
      let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
        (fun l => labels.colors _ (p l)) k
      let row := nativePositionUndividedTupleRow labels D g j L U p k
      let Wk := ENNReal.ofReal ((a * Real.sqrt R)^K.degree *
          R^(ordinaryJetOrder (K.directions fun l => labels.directions _ (p l)))) *
        ∫⁻ z, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • z l) ∂row.variation
      let pc := min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R
      ‖nativePositionUndividedRowBranchKinetic labels D g j L U p k‖ₑ ≤
          ENNReal.ofReal ((packet7C3Parameters D).sqrtDisc * (2 * Real.pi / (T L * (R/2) * ρ^2))) *
            (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * ENNReal.ofReal (4/R^2) * Wk ∧
      ‖nativePositionUndividedRowKineticContact labels D g j L U p k‖ₑ ≤
          (24 * (1 + 2 * ENNReal.ofReal (1/R)) * ENNReal.ofReal pc⁻¹) * Wk := by
  obtain ⟨κ₀, hκ₀, hFin⟩ := selectedPositionTorusSubsetCoefficient_finite_weighted P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j D R c T hz L hL _ _ _ κ hκ hκ₀' hSize hFine I labels hDirs U _ hU ρ hρ r p k a K row
    Wk pc
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have ha : 0 < a := mul_pos hρ (Real.sqrt_pos.mpr (by norm_num))
  let dirsP := fun l => labels.directions _ (p l)
  obtain ⟨hRowFin, hRowW⟩ := hFin i g j hz hL κ hκ.le hκ₀' K 0 dirsP (fun l a => hDirs _ _ a)
    (fun l => labels.even _ (p l)) (Fin.elim0 : Fin 0 → Σ l : Fin (r+1),
      Fin (nativePositionTupleSector 0 l).val) (fun _ => 1) 1 (fun l => U _ (p l))
    (fun l => hU _ (p l))
  have : IsFiniteMeasure row.variation := hRowFin
  let trim := K.trim dirsP (nativePositionSourceDegree_le 0)
  have hRows (b : trim.Branch) : IsFiniteMeasure
      (trim.measure (nativePositionTrimGeometryT (T L) R hR) row b).variation :=
    NativePositionTrim.measure_isFiniteMeasure_T trim b K.degree_pos (T L) κ R hR hκ row hRowW
  constructor
  · have H1 := nativePositionUndividedRowBranchKinetic_enorm_le labels D g j hL hSize κ ρ hκ.le hρ
      hFine U p k hRows
    have H2 := trim.branches_mass_le_T K.degree_pos (T L) κ ρ R hR hκ hρ.le row
    have H3 := nativeJetMass_pretrim_le_engineering K.degree_even (K.directions dirsP) (T L) κ ρ R
      hρ.le hR row
    refine H1.trans ((mul_le_mul' le_rfl (H2.trans (mul_le_mul' le_rfl H3))).trans_eq ?_)
    dsimp only [Wk, a]
    ring
  · have H4 := nativePositionContactAmplitudeT_enorm_le_engineeringMass trim (T L) κ R a hR hκ ha
      K.colors 1 row (nativePositionKineticLabel true 1)
    simp only [inv_one, one_pow, enorm_one, max_self, one_mul] at H4
    exact H4

/-- **Depth-uniform per-row kinetic contact bound.** The raw kinetic
contact amplitude at outgoing divisor one of one untrimmed undivided torus
row is at most `72/(a² R²)` times its pretrim engineering mass at fermion
weight `a > 0`. -/
theorem nativePositionUndividedRowKineticContact_enorm_le_sharp
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * (packet7InitialRadius D / 2 * L))]
    (U : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 0 r)
    (k : {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
      0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k})
    (κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a) :
    let R := ((2 : ℝ)^j)⁻¹
    let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
      (fun l => labels.colors _ (p l)) k
    ‖nativePositionUndividedRowKineticContact labels D g j L U p k‖ₑ ≤
      (72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)) *
        (ENNReal.ofReal ((a * Real.sqrt R)^K.degree *
          R^(ordinaryJetOrder (K.directions fun l => labels.directions _ (p l)))) *
        ∫⁻ z, referenceUV_torusSteinerWeight (R*(packet7InitialRadius D / 2 * L)) κ
          (fun l => R • z l) ∂(nativePositionUndividedTupleRow labels D g j L U p k).variation) := by
  intro R K
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hR1 : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have H := nativePositionContactAmplitudeT_enorm_le_engineeringMass_degreeTwo
    (K.trim (fun l => labels.directions _ (p l)) (nativePositionSourceDegree_le 0))
    (packet7InitialRadius D / 2 * L) κ R a hR hR1 hκ ha K.colors 1
    (nativePositionUndividedTupleRow labels D g j L U p k) (nativePositionKineticLabel true 1) rfl
  simp only [inv_one, enorm_one, one_mul] at H
  exact H

/-- **K1b summed: kinetic test = branch error + raw kinetic contacts.**
On the guarded native run with summable scalar logarithm at depth `j`, on a
dyadically large period, for a position family of finite incoming rows
with finite weighted masses whose ordinary words reconstruct the depth-`j`
shell input on the receiving mask, under the degree reserves and the
ordinary activity guard `θ E ≤ 1/2` (`E` the total ordinary price at
weight `A`): the branch errors and the raw kinetic contacts at outgoing
divisor one of the untrimmed undivided rows are absolutely summable over
(order, tuple), the second kinetic test of the native potential at depth
`j+1` equals their sums as `E_L + sqrtDisc * I * κ_L`, `‖E_L‖` is at most
`sqrtDisc * 2π/(T (R/2) ρ^2)` times a period-independent multiple of the
budget `B = R^2 (N E + 8 θ E^2)`, and `‖κ_L‖` is at most a
period-independent constant times `B`, the second constant `72/(a² R²)` (with
`a = ρ √(1/2)`) making `‖κ_L‖ ≤ 72/a² · (N E + 8 θ E²)` uniform in depth. -/
theorem selectedPositionOrdinaryKineticTest_eq_branchError_add_contacts
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let c := packet7InitialRadius D
      let T (L : ℝ) := (c / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)] (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      (2 * Real.pi / c) * 2^j ≤ L → Real.pi / T L ≤ R / 2 / 2 →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I),
      (∀ n i k, (labels.directions n i k).length ≤ 2) →
      ∀ (U : NativePositionWords labels) [∀ n i, IsFiniteMeasure (U n i).variation],
      (∀ n i, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l)
          ∂(U n i).variation) < ⊤) →
      (∀ᶠ N : ℤ in Filter.atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      ∀ (ρ A : ℝ), 0 < ρ → 0 < A →
      ρ * Real.sqrt (1/2) + 4 * Real.sqrt Γ ≤ A → ρ * Real.sqrt (1/2) + A/4 ≤ A →
      Γ ≤ (A/4)^2 →
      let Q := packet7C3Parameters D
      let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
      let Ain := gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V j L)
      let Pr := nativeReceivingLowModeProjection c L j
      let bs := basis (irDim c L)
      let a' : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
      let Y := fun i : I 0 => nativeSuccessorPairedJetWord c L (T L) a'
        (labels.colors 0 i) (labels.directions 0 i) (U 0 i)
      let e (l : I 0) :=
        ENNReal.ofReal (A^(labels.degree 0 l) * (Real.sqrt R)^(labels.degree 0 l) *
          R^(ordinaryJetOrder (labels.directions 0 l)) / R^2) *
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂(U 0 l).variation
      ENNReal.ofReal θ * (∑' l, e l) ≤ 1/2 →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute Ain) n)‖) →
      (∀ v, Summable fun i => ‖bs.coord v (Pr (Y i))‖) →
      (∀ v, HasSum (fun i => bs.coord v (Pr (Y i))) (bs.coord v (Pr Ain))) →
      let br (x : Σ r, NativePositionShellTuple I 0 r) := ((x.1+1 : ℕ) : ℂ)⁻¹ *
        ∑ k, nativePositionUndividedRowBranchKinetic labels D g j L U x.2 k
      let ct (x : Σ r, NativePositionShellTuple I 0 r) := ((x.1+1 : ℕ) : ℂ)⁻¹ *
        ∑ k, nativePositionUndividedRowKineticContact labels D g j L U x.2 k
      let B := ENNReal.ofReal (R^2) * (ENNReal.ofReal N * (∑' l, e l) +
          8 * ENNReal.ofReal θ * (∑' l, e l) * (∑' l, e l))
      let a := ρ * Real.sqrt (1/2)
      let pc := min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R
      Summable br ∧ Summable ct ∧
      nativeKineticTestTwo c L (V (j+1) L) = (∑' x, br x) + (Q.sqrtDisc : ℂ) * (Complex.I * ∑' x, ct x) ∧
      ‖∑' x, br x‖ₑ ≤ ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T L * (R/2) * ρ^2))) *
          (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * ENNReal.ofReal (4/R^2) * B ∧
      ‖∑' x, ct x‖ₑ ≤ (24 * (1 + 2 * ENNReal.ofReal (1/R)) * ENNReal.ofReal pc⁻¹) * B ∧
      ‖∑' x, ct x‖ₑ ≤ (72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)) * B := by
  classical
  obtain ⟨κ1, hκ1, hK1b⟩ := selectedPositionOrdinaryKineticTest_hasSum_branchesAndContacts P
  obtain ⟨θ, Γ, N, κ2, hθ, hΓ, hN, hκ2, hBud⟩ := selectedPositionUndividedRows_engineeringBudget P
  obtain ⟨κ3, hκ3, hRow⟩ := selectedPositionUndividedRow_branchContact_le P
  refine ⟨θ, Γ, N, min κ1 (min κ2 κ3), hθ, hΓ, hN, lt_min hκ1 (lt_min hκ2 hκ3), ?_⟩
  intro i g j D R c T hz L hL _ _ _ κ hκ hcap hSize hFine I labels hDirs U _ hU hUV hIR ρ A hρ hA
    hRes4 hRes hGram Q V Ain Pr bs a' Y e hsmall hVac hYs hY br ct B a pc
  have hX := hK1b i g j hz hL κ hκ (hcap.trans (min_le_left _ _)) hSize labels hDirs U hU hUV hIR
    hVac hYs hY
  have ha : 0 ≤ a := by positivity
  have hB := hBud i g j hz hL κ hκ.le (hcap.trans ((min_le_right _ _).trans (min_le_left _ _)))
    labels hDirs U a A ha hA hRes4 hRes hGram hsmall
  have hEtop : (∑' l, e l) < ⊤ := by
    refine ENNReal.lt_top_of_mul_ne_top_right (hsmall.trans_lt (by norm_num)).ne ?_
    exact (ENNReal.ofReal_pos.mpr hθ).ne'
  have hBtop : B < ⊤ := by
    have := hEtop.ne
    dsimp only [B]
    finiteness
  let EMx (x : Σ r, NativePositionShellTuple I 0 r) :=
    nativePositionUndividedTupleEngineeringMass labels D g j L κ a U x.2
  have hEMsum : (∑' x, EMx x) ≤ B := by
    rw [ENNReal.tsum_sigma']
    exact hB
  have hinv (n : ℕ) : ‖((n+1 : ℕ) : ℂ)⁻¹‖ₑ ≤ 1 := by
    rw [← ofReal_norm, norm_inv, Complex.norm_natCast]
    exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n))
  have hs (F : (Σ r, NativePositionShellTuple I 0 r) → ℂ) (C : ℝ≥0∞) (hC : C < ⊤)
      (hF : ∀ x, ‖F x‖ₑ ≤ C * EMx x) : Summable F ∧ ‖∑' x, F x‖ₑ ≤ C * B := by
    have htot : (∑' x, ‖F x‖ₑ) ≤ C * B :=
      (ENNReal.tsum_le_tsum hF).trans (by rw [ENNReal.tsum_mul_left]; exact mul_le_mul' le_rfl hEMsum)
    have hne : (∑' x, (‖F x‖₊ : ℝ≥0∞)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top hC.ne hBtop.ne) (by simpa only [enorm_eq_nnnorm] using htot)
    exact ⟨Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.mp hne),
      enorm_tsum_le_tsum_enorm.trans htot⟩
  have hRowSum (F : ∀ {r : ℕ} (p : NativePositionShellTuple I 0 r),
        {k : ∀ l, Finset (Fin (labels.degree _ (p l))) // 0 < ∑ l, (k l).card ∧
          NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k} → ℂ) (C : ℝ≥0∞)
      (hF : ∀ {r : ℕ} (p : NativePositionShellTuple I 0 r) k, ‖F p k‖ₑ ≤ C *
        (ENNReal.ofReal ((a * Real.sqrt R)^(nativePositionRetainedSubsetOfSlots
          (fun l => labels.even _ (p l)) (fun l => labels.colors _ (p l)) k).degree *
          R^(ordinaryJetOrder ((nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
            (fun l => labels.colors _ (p l)) k).directions fun l => labels.directions _ (p l)))) *
        ∫⁻ z, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • z l)
          ∂(nativePositionUndividedTupleRow labels D g j L U p k).variation))
      (x : Σ r, NativePositionShellTuple I 0 r) :
      ‖((x.1+1 : ℕ) : ℂ)⁻¹ * ∑ k, F x.2 k‖ₑ ≤ C * EMx x := by
    rw [enorm_mul]
    calc
      _ ≤ 1 * ∑ k, ‖F x.2 k‖ₑ := mul_le_mul' (hinv x.1) (enorm_sum_le _ _)
      _ ≤ ∑ k, C * _ := by rw [one_mul]; exact Finset.sum_le_sum fun k _ => hF x.2 k
      _ = C * EMx x := by rw [← Finset.mul_sum]; rfl
  obtain ⟨hbrS, hbrB⟩ := hs br (ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T L * (R/2) * ρ^2))) *
      (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * ENNReal.ofReal (4/R^2)) (by finiteness)
    (hRowSum (fun p k => nativePositionUndividedRowBranchKinetic labels D g j L U p k) (ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T L * (R/2) * ρ^2))) *
      (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * ENNReal.ofReal (4/R^2))
      (fun p k => (hRow i g j hz hL κ hκ
        (hcap.trans ((min_le_right _ _).trans (min_le_right _ _))) hSize hFine labels hDirs U hU ρ hρ
        p k).1))
  obtain ⟨hctS, hctB⟩ := hs ct (24 * (1 + 2 * ENNReal.ofReal (1/R)) * ENNReal.ofReal pc⁻¹) (by finiteness)
    (hRowSum (fun p k => nativePositionUndividedRowKineticContact labels D g j L U p k) (24 * (1 + 2 * ENNReal.ofReal (1/R)) * ENNReal.ofReal pc⁻¹)
      (fun p k => (hRow i g j hz hL κ hκ
        (hcap.trans ((min_le_right _ _).trans (min_le_right _ _))) hSize hFine labels hDirs U hU ρ hρ
        p k).2))
  have ha0 : 0 < a := mul_pos hρ (Real.sqrt_pos.mpr (by norm_num))
  obtain ⟨-, hctB'⟩ := hs ct (72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)) (by finiteness)
    (hRowSum (fun p k => nativePositionUndividedRowKineticContact labels D g j L U p k)
      (72 * ENNReal.ofReal ((a^2 * R^2)⁻¹))
      (fun p k => nativePositionUndividedRowKineticContact_enorm_le_sharp labels D g j L U p k
        κ a hκ ha0))
  refine ⟨hbrS, hctS, ?_, hbrB, hctB, hctB'⟩
  have hsplit (r : ℕ) :
      (∑' p : NativePositionShellTuple I 0 r, ((r+1 : ℕ) : ℂ)⁻¹ *
        ∑ k, (nativePositionUndividedRowBranchKinetic labels D g j L U p k +
          (Q.sqrtDisc : ℂ) * (Complex.I * nativePositionUndividedRowKineticContact labels D g j L U p k))) =
      (∑' p, br ⟨r, p⟩) + (Q.sqrtDisc : ℂ) * (Complex.I * ∑' p, ct ⟨r, p⟩) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hbrS.sigma_factor r).tsum_add
      (((hctS.sigma_factor r).mul_left _).mul_left _)]
    congr 1
    funext p
    simp only [br, ct]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hX' := hX.congr_fun fun r => (hsplit r).symm
  have hB' : HasSum (fun r => ∑' p : NativePositionShellTuple I 0 r, br ⟨r, p⟩) (∑' x, br x) :=
    hbrS.hasSum.sigma fun r => (hbrS.sigma_factor r).hasSum
  have hC' : HasSum (fun r => ∑' p : NativePositionShellTuple I 0 r, ct ⟨r, p⟩) (∑' x, ct x) :=
    hctS.hasSum.sigma fun r => (hctS.sigma_factor r).hasSum
  exact hX'.unique (hB'.add ((hC'.mul_left Complex.I).mul_left _))

end TiltedIsing.Impl.Reference.Packet7R1
