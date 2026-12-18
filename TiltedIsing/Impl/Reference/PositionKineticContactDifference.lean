-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionKineticBranchSum
public import TiltedIsing.Impl.Reference.PositionKineticPriceUniform
import TiltedIsing.Impl.Reference.PositionTorusHistoryTelescope
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import Mathlib.Tactic

/-! # The raw kinetic contacts depend Lipschitz-continuously on the incoming words

K2, step (2). The untrimmed undivided torus rows of an ordinary tuple are
multilinear in its words (`NativePositionRetainedSubset.coefficientT_sub_eq_sum`)
and the raw kinetic contact amplitude is linear in the row
(`nativePositionContactAmplitudeT_sub`). With the depth-uniform per-row
contact bound and the connected difference budget, the raw kinetic contact
series of two word families `U`, `V` differ by at most
`72/(a² R²) · R² (N D + 40 θ E D)`, where `D` is the price of `U - V` and
`E` the sum of the prices of `U` and `V`. For `U = U_L` the torus words and
`V` the plane words, `D → 0` by `Comparison(p)`, so the difference of the
contact series tends to zero. -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

section DifferenceMass

variable {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L κ a : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    (U V : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 0 r)

/-- The pretrim engineering mass, at fermion weight `a`, of the differences
of the untrimmed undivided rows of one ordinary tuple for two word
families. -/
@[expose] noncomputable def nativePositionUndividedTupleDifferenceMass : ℝ≥0∞ :=
  let R := ((2 : ℝ)^j)⁻¹
  let T := packet7InitialRadius D / 2 * L
  ∑ k, ENNReal.ofReal ((a * Real.sqrt R)^(nativePositionRetainedSubsetOfSlots
      (fun l => labels.even _ (p l)) (fun l => labels.colors _ (p l)) k).degree *
      R^(ordinaryJetOrder ((nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
        (fun l => labels.colors _ (p l)) k).directions fun l => labels.directions _ (p l)))) *
    ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • z l)
      ∂(nativePositionUndividedTupleRow labels D g j L U p k -
        nativePositionUndividedTupleRow labels D g j L V p k).variation

end DifferenceMass

/-- A one-vertex row is linear in its word. -/
theorem nativePositionUndividedTupleRow_sub_of_zero
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (U V : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation]
    [∀ n l, IsFiniteMeasure (V n l).variation] (p : NativePositionShellTuple I 0 0) (k) :
    nativePositionUndividedTupleRow labels D g j L U p k -
        nativePositionUndividedTupleRow labels D g j L V p k =
      nativePositionUndividedTupleRow labels D g j L (U - V) p k := by
  classical
  unfold nativePositionUndividedTupleRow
  rw [NativePositionRetainedSubset.coefficientT_sub_eq_sum D g j hL, Fin.sum_univ_one]
  congr 1
  funext l
  have hl : l = 0 := Fin.ext (by have := l.isLt; omega)
  split_ifs with h1
  · rfl
  all_goals exact absurd hl h1

/-- Each factor of a telescoped tuple price is at most the price of the
difference in its slot and the sum of the two prices elsewhere. -/
theorem prod_mixedPrice_le {r : ℕ} {M : Fin (r+1) → Type*}
    [∀ l, Sub (M l)] (price : ∀ l, M l → ℝ≥0∞) (U V : ∀ l, M l) (i : Fin (r+1)) :
    (∏ l, price l (if l = i then U l - V l else if l < i then U l else V l)) ≤
      ∏ l, if l = i then price l (U l - V l) else price l (U l) + price l (V l) := by
  refine Finset.prod_le_prod fun l _ => ?_
  split_ifs
  · exact le_rfl
  · exact le_self_add
  · exact le_add_self

/-- **Tuple difference budget.** The difference engineering mass of the
untrimmed undivided rows of two word families is at most a constant times
the price of the difference for one-vertex tuples, and `θ^r` times the
telescoped product of prices for tuples of `r+1 ≥ 2` words. -/
theorem selectedPositionUndividedTuple_differenceMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < (packet7InitialRadius D / 2) * L)]
        [Fact (0 < R * ((packet7InitialRadius D / 2) * L))]
        (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      ∀ (U V : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation]
        [∀ n l, IsFiniteMeasure (V n l).variation] (a A : ℝ),
        0 ≤ a → 0 < A → a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let T := (packet7InitialRadius D / 2) * L
      let price (n : Fin 2) (l : I n)
          (μ : VectorMeasure ((Fin (labels.degree n l) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
          R^(ordinaryJetOrder (labels.directions n l)) / R^2) *
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂μ.variation
      ∀ {r : ℕ} (p : NativePositionShellTuple I 0 r),
      (∀ k, IsFiniteMeasure (nativePositionUndividedTupleRow labels D g j L U p k).variation ∧
        IsFiniteMeasure (nativePositionUndividedTupleRow labels D g j L V p k).variation) ∧
      (r = 0 → nativePositionUndividedTupleDifferenceMass labels D g j L κ a U V p ≤
        ENNReal.ofReal N * (ENNReal.ofReal (R^2) * price _ (p 0) (U _ (p 0) - V _ (p 0)))) ∧
      (0 < r → nativePositionUndividedTupleDifferenceMass labels D g j L κ a U V p ≤
        ENNReal.ofReal (R^2) * ENNReal.ofReal θ ^ r *
          ∑ i, ∏ l, price _ (p l) (if l = i then U _ (p l) - V _ (p l)
            else if l < i then U _ (p l) else V _ (p l))) := by
  classical
  obtain ⟨θ1, Γ1, N, κ1, hθ1, hΓ1, hN, hκ1, H⟩ := selectedPositionUndividedTuple_engineeringMass_le P
  obtain ⟨Bc, Γc, κc, hBc, hΓc, hκc, hConn⟩ :=
    selectedPositionTorusConnectedTuple_engineeringMass_of_inputMass P
  refine ⟨Bc/Γc, max Γ1 Γc, N, min κ1 κc, div_pos hBc (zero_lt_one.trans_le hΓc),
    hΓ1.trans (le_max_left _ _), hN, lt_min hκ1 hκc, ?_⟩
  intro i g j D R hz L hL _ _ κ hκ hcap I labels hDirs U V _ _ a A ha hA hRes4 hRes hGram T price
    r p
  have hR : 0 < R := by dsimp [R]; positivity
  have hRes4' (Γ' : ℝ) (h : Γ' ≤ max Γ1 Γc) : a + 4 * Real.sqrt Γ' ≤ A :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num))).trans hRes4
  have hU := H i g j hz hL κ hκ (hcap.trans (min_le_left _ _)) labels hDirs U a A ha hA
    (hRes4' Γ1 (le_max_left _ _)) hRes ((le_max_left _ _).trans hGram) p
  have hV := H i g j hz hL κ hκ (hcap.trans (min_le_left _ _)) labels hDirs V a A ha hA
    (hRes4' Γ1 (le_max_left _ _)) hRes ((le_max_left _ _).trans hGram) p
  refine ⟨fun k => ⟨hU.1 k, hV.1 k⟩, ?_, ?_⟩
  · intro hr
    subst hr
    have : ∀ n l, IsFiniteMeasure ((U - V) n l).variation := fun n l =>
      isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    have hUV := (H i g j hz hL κ hκ (hcap.trans (min_le_left _ _)) labels hDirs (U - V) a A ha hA
      (hRes4' Γ1 (le_max_left _ _)) hRes ((le_max_left _ _).trans hGram) p).2.1 rfl
    have hEq : nativePositionUndividedTupleDifferenceMass labels D g j L κ a U V p =
        nativePositionUndividedTupleEngineeringMass labels D g j L κ a (U - V) p := by
      unfold nativePositionUndividedTupleDifferenceMass nativePositionUndividedTupleEngineeringMass
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [nativePositionUndividedTupleRow_sub_of_zero labels D g j hL U V p k]
    rw [hEq]
    exact hUV
  · intro hr
    let f (l : Fin (r+1)) := labels.degree _ (p l)
    let β (l : Fin (r+1)) := labels.colors _ (p l)
    let dirs (l : Fin (r+1)) := labels.directions _ (p l)
    let hf (l : Fin (r+1)) := labels.even _ (p l)
    let keep : Fin 0 → Σ l : Fin (r+1), Fin (nativePositionTupleSector 0 l).val := Fin.elim0
    let row (K : NativePositionRetainedSubset f β) (Y : NativePositionWords labels) :=
      K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs keep
        (fun l => Y _ (p l)) (fun _ => 1) 1
    let Wout (K : NativePositionRetainedSubset f β) :=
      ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
        ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • z l)
          ∂(row K U - row K V).variation
    have hInj : nativePositionUndividedTupleDifferenceMass labels D g j L κ a U V p ≤
        ∑' K, Wout K := by
      have hfin : (∑ k, Wout (nativePositionRetainedSubsetOfSlots hf β k)) =
          ∑' k, Wout (nativePositionRetainedSubsetOfSlots hf β k) := (tsum_fintype _).symm
      exact hfin.trans_le (ENNReal.tsum_comp_le_tsum_of_injective
        (nativePositionRetainedSubsetOfSlots_injective hf β) Wout)
    have hResC : a + 4 * Real.sqrt Γc ≤ A := hRes4' Γc (le_max_right _ _)
    have h := (hConn i g j hz hL κ hκ (hcap.trans (min_le_right _ _)) β hr 0 dirs
      (fun l a => hDirs _ _ a) hf keep (fun _ => 1) 1 a A ha hResC).2
      (fun l => U _ (p l)) (fun l => V _ (p l))
    simp only [one_mul, one_pow, Finset.prod_const_one, mul_one] at h
    refine hInj.trans (h.trans ?_)
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i' _ => ?_
    exact positionUndividedConnected_weight_le hr f (fun l => ordinaryJetOrder (dirs l)) R A
      (Bc/Γc) hR hA.le (div_pos hBc (zero_lt_one.trans_le hΓc)).le _

/-- **Depth-uniform per-row bound for differences.** The difference of the
raw kinetic contacts of one untrimmed undivided row for two word families is
at most `72/(a² R²)` times the pretrim engineering mass of the row
difference. -/
theorem nativePositionUndividedRowKineticContact_sub_enorm_le_sharp
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * (packet7InitialRadius D / 2 * L))]
    (U V : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 0 r)
    (k : {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
      0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k})
    (κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    [IsFiniteMeasure (nativePositionUndividedTupleRow labels D g j L U p k).variation]
    [IsFiniteMeasure (nativePositionUndividedTupleRow labels D g j L V p k).variation] :
    let R := ((2 : ℝ)^j)⁻¹
    let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
      (fun l => labels.colors _ (p l)) k
    ‖nativePositionUndividedRowKineticContact labels D g j L U p k -
        nativePositionUndividedRowKineticContact labels D g j L V p k‖ₑ ≤
      (72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)) *
        (ENNReal.ofReal ((a * Real.sqrt R)^K.degree *
          R^(ordinaryJetOrder (K.directions fun l => labels.directions _ (p l)))) *
        ∫⁻ z, referenceUV_torusSteinerWeight (R*(packet7InitialRadius D / 2 * L)) κ
          (fun l => R • z l) ∂(nativePositionUndividedTupleRow labels D g j L U p k -
            nativePositionUndividedTupleRow labels D g j L V p k).variation) := by
  intro R K
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hR1 : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  unfold nativePositionUndividedRowKineticContact
  rw [← nativePositionContactAmplitudeT_sub]
  have H := nativePositionContactAmplitudeT_enorm_le_engineeringMass_degreeTwo
    (K.trim (fun l => labels.directions _ (p l)) (nativePositionSourceDegree_le 0))
    (packet7InitialRadius D / 2 * L) κ R a hR hR1 hκ ha K.colors 1
    (nativePositionUndividedTupleRow labels D g j L U p k -
      nativePositionUndividedTupleRow labels D g j L V p k) (nativePositionKineticLabel true 1) rfl
  simp only [inv_one, enorm_one, one_mul] at H
  exact H

/-- Per tuple: the averaged raw kinetic contacts of two word families differ by
at most `72/(a² R²)` times the difference engineering mass of the tuple. -/
theorem nativePositionUndividedTupleKineticContact_sub_enorm_le
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * (packet7InitialRadius D / 2 * L))]
    (U V : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 0 r)
    (κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (hFin : ∀ k, IsFiniteMeasure (nativePositionUndividedTupleRow labels D g j L U p k).variation ∧
      IsFiniteMeasure (nativePositionUndividedTupleRow labels D g j L V p k).variation) :
    ‖((r+1 : ℕ) : ℂ)⁻¹ * ∑ k, nativePositionUndividedRowKineticContact labels D g j L U p k -
        ((r+1 : ℕ) : ℂ)⁻¹ * ∑ k, nativePositionUndividedRowKineticContact labels D g j L V p k‖ₑ ≤
      (72 * ENNReal.ofReal ((a^2 * (((2 : ℝ)^j)⁻¹)^2)⁻¹)) *
        nativePositionUndividedTupleDifferenceMass labels D g j L κ a U V p := by
  have hinv : ‖((r+1 : ℕ) : ℂ)⁻¹‖ₑ ≤ 1 := by
    rw [← ofReal_norm, norm_inv, Complex.norm_natCast]
    exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos r))
  rw [← mul_sub, ← Finset.sum_sub_distrib, enorm_mul]
  calc
    _ ≤ 1 * ∑ k, ‖nativePositionUndividedRowKineticContact labels D g j L U p k -
        nativePositionUndividedRowKineticContact labels D g j L V p k‖ₑ :=
      mul_le_mul' hinv (enorm_sum_le _ _)
    _ ≤ ∑ k, (72 * ENNReal.ofReal ((a^2 * (((2 : ℝ)^j)⁻¹)^2)⁻¹)) * _ := by
      rw [one_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      obtain ⟨hUf, hVf⟩ := hFin k
      exact nativePositionUndividedRowKineticContact_sub_enorm_le_sharp labels D g j L U V p k κ a
        hκ ha
    _ = _ := by
      rw [← Finset.mul_sum]
      rfl

/-- **Summed difference budget.** Under the activity guard
`θ (E_U + E_V) ≤ 1/2`, the difference engineering masses of the untrimmed
undivided rows of all ordinary tuples of all orders sum to at most
`R² (N D + 32 θ E D + 8 θ E D)`, `D` the price of `U - V` and `E` the sum of
the prices of `U` and `V`. -/
theorem selectedPositionUndividedRows_differenceBudget
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < (packet7InitialRadius D / 2) * L)]
        [Fact (0 < R * ((packet7InitialRadius D / 2) * L))]
        (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      ∀ (U V : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation]
        [∀ n l, IsFiniteMeasure (V n l).variation] (a A : ℝ),
        0 ≤ a → 0 < A → a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let T := (packet7InitialRadius D / 2) * L
      let price (n : Fin 2) (l : I n)
          (μ : VectorMeasure ((Fin (labels.degree n l) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
          R^(ordinaryJetOrder (labels.directions n l)) / R^2) *
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂μ.variation
      let eU (l : I 0) := price 0 l (U 0 l)
      let eV (l : I 0) := price 0 l (V 0 l)
      let eD (l : I 0) := price 0 l (U 0 l - V 0 l)
      ENNReal.ofReal θ * ((∑' l, eU l) + ∑' l, eV l) ≤ 1/2 →
      (∑' r, ∑' p : NativePositionShellTuple I 0 r,
          nativePositionUndividedTupleDifferenceMass labels D g j L κ a U V p) ≤
        ENNReal.ofReal (R^2) * (ENNReal.ofReal N * (∑' l, eD l) +
          (32 * ENNReal.ofReal θ * ((∑' l, eU l) + ∑' l, eV l) * (∑' l, eD l) +
            8 * ENNReal.ofReal θ * ((∑' l, eU l) + ∑' l, eV l) * (∑' l, eD l))) := by
  classical
  obtain ⟨θ, Γ, N, κ₀, hθ, hΓ, hN, hκ₀, H⟩ := selectedPositionUndividedTuple_differenceMass_le P
  refine ⟨θ, Γ, N, κ₀, hθ, hΓ, hN, hκ₀, ?_⟩
  intro i g j D R hz L hL _ _ κ hκ hcap I labels hDirs U V _ _ a A ha hA hRes4 hRes hGram T price
    eU eV eD hsmall
  let S {r : ℕ} (p : NativePositionShellTuple I 0 r) :=
    nativePositionUndividedTupleDifferenceMass labels D g j L κ a U V p
  let e (l : I 0) := eU l + eV l
  have hE : (∑' l, e l) = (∑' l, eU l) + ∑' l, eV l := ENNReal.tsum_add
  have hroot (r : ℕ) : (∑' p : NativePositionShellTuple I 0 r, S p) =
      ∑' h : I 0, ∑' t : Fin r → I 0, S (nativePositionRootedTuple h t) := by
    rw [← (nativePositionRootedTupleEquiv (I := I) 0 r).tsum_eq, ENNReal.tsum_prod']
    rfl
  have h0 : (∑' p : NativePositionShellTuple I 0 0, S p) ≤
      ENNReal.ofReal (R^2) * (ENNReal.ofReal N * ∑' l, eD l) := by
    rw [hroot 0]
    calc
      _ ≤ ∑' h : I 0, ∑' _t : Fin 0 → I 0, ENNReal.ofReal N * (ENNReal.ofReal (R^2) * eD h) :=
        ENNReal.tsum_le_tsum fun h => ENNReal.tsum_le_tsum fun t =>
          (H i g j hz hL κ hκ hcap labels hDirs U V a A ha hA hRes4 hRes hGram
            (nativePositionRootedTuple h t)).2.1 rfl
      _ = ∑' h : I 0, ENNReal.ofReal N * (ENNReal.ofReal (R^2) * eD h) := by
        congr 1
        funext h
        exact tsum_eq_single (Fin.elim0 : Fin 0 → I 0)
          fun t (ht : t ≠ Fin.elim0) => (ht (funext fun k => k.elim0)).elim
      _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        ring
  have h1 : (∑' n : ℕ, ∑' p : NativePositionShellTuple I 0 (n+1), S p) ≤
      ENNReal.ofReal (R^2) * (32 * ENNReal.ofReal θ * (∑' l, e l) * (∑' l, eD l) +
        8 * ENNReal.ofReal θ * (∑' l, e l) * (∑' l, eD l)) := by
    simp only [hroot]
    let C := ENNReal.ofReal (R^2)
    have hD (n : ℕ) (h : I 0) (t : Fin (n+1) → I 0) :
        S (nativePositionRootedTuple h t) ≤
          4 * (C * e h) * ENNReal.ofReal θ^(n+1) *
            (∑ l : Fin (n+1), ∏ k, if k = l then eD (t k) else e (t k)) +
          4 * (C * eD h) * ENNReal.ofReal θ^(n+1) * ∏ k, e (t k) := by
      let p := nativePositionRootedTuple (I := I) (m := 0) h t
      have h' := (H i g j hz hL κ hκ hcap labels hDirs U V a A ha hA hRes4 hRes hGram p).2.2
        (Nat.succ_pos _)
      have hmix : (∑ i', ∏ l, price _ (p l) (if l = i' then U _ (p l) - V _ (p l)
            else if l < i' then U _ (p l) else V _ (p l))) ≤
          ∑ i' : Fin (n+2), ∏ l : Fin (n+2), if l = i' then Fin.cons (eD h) (fun k => eD (t k)) l
            else Fin.cons (e h) (fun k => e (t k)) l := by
        refine Finset.sum_le_sum fun i' _ => ?_
        refine (prod_mixedPrice_le (fun l => price _ (p l)) (fun l => U _ (p l))
          (fun l => V _ (p l)) i').trans (le_of_eq ?_)
        refine Finset.prod_congr rfl fun l _ => ?_
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩ <;> rfl
      rw [nativeSquareRooted_telescope_split] at hmix
      refine h'.trans ((mul_le_mul' le_rfl hmix).trans ?_)
      let X := ∑ l : Fin (n+1), ∏ k, if k = l then eD (t k) else e (t k)
      let Y := ∏ k, e (t k)
      calc
        C * ENNReal.ofReal θ ^ (n+1) * (e h * X + eD h * Y) =
            C * e h * ENNReal.ofReal θ^(n+1) * X + C * eD h * ENNReal.ofReal θ^(n+1) * Y := by
          ring
        _ ≤ 4 * (C * e h * ENNReal.ofReal θ^(n+1) * X) +
            4 * (C * eD h * ENNReal.ofReal θ^(n+1) * Y) :=
          add_le_add (le_mul_of_one_le_left' (by norm_num)) (le_mul_of_one_le_left' (by norm_num))
        _ = _ := by ring
    have hsmall' : ENNReal.ofReal θ * (∑' l, e l) ≤ 1/2 := by rw [hE]; exact hsmall
    have hTot := (nativeSquareRootedConnected_mass_le_of_tupleRows e eD e eD
      (ENNReal.ofReal θ) C hsmall' (fun _ _ _ => 0) (fun n h t => S (nativePositionRootedTuple h t))
      (fun _ _ _ => bot_le) hD).2
    exact hTot
  rw [tsum_eq_zero_add' ENNReal.summable, mul_add]
  rw [hE] at h1
  exact add_le_add h0 h1

/-- **The raw kinetic contact series is Lipschitz in the incoming words.**
Under the activity guard `θ (E_U + E_V) ≤ 1/2`, the raw kinetic contacts at
outgoing divisor one of the untrimmed undivided rows of two word families
differ, summed absolutely over (order, tuple), by at most `72/(a² R²)` times
the summed difference budget. -/
theorem selectedPositionUndividedRows_kineticContact_difference_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < (packet7InitialRadius D / 2) * L)]
        [Fact (0 < R * ((packet7InitialRadius D / 2) * L))]
        [Fact (0 < (R/2) * ((packet7InitialRadius D / 2) * L))]
        (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      ∀ (U V : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation]
        [∀ n l, IsFiniteMeasure (V n l).variation] (a A : ℝ),
        0 < a → 0 < A → a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let T := (packet7InitialRadius D / 2) * L
      let price (n : Fin 2) (l : I n)
          (μ : VectorMeasure ((Fin (labels.degree n l) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
          R^(ordinaryJetOrder (labels.directions n l)) / R^2) *
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂μ.variation
      let eU (l : I 0) := price 0 l (U 0 l)
      let eV (l : I 0) := price 0 l (V 0 l)
      let eD (l : I 0) := price 0 l (U 0 l - V 0 l)
      ENNReal.ofReal θ * ((∑' l, eU l) + ∑' l, eV l) ≤ 1/2 →
      let ct (Y : NativePositionWords labels) (x : Σ r, NativePositionShellTuple I 0 r) :=
        ((x.1+1 : ℕ) : ℂ)⁻¹ * ∑ k, nativePositionUndividedRowKineticContact labels D g j L Y x.2 k
      (∑' x, ‖ct U x - ct V x‖ₑ) ≤ (72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)) *
        (ENNReal.ofReal (R^2) * (ENNReal.ofReal N * (∑' l, eD l) +
          (32 * ENNReal.ofReal θ * ((∑' l, eU l) + ∑' l, eV l) * (∑' l, eD l) +
            8 * ENNReal.ofReal θ * ((∑' l, eU l) + ∑' l, eV l) * (∑' l, eD l)))) := by
  classical
  obtain ⟨θ, Γ, N, κ₁, hθ, hΓ, hN, hκ₁, H2⟩ := selectedPositionUndividedRows_differenceBudget P
  obtain ⟨_θ', Γ', _N', κ₂, _hθ', _hΓ', _hN', hκ₂, H1⟩ := selectedPositionUndividedTuple_differenceMass_le P
  refine ⟨θ, max Γ Γ', N, min κ₁ κ₂, hθ, hΓ.trans (le_max_left _ _), hN, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j D R hz L hL _ _ _ κ hκ hcap I labels hDirs U V _ _ a A ha hA hRes4 hRes hGram T
    price eU eV eD hsmall ct
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hR1 : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hRes4' (Γ'' : ℝ) (h : Γ'' ≤ max Γ Γ') : a + 4 * Real.sqrt Γ'' ≤ A :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num))).trans hRes4
  have hB := H2 i g j hz hL κ hκ.le (hcap.trans (min_le_left _ _)) labels hDirs U V a A ha.le hA
    (hRes4' Γ (le_max_left _ _)) hRes ((le_max_left _ _).trans hGram) hsmall
  let Kc := 72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)
  have hx (x : Σ r, NativePositionShellTuple I 0 r) := nativePositionUndividedTupleKineticContact_sub_enorm_le
    labels D g j L U V x.2 κ a hκ ha (H1 i g j hz hL κ hκ.le (hcap.trans (min_le_right _ _)) labels
      hDirs U V a A ha.le hA (hRes4' Γ' (le_max_right _ _)) hRes ((le_max_right _ _).trans hGram) x.2).1
  have s1 : (∑' x, ‖ct U x - ct V x‖ₑ) ≤ ∑' x : (Σ r, NativePositionShellTuple I 0 r),
      Kc * nativePositionUndividedTupleDifferenceMass labels D g j L κ a U V x.2 :=
    ENNReal.tsum_le_tsum hx
  have s2 : (∑' x : (Σ r, NativePositionShellTuple I 0 r),
      Kc * nativePositionUndividedTupleDifferenceMass labels D g j L κ a U V x.2) =
      Kc * ∑' r, ∑' p : NativePositionShellTuple I 0 r,
        nativePositionUndividedTupleDifferenceMass labels D g j L κ a U V p := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_sigma']
  exact (s1.trans_eq s2).trans (mul_le_mul' (le_refl Kc) hB)

/-- **Tannery with an extended-real envelope.** A series of complex terms
dominated, eventually in the filter, by a fixed envelope of finite sum
converges to the series of the termwise limits. -/
theorem tendsto_tsum_of_enorm_le_envelope {α X : Type*} {l : Filter α} (f : α → X → ℂ)
    (g : X → ℂ) (env : X → ℝ≥0∞) (henv : (∑' x, env x) ≠ ⊤)
    (hf : ∀ᶠ L in l, ∀ x, ‖f L x‖ₑ ≤ env x)
    (hlim : ∀ x, Tendsto (fun L => f L x) l (𝓝 (g x))) :
    Tendsto (fun L => ∑' x, f L x) l (𝓝 (∑' x, g x)) := by
  refine tendsto_tsum_of_dominated_convergence (bound := fun x => (env x).toReal)
    (ENNReal.summable_toReal henv) hlim ?_
  filter_upwards [hf] with L hL x
  have hx : env x ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top henv x
  have h := ENNReal.toReal_mono hx (hL x)
  simpa using h

/-- The period-independent kinetic envelope bounds the sum of the norms of
the individually weighted raw contacts of each tuple. -/
theorem selectedPositionUndividedRowNorms_kineticContact_planeEnvelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      (∀ n (l : I n), Nonempty (Fin (labels.degree n l) ⊕ Fin n.val)) →
      ∀ (U : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation] (a A : ℝ),
        0 < a → 0 < A → a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let eP (n : Fin 2) (l : I n) :=
        ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
          R^(ordinaryJetOrder (labels.directions n l)) / R^2) *
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U n l).variation
      let env (x : Σ r, NativePositionShellTuple I 0 r) : ℝ≥0∞ :=
        if x.1 = 0 then ENNReal.ofReal N * (ENNReal.ofReal (R^2) * eP _ (x.2 0))
        else ENNReal.ofReal (R^2) * ENNReal.ofReal θ ^ x.1 * ∏ l, eP _ (x.2 l)
      (∀ {L : ℝ}, 0 < L →
        ∀ [Fact (0 < (packet7InitialRadius D / 2) * L)]
          [Fact (0 < R * ((packet7InitialRadius D / 2) * L))]
          [Fact (0 < (R/2) * ((packet7InitialRadius D / 2) * L))]
          (x : Σ r, NativePositionShellTuple I 0 r),
          (∑ k, ‖((x.1+1 : ℕ) : ℂ)⁻¹ * nativePositionUndividedRowKineticContact labels D g j L U x.2 k‖ₑ) ≤
            (72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)) * env x) ∧
      (ENNReal.ofReal θ * (∑' l, eP 0 l) ≤ 1/2 →
        (∑' x, env x) ≤ ENNReal.ofReal (R^2) * (ENNReal.ofReal N * (∑' l, eP 0 l) +
          8 * ENNReal.ofReal θ * (∑' l, eP 0 l) * (∑' l, eP 0 l))) := by
  classical
  obtain ⟨θ, Γ, N, κ₀, hθ, hΓ, hN, hκ₀, H⟩ := selectedPositionUndividedTuple_engineeringMass_le P
  refine ⟨θ, Γ, N, κ₀, hθ, hΓ, hN, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap I labels hDirs hSlots U _ a A ha hA hRes4 hRes hGram eP env
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  refine ⟨?_, ?_⟩
  · intro L hL _ _ _ x
    let T := (packet7InitialRadius D / 2) * L
    let eT (n : Fin 2) (l : I n) :=
      ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
        R^(ordinaryJetOrder (labels.directions n l)) / R^2) *
      ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U n l).variation
    have hTP (n : Fin 2) (l : I n) : eT n l ≤ eP n l := by
      refine mul_le_mul' le_rfl (lintegral_mono fun y => ?_)
      have := hSlots n l
      exact referencePlanar_torusSteinerWeight_le_planar (R*T) κ hκ.le (R • y)
    have hB := H i g j hz hL κ hκ.le hcap labels hDirs U a A ha.le hA hRes4 hRes hGram x.2
    have hinv : ‖((x.1+1 : ℕ) : ℂ)⁻¹‖ₑ ≤ 1 := by
      rw [← ofReal_norm, norm_inv, Complex.norm_natCast]
      exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos x.1))
    have hEM : (∑ k, ‖((x.1+1 : ℕ) : ℂ)⁻¹ * nativePositionUndividedRowKineticContact labels D g j L U x.2 k‖ₑ) ≤
        (72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)) *
          nativePositionUndividedTupleEngineeringMass labels D g j L κ a U x.2 := by
      calc
        _ ≤ ∑ k, (72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)) * _ := by
          apply Finset.sum_le_sum
          intro k _
          rw [enorm_mul]
          simpa only [one_mul] using
            (mul_le_mul' hinv (nativePositionUndividedRowKineticContact_enorm_le_sharp
              labels D g j L U x.2 k κ a hκ ha))
        _ = _ := by
          rw [← Finset.mul_sum]
          rfl
    refine hEM.trans (mul_le_mul' le_rfl ?_)
    obtain ⟨r, p⟩ := x
    dsimp only [env]
    split_ifs with hr
    · subst hr
      exact (hB.2.1 rfl).trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hTP _ _)))
    · refine (hB.2.2 (Nat.pos_of_ne_zero hr)).trans (mul_le_mul' le_rfl ?_)
      exact Finset.prod_le_prod fun l _ => hTP _ _
  · intro hsmall
    let e (l : I 0) := eP 0 l
    have hroot (r : ℕ) : (∑' p : NativePositionShellTuple I 0 r, env ⟨r, p⟩) =
        ∑' h : I 0, ∑' t : Fin r → I 0, env ⟨r, nativePositionRootedTuple h t⟩ := by
      rw [← (nativePositionRootedTupleEquiv (I := I) 0 r).tsum_eq, ENNReal.tsum_prod']
      rfl
    have h0 : (∑' p : NativePositionShellTuple I 0 0, env ⟨0, p⟩) ≤
        ENNReal.ofReal (R^2) * (ENNReal.ofReal N * ∑' l, e l) := by
      rw [hroot 0]
      refine le_of_eq ?_
      calc
        _ = ∑' h : I 0, ∑' _t : Fin 0 → I 0, ENNReal.ofReal N * (ENNReal.ofReal (R^2) * e h) := by
          rfl
        _ = ∑' h : I 0, ENNReal.ofReal N * (ENNReal.ofReal (R^2) * e h) := by
          congr 1
          funext h
          exact tsum_eq_single (Fin.elim0 : Fin 0 → I 0)
            fun t (ht : t ≠ Fin.elim0) => (ht (funext fun k => k.elim0)).elim
        _ = _ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
          ring
    have h1 : (∑' n : ℕ, ∑' p : NativePositionShellTuple I 0 (n+1), env ⟨n+1, p⟩) ≤
        ENNReal.ofReal (R^2) * (8 * ENNReal.ofReal θ * (∑' l, e l) * (∑' l, e l)) := by
      simp only [hroot]
      let C := ENNReal.ofReal (R^2)
      have hM (n : ℕ) (h : I 0) (t : Fin (n+1) → I 0) :
          env ⟨n+1, nativePositionRootedTuple h t⟩ ≤
            4 * (C * e h) * ENNReal.ofReal θ^(n+1) * ∏ k, e (t k) := by
        change (if n + 1 = 0 then _ else _) ≤ _
        simp only [Nat.add_one_ne_zero, ↓reduceIte]
        rw [Fin.prod_univ_succ]
        change C * ENNReal.ofReal θ^(n+1) * (e h * ∏ k, e (t k)) ≤ _
        calc
          _ = 1 * (C * e h * ENNReal.ofReal θ^(n+1) * ∏ k, e (t k)) := by ring
          _ ≤ 4 * (C * e h * ENNReal.ofReal θ^(n+1) * ∏ k, e (t k)) :=
            mul_le_mul' (by norm_num) le_rfl
          _ = _ := by ring
      exact (nativeSquareRootedConnected_mass_le_of_tupleRows e (fun _ => 0) e (fun _ => 0)
        (ENNReal.ofReal θ) C hsmall (fun n h t => env ⟨n+1, nativePositionRootedTuple h t⟩)
        (fun _ _ _ => 0) hM (fun _ _ _ => bot_le)).1
    rw [ENNReal.tsum_sigma', tsum_eq_zero_add' ENNReal.summable, mul_add]
    exact add_le_add h0 h1

/-- **Period-independent envelope of the raw kinetic contacts.** For a fixed
family of words, the averaged raw kinetic contacts of each ordinary tuple
are bounded at every period by `72/(a² R²)` times an envelope built from
the PLANE prices of the words (which do not depend on the period); under
`θ E_P ≤ 1/2` the envelope sums to at most `R² (N E_P + 8 θ E_P²)`. -/
theorem selectedPositionUndividedRows_kineticContact_planeEnvelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      (∀ n (l : I n), Nonempty (Fin (labels.degree n l) ⊕ Fin n.val)) →
      ∀ (U : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation] (a A : ℝ),
        0 < a → 0 < A → a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let eP (n : Fin 2) (l : I n) :=
        ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
          R^(ordinaryJetOrder (labels.directions n l)) / R^2) *
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U n l).variation
      let env (x : Σ r, NativePositionShellTuple I 0 r) : ℝ≥0∞ :=
        if x.1 = 0 then ENNReal.ofReal N * (ENNReal.ofReal (R^2) * eP _ (x.2 0))
        else ENNReal.ofReal (R^2) * ENNReal.ofReal θ ^ x.1 * ∏ l, eP _ (x.2 l)
      (∀ {L : ℝ}, 0 < L →
        ∀ [Fact (0 < (packet7InitialRadius D / 2) * L)]
          [Fact (0 < R * ((packet7InitialRadius D / 2) * L))]
          [Fact (0 < (R/2) * ((packet7InitialRadius D / 2) * L))]
          (x : Σ r, NativePositionShellTuple I 0 r),
          ‖((x.1+1 : ℕ) : ℂ)⁻¹ * ∑ k, nativePositionUndividedRowKineticContact labels D g j L U x.2 k‖ₑ ≤
            (72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)) * env x) ∧
      (ENNReal.ofReal θ * (∑' l, eP 0 l) ≤ 1/2 →
        (∑' x, env x) ≤ ENNReal.ofReal (R^2) * (ENNReal.ofReal N * (∑' l, eP 0 l) +
          8 * ENNReal.ofReal θ * (∑' l, eP 0 l) * (∑' l, eP 0 l))) := by
  obtain ⟨θ, Γ, N, κ₀, hθ, hΓ, hN, hκ₀, H⟩ :=
    selectedPositionUndividedRowNorms_kineticContact_planeEnvelope P
  refine ⟨θ, Γ, N, κ₀, hθ, hΓ, hN, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap I labels hDirs hSlots U _ a A ha hA hRes4 hRes hGram eP env
  obtain ⟨hRows, hEnv⟩ := H i g j hz κ hκ hcap labels hDirs hSlots U a A ha hA hRes4 hRes hGram
  refine ⟨?_, hEnv⟩
  intro L hL _ _ _ x
  rw [Finset.mul_sum]
  exact (enorm_sum_le _ _).trans (hRows hL x)

/-- **The difference vanishes with the difference price.** A complex
difference bounded by `K (N D + 32 θ E D + 8 θ E D)` with `E` eventually
bounded and `D → 0` tends to zero. -/
theorem tendsto_zero_of_enorm_le_differencePrice
    {α : Type*} {l : Filter α} {X : α → ℂ} (K N θ : ℝ≥0∞) (hK : K ≠ ⊤) (hN : N ≠ ⊤)
    (hθ : θ ≠ ⊤) (E Dm : α → ℝ≥0∞) (E₀ : ℝ≥0∞) (hE₀ : E₀ ≠ ⊤) (hE : ∀ᶠ L in l, E L ≤ E₀)
    (hD : Tendsto Dm l (𝓝 0))
    (hX : ∀ᶠ L in l, ‖X L‖ₑ ≤
      K * (N * Dm L + (32 * θ * E L * Dm L + 8 * θ * E L * Dm L))) :
    Tendsto X l (𝓝 0) := by
  rw [tendsto_zero_iff_enorm_tendsto_zero]
  let c := K * (N + 32 * θ * E₀ + 8 * θ * E₀)
  have hc : c ≠ ⊤ := by dsimp only [c]; finiteness
  have hUp : Tendsto (fun L => c * Dm L) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hD (Or.inr hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hX, hE] with L hXL hEL
  refine hXL.trans ?_
  calc
    _ ≤ K * (N * Dm L + (32 * θ * E₀ * Dm L + 8 * θ * E₀ * Dm L)) := by gcongr
    _ = c * Dm L := by dsimp only [c]; ring

/-- `Comparison(p)` at weight `ρ` gives the vanishing of the difference
price at any weight `A ≤ ρ`. -/
theorem tendsto_nativeJetFamilyMassAt_sub_of_comparison
    {α I : Type*} {l : Filter α} {m : ℕ} (f : I → ℕ) (hf : ∀ i, Even (f i))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (T : α → ℝ) (κ ρ A R : ℝ) (hA : 0 ≤ A) (hAρ : A ≤ ρ)
    (U : α → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (P : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hCmp : Tendsto (fun L => nativeJetFamilyMassAt f (T L) κ ρ R R dirs (U L - P)) l (𝓝 0)) :
    Tendsto (fun L => nativeJetFamilyMassAt f (T L) κ A R R dirs (U L - P)) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCmp
    (fun _ => bot_le) fun L => ?_
  unfold nativeJetFamilyMassAt
  split
  · rename_i h
    have : Fact (0 < R * T L) := ⟨h⟩
    have hRes := nativePosition_scaledInputFamilyMass_le_of_degreeReserve f hf dirs (T L) κ R A ρ
      hA (1 : ℂ) (by simpa using hAρ) (U L - P)
    simp only [one_pow, one_smul] at hRes
    exact hRes
  · exact le_rfl

/-- The torus price of a fixed plane family at weight `A ≤ ρ` is at most its
plane mass at `ρ`, uniformly in the period. -/
theorem nativeJetFamilyMassAt_le_planeMass_of_le
    {I : Type*} {m : ℕ} (f : I → ℕ) (hf : ∀ i, Even (f i))
    (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin m))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (T κ ρ A R : ℝ) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hAρ : A ≤ ρ) (P : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetFamilyMassAt f T κ A R R dirs P ≤ nativeJetPlaneFamilyMass f κ ρ R R dirs P := by
  refine le_trans ?_ (nativeJetFamilyMassAt_le_plane f hSlots T κ ρ R R hκ dirs P)
  unfold nativeJetFamilyMassAt
  split
  · rename_i h
    have : Fact (0 < R * T) := ⟨h⟩
    have hRes := nativePosition_scaledInputFamilyMass_le_of_degreeReserve f hf dirs T κ R A ρ
      hA (1 : ℂ) (by simpa using hAρ) P
    simp only [one_pow, one_smul] at hRes
    exact hRes
  · exact le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
