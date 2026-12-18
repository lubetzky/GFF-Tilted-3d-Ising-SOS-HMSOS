-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardPolarizedChain
public import TiltedIsing.Impl.RG.ReferenceLatticeWardExplicitChain
public import TiltedIsing.Impl.RG.ReferenceLatticeWardPressure
public import TiltedIsing.Impl.RG.ReferenceLatticeWardZeroTransfer
import TiltedIsing.Impl.RG.SharpTwoEdgeChainLimit
import TiltedIsing.Impl.RG.ReferenceLatticeMixedBubbleDifference
import TiltedIsing.Impl.RG.ReferenceLatticeWardPhysicalShift
import Mathlib.Tactic

/-! # The ultraviolet limit of the mixed transfer at nonzero momentum -/

public section

open Classical Filter Topology PowerSeries

namespace TiltedIsing.Impl.RG

/-- The transfer-summed non-paired terms vanish and the paired terms converge to
the explicit free-bubble chain at every nonzero external transfer. -/
theorem referenceLatticeTorusPolarizedCoefficient_twoSource_tendsto_chain
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (hbubble : ∀ N ω p,
      ‖referenceLatticeTorusBubble profile B hB N ω p‖ ≤ C₀) (vHat : (ℤ × ℤ) → ℂ)
    (hvSum : Summable (fun x => ‖vHat x‖)) (r : ℕ) (a b : Bool)
    (k₀ k₁ : ℤ × ℤ) (hk₀ : k₀ ≠ 0) (hv : vHat (-k₀) = vHat k₀) :
    Tendsto (fun N => referenceLatticeCarrierPolarizedCoefficient (referenceLatticeDatum profile B hB N) vHat
          (fun i : Fin 2 => if i = 0 then {⟨a, k₀, 1⟩} else {⟨b, k₁, 1⟩}) r) atTop
        (𝓝 (if k₀ + k₁ = 0 then
          referenceDensityAlternatingChain
            (fun ω => -((referenceLatticeVolume B : ℂ)⁻¹ * referenceLatticeExplicitBubble B ω k₀))
            ((referenceLatticeVolume B : ℂ) * vHat k₀) r a b else 0)) := by
  obtain ⟨degree, hs, _, hN⟩ :=
    referenceLatticeTorusPolarizedCoefficient_twoSource_eq_chain_add_nonPaired
      profile B hB vHat r a b k₀ k₁ hv
  let e := Fintype.equivFin (Σ v, Fin (degree v))
  let owner : Fin (Fintype.card (Σ v, Fin (degree v))) → Fin 2 ⊕ₗ Fin r := fun i => (e.symm i).1
  let χe : Fin (Fintype.card (Σ v, Fin (degree v))) → Bool :=
    fun i => TwoSourceChainPorts.twoSourceChirality degree a b (e.symm i).1 (e.symm i).2
  let Pe (t : Fin r → ℤ × ℤ) : Fin (Fintype.card (Σ v, Fin (degree v))) → ℤ × ℤ :=
    fun i => TwoSourceChainPorts.twoSourceTransfer degree k₀ k₁ t (e.symm i).1 (e.symm i).2
  -- the non-paired remainder vanishes
  have hz (t : Fin r → ℤ × ℤ) (i : Fin (Fintype.card (Σ v, Fin (degree v)))) :
      twoSourceZeroMark k₀ k₁ t (owner i) = decide (Pe t i = 0) := by
    change twoSourceZeroMark k₀ k₁ t (e.symm i).1 =
      decide (TwoSourceChainPorts.twoSourceTransfer degree k₀ k₁ t (e.symm i).1 (e.symm i).2 = 0)
    obtain ⟨v, k⟩ := e.symm i
    change Fin 2 ⊕ Fin r at v
    cases v with
    | inl x => rfl
    | inr j =>
      change decide (t j = 0) = decide ((if k.val = 0 then t j else -t j) = 0)
      split_ifs <;> simp
  let s₀ := e (TwoSourceChainPorts.encSrc degree hs 0)
  have hs₀ (t : Fin r → ℤ × ℤ) : Pe t s₀ ≠ 0 := by
    change TwoSourceChainPorts.twoSourceTransfer degree k₀ k₁ t
      (e.symm (e (TwoSourceChainPorts.encSrc degree hs 0))).1
      (e.symm (e (TwoSourceChainPorts.encSrc degree hs 0))).2 ≠ 0
    rw [Equiv.symm_apply_apply]
    exact hk₀
  have hvL : Summable (fun x => ‖(referenceLatticeVolume B : ℂ) * vHat x‖) := by
    simpa only [norm_mul] using hvSum.mul_left ‖(referenceLatticeVolume B : ℂ)‖
  have hrem := referenceLatticeTorusNonPairedWickTransferSum_tendsto_zero profile B hB C₀ hC₀ hbubble owner χe Pe
    (twoSourceZeroMark k₀ k₁) hz s₀ hs₀ (fun x => (referenceLatticeVolume B : ℂ) * vHat x) hvL
    (fun N t => decide (∀ j, t j ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum profile B hB N)))
  have hremEq (N : ℕ) :
      (∑ t : Fin r → {p // p ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum profile B hB N)},
          (∏ j, (referenceLatticeVolume B : ℂ) * vHat (t j).val) *
            referenceLatticeTorusNonPairedWickWeight profile B hB N owner χe (Pe (fun j => (t j).val))) =
        ∑' t : Fin r → ℤ × ℤ, (∏ j, (referenceLatticeVolume B : ℂ) * vHat (t j)) *
          (if decide (∀ j, t j ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum profile B hB N)) then
            referenceLatticeTorusNonPairedWickWeight profile B hB N owner χe (Pe t) else 0) := by
    rw [referenceDensity_sum_subtypePi_eq_tsum (referenceLatticeCarrierDifferenceSet (referenceLatticeDatum profile B hB N))
      (fun t => (∏ j, (referenceLatticeVolume B : ℂ) * vHat (t j)) *
        referenceLatticeTorusNonPairedWickWeight profile B hB N owner χe (Pe t))]
    apply tsum_congr
    intro t
    by_cases h : ∀ j, t j ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum profile B hB N)
    · simp [h]
    · simp [h]
  -- the paired chain converges
  have hchain : Tendsto (fun N => if k₀ + k₁ = 0 then
      referenceDensityAlternatingChain
        (fun ω => -((referenceLatticeVolume B : ℂ)⁻¹ * referenceLatticeTorusBubble profile B hB N ω k₀))
        ((referenceLatticeVolume B : ℂ) * vHat k₀) r a b else 0) atTop
      (𝓝 (if k₀ + k₁ = 0 then
        referenceDensityAlternatingChain
          (fun ω => -((referenceLatticeVolume B : ℂ)⁻¹ * referenceLatticeExplicitBubble B ω k₀))
          ((referenceLatticeVolume B : ℂ) * vHat k₀) r a b else 0)) := by
    split_ifs
    · exact referenceDensityAlternatingChain_tendsto _ _ _ (fun ω =>
        ((referenceLatticeTorusBubble_tendsto_explicit profile B hB ω k₀ hk₀).const_mul _).neg) r a b
    · exact tendsto_const_nhds
  have hlim := hchain.add (hrem.const_mul ((r.factorial : ℂ)⁻¹))
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr (fun N => ?_)
  rw [hN N, referenceDensityPairedOccurrenceFamily_wickSign, one_mul]
  congr 1
  apply congrArg (((r.factorial : ℂ)⁻¹) * ·)
  exact (hremEq N).symm

/-- A coefficient of the explicit physical Ward chain at the periodic momentum of
the first mark. The bubble scale includes both wavefunction and discriminant. -/
@[expose] noncomputable def referenceLatticeWardExplicitChain
    (P : GMT20WardTorusParameters) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (k : ℤ × ℤ) (ω : Bool) (r : ℕ) : ℂ :=
  let lam : ℂ := ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹
  referenceDensityAlternatingChain (fun a => -lam ^ 2 * referenceLatticeExplicitBubble B a (-k))
    ((P.wavefunction.val : ℂ) ^ 2 * P.adaptedPotentialFourier
      (referenceLatticePeriodicMomentum B (-k))) r (!ω) ω

/-- Statement (At fixed admissible periods and every nonzero transfer and chirality, each physical
Ward coefficient converges to its explicit free-bubble chain. The transfer is the
integer label on the actual carrier and the limit uses its physical momentum.
This helper takes the full-bubble bound as an input and the compact-shape version
supplies it via `referenceLattice_compact_torusBubble_uniformBound`. -/
theorem referenceLatticeWardTransferCoefficient_tendsto_explicitChain_of_bubbleBound_of_gaussianWidth
    (P : GMT20WardTorusParameters) {w : ℝ} (hP : ReferenceLatticeWardHasGaussianWidth P w) (hw : 0 < w)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hbubble : ∀ N ω p, ‖referenceLatticeTorusBubble χ B hB N ω p‖ ≤ C₀)
    (k : ℤ × ℤ) (hk : k ≠ 0) (ω : Bool) (r : ℕ) :
    Tendsto (fun N => referenceLatticeWardTransferCoefficient P χ B hB N k ω r)
      atTop (𝓝 (referenceLatticeWardExplicitChain P B k ω r)) := by
  let v := fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
  let V : ℂ := referenceLatticeVolume B
  let lam : ℂ := ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹
  have hvSum : Summable (fun p => ‖v p‖) := hP.summable hw B hB
  have hv (p : ℤ × ℤ) : v (-p) = v p := by
    dsimp only [v]
    rw [referenceLatticeWardPeriodicMomentum_neg, hP.even]
  have ht := referenceLatticeTorusPolarizedCoefficient_twoSource_tendsto_chain
    χ B hB C₀ hC₀ hbubble v hvSum r (!ω) ω (-k) k (neg_ne_zero.mpr hk) (hv (-k))
  simp only [neg_add_cancel, ite_true] at ht
  let A := fun a => -referenceLatticeExplicitBubble B a (-k)
  have hV : V ≠ 0 := Complex.ofReal_ne_zero.mpr (referenceLatticeVolume_pos B hB).ne'
  have hnorm :
      (V * (lam ^ 2 * (lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2) ^ r)) *
        referenceDensityAlternatingChain (fun a => -(V⁻¹ * referenceLatticeExplicitBubble B a (-k)))
          (V * v (-k)) r (!ω) ω = referenceLatticeWardExplicitChain P B k ω r := by
    change _ = referenceDensityAlternatingChain
      (fun a => -lam ^ 2 * referenceLatticeExplicitBubble B a (-k))
      ((P.wavefunction.val : ℂ) ^ 2 * v (-k)) r (!ω) ω
    have e₁ : (fun a => -(V⁻¹ * referenceLatticeExplicitBubble B a (-k))) =
        fun a => V⁻¹ * A a := by funext a; dsimp [A]; ring
    have e₂ : (fun a => -lam ^ 2 * referenceLatticeExplicitBubble B a (-k)) =
        fun a => lam ^ 2 * A a := by funext a; dsimp [A]; ring
    rw [e₁, e₂, referenceDensityAlternatingChain_smul, referenceDensityAlternatingChain_smul]
    generalize lam ^ 2 = l
    simp only [pow_succ _ r, inv_pow, mul_pow]
    field_simp
    <;> ring
  have hvlim := ht.const_mul (V * (lam ^ 2 * (lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2) ^ r))
  rw [hnorm] at hvlim
  refine hvlim.congr (fun N => ?_)
  unfold referenceLatticeWardTransferCoefficient
  dsimp only
  rw [referenceLatticeCarrierWardConnectedSeries_coeff_of_volume P _ _ _ rfl]
  change V * (lam ^ 2 * (lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2) ^ r) * _ =
    V * ((lam ^ 2 * (lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2) ^ r) * _)
  simp only [mul_assoc, v]
  unfold referenceLatticeWardTransferSources
  rfl

/-- The nonzero-transfer limit at unit width. -/
theorem referenceLatticeWardTransferCoefficient_tendsto_explicitChain_of_bubbleBound
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hbubble : ∀ N ω p, ‖referenceLatticeTorusBubble χ B hB N ω p‖ ≤ C₀)
    (k : ℤ × ℤ) (hk : k ≠ 0) (ω : Bool) (r : ℕ) :
    Tendsto (fun N => referenceLatticeWardTransferCoefficient P χ B hB N k ω r)
      atTop (𝓝 (referenceLatticeWardExplicitChain P B k ω r)) := by
  exact referenceLatticeWardTransferCoefficient_tendsto_explicitChain_of_bubbleBound_of_gaussianWidth P (referenceLatticeWardHasGaussianWidth_one P hP)
    zero_lt_one χ B hB C₀ hC₀ hbubble k hk ω r

/-- On compact unit-area shapes the bubble bound supplies the fixed-period
nonzero-transfer coefficient limit for every area at least one. -/
theorem referenceLatticeWardTransferCoefficient_tendsto_explicitChain_of_gaussianWidth
    (P : GMT20WardTorusParameters) {w : ℝ} (hP : ReferenceLatticeWardHasGaussianWidth P w) (hw : 0 < w)
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K)
    (V : ℝ) (hV : 1 ≤ V) (hB : (Real.sqrt V • S).det ≠ 0)
    (k : ℤ × ℤ) (hk : k ≠ 0) (ω : Bool) (r : ℕ) :
    Tendsto (fun N => referenceLatticeWardTransferCoefficient P χ (Real.sqrt V • S) hB N k ω r)
      atTop (𝓝 (referenceLatticeWardExplicitChain P (Real.sqrt V • S) k ω r)) := by
  obtain ⟨C, hC, hbound⟩ := referenceLattice_compact_torusBubble_uniformBound χ K hK hdet hvol
  exact referenceLatticeWardTransferCoefficient_tendsto_explicitChain_of_bubbleBound_of_gaussianWidth P hP hw χ
    _ hB C hC (hbound S hS _ (Real.sqrt_pos.mpr (by linarith)) hB) k hk ω r

/-- The compact-shape nonzero-transfer limit at unit width. -/
theorem referenceLatticeWardTransferCoefficient_tendsto_explicitChain
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K)
    (V : ℝ) (hV : 1 ≤ V) (hB : (Real.sqrt V • S).det ≠ 0)
    (k : ℤ × ℤ) (hk : k ≠ 0) (ω : Bool) (r : ℕ) :
    Tendsto (fun N => referenceLatticeWardTransferCoefficient P χ (Real.sqrt V • S) hB N k ω r)
      atTop (𝓝 (referenceLatticeWardExplicitChain P (Real.sqrt V • S) k ω r)) := by
  exact referenceLatticeWardTransferCoefficient_tendsto_explicitChain_of_gaussianWidth P (referenceLatticeWardHasGaussianWidth_one P hP)
    zero_lt_one χ K hK hdet hvol S hS V hV hB k hk ω r

/-- The transfer at label zero is the compact-shape zero-transfer coefficient. -/
theorem referenceLatticeWardTransferCoefficient_zero
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (r : ℕ) :
    referenceLatticeWardTransferCoefficient P χ B hB N 0 ω r =
      referenceLatticeWardZeroTransferCoefficient P χ B hB N ω r := by
  unfold referenceLatticeWardTransferCoefficient referenceLatticeWardZeroTransferCoefficient
  have hJ : referenceLatticeWardTransferSources 0 ω = referenceLatticeZeroTransferSources ω := by
    funext i
    simp [referenceLatticeWardTransferSources, referenceLatticeZeroTransferSources]
  rw [hJ]

/-- The alternating chain has one more bubble than interaction vertices. -/
private theorem referenceLatticeAlternatingChain_norm_le (A : Bool → ℂ) (v : ℂ)
    (β : ℝ) (hβ : 0 ≤ β) (hA : ∀ a, ‖A a‖ ≤ β) (r : ℕ) (a b : Bool) :
    ‖referenceDensityAlternatingChain A v r a b‖ ≤ β ^ (r + 1) * ‖v‖ ^ r := by
  induction r generalizing a with
  | zero =>
    simp only [referenceDensityAlternatingChain, zero_add, pow_one, pow_zero, mul_one]
    split_ifs
    · exact hA a
    · simpa using hβ
  | succ r ih =>
    simp only [referenceDensityAlternatingChain, norm_mul]
    calc
      _ ≤ β * ‖v‖ * (β ^ (r + 1) * ‖v‖ ^ r) := by
        gcongr
        · exact hA a
        · exact ih (!a)
      _ = _ := by ring

/-- The explicit physical chains admit geometric bounds independent of the shape,
area, and nonzero transfer. -/
theorem referenceLatticeWardExplicitChain_uniformBound_of_gaussianWidth
    (P : GMT20WardTorusParameters) {w : ℝ} (hP : ReferenceLatticeWardHasGaussianWidth P w) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (B : Matrix (Fin 2) (Fin 2) ℝ) (_ : B.det ≠ 0) (k : ℤ × ℤ), k ≠ 0 →
        ∀ ω r, ‖referenceLatticeWardExplicitChain P B k ω r‖ ≤ C * c ^ r := by
  let lam : ℂ := ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹
  let β := max 1 (‖lam ^ 2‖ * (4 * Real.pi)⁻¹)
  let Z := max 1 (P.wavefunction.val ^ 2)
  have hβ : 0 < β := zero_lt_one.trans_le (le_max_left _ _)
  have hZ : 0 < Z := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨β, β * Z, hβ, mul_pos hβ hZ, fun B hB k hk ω r => ?_⟩
  let v := (P.wavefunction.val : ℂ) ^ 2 * P.adaptedPotentialFourier
    (referenceLatticePeriodicMomentum B (-k))
  have hv : ‖v‖ ≤ Z := by
    dsimp only [v]
    rw [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos P.wavefunction.property]
    exact (mul_le_of_le_one_right (sq_nonneg _) (hP.norm_le_one _)).trans (le_max_right _ _)
  have hA (a : Bool) : ‖-lam ^ 2 * referenceLatticeExplicitBubble B a (-k)‖ ≤ β := by
    rw [norm_mul, norm_neg, norm_referenceLatticeExplicitBubble B hB _ (neg_ne_zero.mpr hk)]
    exact le_max_right _ _
  unfold referenceLatticeWardExplicitChain
  dsimp only
  calc
    _ ≤ β ^ (r + 1) * ‖v‖ ^ r :=
      referenceLatticeAlternatingChain_norm_le _ v β hβ.le hA r (!ω) ω
    _ ≤ β ^ (r + 1) * Z ^ r := by gcongr
    _ = _ := by rw [pow_succ, mul_pow]; ring

/-- The geometric chain bound at unit width. -/
theorem referenceLatticeWardExplicitChain_uniformBound
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (B : Matrix (Fin 2) (Fin 2) ℝ) (_ : B.det ≠ 0) (k : ℤ × ℤ), k ≠ 0 →
        ∀ ω r, ‖referenceLatticeWardExplicitChain P B k ω r‖ ≤ C * c ^ r := by
  exact referenceLatticeWardExplicitChain_uniformBound_of_gaussianWidth P (referenceLatticeWardHasGaussianWidth_one P hP)

end TiltedIsing.Impl.RG
