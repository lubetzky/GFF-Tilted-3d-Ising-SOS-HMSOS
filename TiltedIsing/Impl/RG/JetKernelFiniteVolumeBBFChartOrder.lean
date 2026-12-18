-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSiteReadout
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOrderReadout
import Mathlib.Tactic

/-! # The finite shell logarithm of the quotient jet-row polynomial -/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Index of the site words of the finite Fourier polynomial, including
the choice of origin for each relative row. -/
abbrev FiniteVolumeBBFSiteWordIndex (Γ : AddSubgroup (ℤ × ℤ)) (d : ℕ) :=
  Σ k : Fin (2 * d), (Fin (k.val + 2) → Fin 4) × (Fin (k.val + 2) → JetMultiIndex) ×
    (Fin (k.val + 1) → Q[Γ]) × Q[Γ]

/-- The original quotient word in an even sector. Odd degrees have zero
input coefficient by balance, so use the empty word there. -/
noncomputable def finiteVolumeBBFSiteWord
    {Γ : AddSubgroup (ℤ × ℤ)} {d : ℕ} (i : FiniteVolumeBBFSiteWordIndex Γ d) :
    List (JetLeg × Q[Γ]) :=
  if Even (i.1.val + 2) then
    List.ofFn fun j : Fin (i.1.val + 2) =>
      ((i.2.1 j, i.2.2.1 j), (Fin.cons 0 i.2.2.2.1 : Fin (i.1.val + 2) → Q[Γ]) j + i.2.2.2.2)
  else []

/-- The original coefficient, including the factor that undoes the
sum over all origins. -/
noncomputable def finiteVolumeBBFSiteWordCoefficient
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (K : FiniteVolumeJetRows Γ)
    (weight : ℕ → ℂ) {d : ℕ} (i : FiniteVolumeBBFSiteWordIndex Γ d) : ℂ :=
  weight i.1.val / (Fintype.card Q[Γ] : ℂ) *
    (K i.1.val (fun j => (i.2.1 j, i.2.2.1 j)) i.2.2.2.1 *
      ∏ j, finiteVolumeBBFLegGauge Γ τ (i.2.1 j.succ) (i.2.2.2.1 j))

/-- The physical flavour and derivative label in either colour space. -/
def finiteVolumeBBFSiteLeg (Γ : AddSubgroup (ℤ × ℤ)) (l : JetLeg × Q[Γ]) :
    FiniteVolumeBBFGridLeg Γ :=
  (infraredLabelFlavor l.1.1, l.1.2, l.2)

/-- Fourier basis table, with the inverse-volume factor included in the
black transform. -/
noncomputable def finiteVolumeBBFGridField
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (α : Fin 4) (χ : AddChar Q[Γ] ℂ) :
    GeneratorSpace d :=
  let i := grid.symm (infraredLabelFlavor α, χ)
  if α.val % 2 = 0 then (Fintype.card Q[Γ] : ℂ)⁻¹ • blackVector i else whiteVector i

/-- The finite site-field table is the actual Fourier substitution. -/
theorem finiteVolumeBBFSiteField_eq_fourierGenerator
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d n : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (l : JetLeg × Q[Γ]) :
    let B i j := finiteVolumeBBFGridBlack Γ τ (site i) (grid j)
    let W i j := finiteVolumeBBFGridWhite Γ τ (site i) (grid j)
    let i := site.symm (finiteVolumeBBFSiteLeg Γ l)
    firstStepGaussianLinearGeneratorMap B W
        (if l.1.1.val % 2 = 0 then blackVector i else whiteVector i) =
      finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) l.1.1 l.1.2 l.2 := by
  intro B W i
  let w := infraredLabelFlavor l.1.1
  have hw : infraredLabelFlavor l.1.1 = w := rfl
  by_cases h : l.1.1.val % 2 = 0
  · have ha : jetBlackLabel w = l.1.1 := by
      apply Fin.ext
      change 2 * (l.1.1.val / 2) = l.1.1.val
      omega
    rw [ite_eq_left h, firstStepGaussianLinearGeneratorMap_black,
      ← grid.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single w]
    · unfold finiteVolumeBBFSiteField
      apply Finset.sum_congr rfl
      intro χ _
      simp only [B, i, site.apply_symm_apply, finiteVolumeBBFSiteLeg, grid.apply_symm_apply,
        finiteVolumeBBFGridBlack, finiteVolumeBBFGridField, finiteVolumeBBFCharge, hw, h,
        ite_true, ← mul_smul]
      change _ = ((jetLegMultiplier l.1.1 l.1.2
        (finiteVolumeBBFGridMomentum Γ τ (w, χ)) * χ l.2) *
        (Fintype.card Q[Γ] : ℂ)⁻¹) • blackVector (grid.symm (w, χ))
      simp only [ha]
      congr 1
      ring
    · intro u _ hu
      apply Finset.sum_eq_zero
      intro χ _
      simp [B, i, finiteVolumeBBFSiteLeg, finiteVolumeBBFGridBlack, hw, Ne.symm hu]
    · simp
  · have ha : jetWhiteLabel w = l.1.1 := by
      apply Fin.ext
      change 2 * (l.1.1.val / 2) + 1 = l.1.1.val
      omega
    rw [ite_eq_right h, firstStepGaussianLinearGeneratorMap_white,
      ← grid.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single w]
    · unfold finiteVolumeBBFSiteField
      apply Finset.sum_congr rfl
      intro χ _
      simp only [W, i, site.apply_symm_apply, finiteVolumeBBFSiteLeg, grid.apply_symm_apply,
        finiteVolumeBBFGridWhite, finiteVolumeBBFGridField, finiteVolumeBBFCharge, hw, h,
        ite_false, AddChar.inv_apply']
      change (jetLegMultiplier (jetWhiteLabel w) l.1.2
        (finiteVolumeBBFGridMomentum Γ τ (w, χ)) * (χ l.2)⁻¹) • whiteVector (grid.symm (w, χ)) = _
      rw [ha]
    · intro u _ hu
      apply Finset.sum_eq_zero
      intro χ _
      simp [W, i, finiteVolumeBBFSiteLeg, finiteVolumeBBFGridWhite, hw, Ne.symm hu]
    · simp

/-- Exact fixed-order logarithm of the incoming weighted quotient
chart's finite Fourier polynomial. The surviving field map includes
the slow cutoff and any prescribed rescaling. The BBF sum uses the
actual quotient word coefficients and shell pairings. -/
theorem finiteVolumeBBFOrderPolynomial_eq_chartLogCoefficient
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) {d n e : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e)
    (weight : ℕ → ℂ) (K : FiniteVolumeJetRows Γ)
    (hK : ∀ k (α : Fin (k + 2) → Fin 4), ¬ InfraredBalancedLabels α →
      ∀ (m : Fin (k + 2) → JetMultiIndex) x, K k (fun i => (α i, m i)) x = 0)
    (r : ℕ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let B i j := finiteVolumeBBFGridBlack Γ τ (site i) (grid j)
    let W i j := finiteVolumeBBFGridWhite Γ τ (site i) (grid j)
    let M := firstStepGaussianLinearGeneratorMap B W
    let C := Matrix.diagonal (fun j => g (grid j).1 (finiteVolumeBBFGridMomentum Γ τ (grid j)))
    let ξ := fun l => site.symm (finiteVolumeBBFSiteLeg Γ l)
    let isBlack := fun (l : JetLeg × Q[Γ]) => decide (l.1.1.val % 2 = 0)
    let v := fun l => if isBlack l then blackVector (ξ l) else whiteVector (ξ l)
    let V := finiteVolumeJetRowPolynomial Γ p (M := Fin 4 × AddChar Q[Γ] ℂ) Prod.fst
      (fun a => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a.1, a.2))
      (fun a => finiteVolumeBBFGridField Γ grid a.1 a.2) weight K
    finiteVolumeBBFOrderPolynomial
      (Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j))
      (finiteVolumeBBFSiteWord (d := d)) (finiteVolumeBBFSiteWordCoefficient Γ τ K weight)
      isBlack ξ ξ ((P.comp M) ∘ v) r =
    firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      ((externalCovarianceFunctional C).comp
        (ExteriorAlgebra.map (LinearMap.id.prod P)).toLinearMap) V) (r + 1) := by
  intro τ B W M C ξ isBlack v V
  let I := FiniteVolumeBBFSiteWordIndex Γ d
  let c := finiteVolumeBBFSiteWordCoefficient Γ τ K weight (d := d)
  let word := finiteVolumeBBFSiteWord (Γ := Γ) (d := d)
  let U : Algebra n := ∑ i : I, c i •
    ((word i).map (fun l => ExteriorAlgebra.ι ℂ (v l))).prod
  have hmap : ExteriorAlgebra.map M U = V := by
    rw [show V = _ from finiteVolumeJetRowPolynomial_eq_siteWords Γ p θ hθ
      (finiteVolumeBBFGridField Γ grid) weight K hK]
    have hv (l : JetLeg × Q[Γ]) : M (v l) =
        finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) l.1.1 l.1.2 l.2 := by
      simpa only [M, v, ξ, isBlack, decide_eq_true_eq] using
        finiteVolumeBBFSiteField_eq_fourierGenerator Γ τ grid site l
    simp only [U, map_sum, map_smul, map_list_prod, List.map_map, Function.comp_def,
      ExteriorAlgebra.map_apply_ι, hv]
    rw [Fintype.sum_sigma]
    refine Finset.sum_bij (fun k _ => k.val) (fun k _ => Finset.mem_range.mpr k.isLt)
      (fun k _ l _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) ?_
    intro k _
    simp only [Fintype.sum_prod_type, Finset.smul_sum, ← mul_smul]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro t _
    by_cases he : Even (k.val + 2)
    · simp only [word, finiteVolumeBBFSiteWord, he, ite_true, List.map_ofFn,
        Function.comp_def, c, finiteVolumeBBFSiteWordCoefficient, ExteriorAlgebra.ιMulti_apply]
      rfl
    · have hbal : ¬ InfraredBalancedLabels α := by
        intro hb
        obtain ⟨j, hj⟩ := infraredBalancedLabels_even α hb
        exact he ⟨j, by omega⟩
      have hz := hK k.val α hbal m x
      simp [c, finiteVolumeBBFSiteWordCoefficient, hz]
  have hτ (w z) : ‖τ w z‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) z * θ z‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have h := finiteVolumeBBFOrderPolynomial_eq_logCoefficient_of_gridWords Γ τ hτ
    g grid site (P.comp M) U word c isBlack ξ ξ
    (fun i => by
      dsimp [word, finiteVolumeBBFSiteWord]
      split_ifs with hi
      · simpa only [List.length_ofFn] using hi
      · simp)
    rfl r
  have hm : (LinearMap.id.prod P).comp M = M.prod (P.comp M) := by
    ext x <;> simp
  have hseries : firstSourceExternalMomentSeries
      ((externalCovarianceFunctional C).comp (ExteriorAlgebra.map (M.prod (P.comp M))).toLinearMap)
      U = firstSourceExternalMomentSeries
      ((externalCovarianceFunctional C).comp (ExteriorAlgebra.map (LinearMap.id.prod P)).toLinearMap)
      V := by
    ext j
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply]
    rw [← hm, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, map_pow, hmap]
  exact h.trans (congrArg (fun f => firstSourceOrdinaryLogCoefficient f (r + 1)) hseries)

/-- The exact periodized representative of a bulk endpoint
inherits its balanced support in every degree. -/
theorem JetKernel.periodizedRelativeRow_zero_of_not_balanced
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 4 → AddChar Γ ℂ)
    (k : ℕ) (α : Fin (k + 2) → Fin 4) (ha : ¬ InfraredBalancedLabels α)
    (m : Fin (k + 2) → JetMultiIndex) (x : Fin (k + 1) → Q[Γ]) :
    K.periodizedRelativeRow Γ (k + 1) (fun i => (α i, m i))
      (fun i => τ (α i.succ)) x = 0 := by
  have hk (z : Fin (k + 2) → ℤ × ℤ) :
      K.value (k + 2) (fun i => (α i, m i)) z = 0 :=
    K.support _ _ (fun h => ha h.2.2) z
  simp [JetKernel.periodizedRelativeRow, finiteVolumeRelativePeriodization, hk]

private theorem finiteVolumeJetRowPolynomial_coord_zero
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {M : Type*} [Fintype M] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (α : M → Fin 4) (q : M → ℝ × ℝ)
    (ψ : M → GeneratorSpace d) (weight : ℕ → ℂ) (K : FiniteVolumeJetRows Γ)
    (hK : ∀ k (α : Fin (k + 2) → Fin 4), ¬ InfraredBalancedLabels α →
      ∀ (m : Fin (k + 2) → JetMultiIndex) x, K k (fun i => (α i, m i)) x = 0)
    (U : Finset (Fin (2 * d))) (hU : ∀ k : ℕ, Even (k + 2) → k + 2 ≠ U.card) :
    (monomialBasis d).coord U (finiteVolumeJetRowPolynomial Γ p α q ψ weight K) = 0 := by
  simp only [finiteVolumeJetRowPolynomial, map_sum]
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro a _
  split_ifs
  · by_cases hbal : InfraredBalancedLabels (α ∘ a)
    · obtain ⟨j, hj⟩ := infraredBalancedLabels_even (α ∘ a) hbal
      have he : Even (k + 2) := ⟨j, by omega⟩
      have hmem := ExteriorAlgebra.ιMulti_range ℂ (M := GeneratorSpace d) (k + 2)
        ⟨ψ ∘ a, rfl⟩
      rw [map_smul]
      change _ • (monomialBasis d).repr (ExteriorAlgebra.ιMulti ℂ (k + 2) (ψ ∘ a)) U = _
      rw [monomialBasis_repr_eq_zero_of_mem_exteriorPower _ hmem U (hU k he), smul_zero]
    · have hzero : finiteVolumeJetRowSymbol Γ K k (α ∘ a) (q ∘ a) = 0 := by
        have hz (m : Fin (k + 2) → JetMultiIndex) (x : Fin (k + 1) → Q[Γ]) :
            K k (fun i => (α (a i), m i)) x = 0 := hK k (α ∘ a) hbal m x
        simp [finiteVolumeJetRowSymbol, hz]
      simp [hzero]
  · simp

/-- A balanced quotient row polynomial already has even parity and zero
vacuum. Its exponential is finite in the exterior algebra. -/
theorem finiteVolumeJetRowPolynomial_isNilpotent_of_balanced
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {M : Type*} [Fintype M] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (α : M → Fin 4) (q : M → ℝ × ℝ)
    (ψ : M → GeneratorSpace d) (weight : ℕ → ℂ) (K : FiniteVolumeJetRows Γ)
    (hK : ∀ k (α : Fin (k + 2) → Fin 4), ¬ InfraredBalancedLabels α →
      ∀ (m : Fin (k + 2) → JetMultiIndex) x, K k (fun i => (α i, m i)) x = 0) :
    IsNilpotent (finiteVolumeJetRowPolynomial Γ p α q ψ weight K) := by
  apply grassmannEven_zeroScalar_isNilpotent
  · intro U hU
    exact finiteVolumeJetRowPolynomial_coord_zero Γ p α q ψ weight K hK U
      (fun _ he hk => hU (hk ▸ he))
  · exact finiteVolumeJetRowPolynomial_coord_zero Γ p α q ψ weight K hK ∅ (by simp)

/-- The physical grid pairing on a black and a white label is the
unit pairing of the quotient datum after restoring the Gram and
derivative scales. -/
theorem finiteVolumeBBFGridPairing_eq_scaled_unit
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (s c : ℝ) (hs : 0 < s) (hc : 0 < c)
    (l r : JetLeg × Q[Γ]) (hl : l.1.1.val % 2 = 0) (hr : r.1.1.val % 2 = 1) :
    finiteVolumeBBFGridPairing Γ τ g (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ r) =
      ((c * s ^ (l.1.2.order + r.1.2.order) : ℝ) : ℂ) *
        finiteVolumeJetBBFUnitPairing Γ τ g s c l r := by
  unfold finiteVolumeBBFGridPairing finiteVolumeBBFSiteLeg finiteVolumeJetBBFUnitPairing
  dsimp only
  by_cases hw : infraredLabelFlavor l.1.1 = infraredLabelFlavor r.1.1
  · simp only [hl, hr, hw, true_and, ite_true]
    have hn : (((c * s ^ (l.1.2.order + r.1.2.order) : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero hc.ne' (pow_ne_zero _ hs.ne'))
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  · simp [hl, hr, hw]

/-- Equality of finite exterior polynomials does not control the
weighted chart norm. A coefficient above the finite degree cap
is invisible to every mode readout while retaining its full norm. -/
theorem finiteVolumeJetChart_readout_zero_of_nonzero_chart
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {M : Type*} [Fintype M] {d : ℕ}
    (κ ρ s : ℝ) (p : Fin 2 → ℝ × ℝ) (α : M → Fin 4) (q : M → ℝ × ℝ)
    (ψ : M → GeneratorSpace d) (weight : ℕ → ℂ) :
    ∃ u : FiniteVolumeJetChart Γ, ‖u‖ = 1 ∧
      finiteVolumeJetRowPolynomial Γ p α q ψ weight (finiteVolumeJetChartDecode Γ κ ρ s u) =
        0 := by
  let j : FiniteVolumeJetIndex Γ := ⟨2 * d, (fun _ => (0, JetMultiIndex.zero)), fun _ => 0⟩
  let u : FiniteVolumeJetChart Γ := lp.single 1 j (1 : ℂ)
  refine ⟨u, ?_, ?_⟩
  · rw [lp.norm_single (by norm_num : 0 < (1 : ENNReal)), norm_one]
  · unfold finiteVolumeJetRowPolynomial
    apply Finset.sum_eq_zero
    intro n hn
    have hdec (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :
        finiteVolumeJetChartDecode Γ κ ρ s u n a x = 0 := by
      have hdiff : (⟨n, a, x⟩ : FiniteVolumeJetIndex Γ) ≠ j := by
        intro he
        have hh := congrArg Sigma.fst he
        exact (Nat.ne_of_lt (Finset.mem_range.mp hn)) hh
      have hzero : u (⟨n, a, x⟩ : FiniteVolumeJetIndex Γ) = 0 := by
        change (Pi.single (M := fun _ : FiniteVolumeJetIndex Γ => ℂ) j (1 : ℂ))
          (⟨n, a, x⟩ : FiniteVolumeJetIndex Γ) = 0
        exact Pi.single_eq_of_ne hdiff _
      rw [finiteVolumeJetChartDecode, hzero, zero_div]
    have hsymbol (a : Fin (n + 2) → Fin 4) (v : Fin (n + 2) → ℝ × ℝ) :
        finiteVolumeJetRowSymbol Γ (finiteVolumeJetChartDecode Γ κ ρ s u) n a v = 0 := by
      simp [finiteVolumeJetRowSymbol, hdec]
    simp [hsymbol]

end TiltedIsing.Impl.RG
