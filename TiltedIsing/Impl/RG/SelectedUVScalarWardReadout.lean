-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardRestoredReadout
import TiltedIsing.Impl.RG.SelectedUVHigherScalarTesting
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePhysicalRow
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- At positive source degree, the scalar Ward order is the restored signed
coefficient tested on the periodized profiles. The empty exterior word
leaves one scalar term and the factor (m!) for the labelled derivative. -/
theorem packet9UV_finiteWardScalarOrder_eq_restoredPairing
    (D : AdaptedInfraredCutoffData) (g : ℝ) (L : ℝ) (hL : 0 < L) (j₀ : ℤ)
    (hs : 0 < packet7InitialRadius D / 2) (hj₀ : (2 : ℝ)^j₀ ≤ packet7InitialRadius D / 2)
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (htop : ∀ n, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+j₀+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius D / 2)*L) top M n)
    {m : ℕ} (hm : 0 < m) (ω : Fin m → ℤˣ) (S : Fin m → Finset (ℤ × ℤ))
    (a : Fin m → (ℤ × ℤ) → ℂ) (ha : ∀ i p, p ∉ S i → a i p = 0)
    (r : ℕ) :
    let s := packet7InitialRadius D / 2
    let P := packet7C3Parameters D
    let T := s * L
    let hT := mul_pos hs hL
    let v := nativeUVTorusPotential T s hT hs
    let J i := packet7C3WardSpatialProfile T (S i) (a i)
    let A i := (s : ℂ) * (L : ℂ)^2 /
      ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity D g (ω i))
    Continuous v → (∀ z, v (-z) = v z) →
    packet7C3WardUVOrder D g L ((M : ℤ)+j₀+1) r ω a ∅ =
      ((g / (P.discriminant : ℂ))^r * ∏ i, A i) * (m.factorial : ℂ) *
        ∫ᵛ y, (∏ i, J i (referenceUV_toSquareTorus T (y (.inr i))))
          ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M
            (fun i => decide (ω i = 1)) (Fin.elim0 : Fin 0 → Bool × Bool) (.inr ⟨0, hm⟩)] := by
  classical
  intro s P T hT v J A hv hev
  let c := packet7InitialRadius D
  let u : Finset (Fin (4*irDim c L)) := ∅
  let j : Fin u.card ⊕ Fin m := .inr ⟨0, hm⟩
  let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let χ (i : Fin m) := decide (ω i = 1)
  let : Nonempty (Fin (r+m)) := ⟨⟨0, by omega⟩⟩
  have hRead := packet7C3WardUVOrder_eq_restoredPairings (q := m) (r := r)
    D g L hL j₀ hs hj₀ top M hM htop ω S a ha u j hv hev
  change packet7C3WardUVOrder D g L ((M : ℤ)+j₀+1) r ω a ∅ =
    ((g / (P.discriminant : ℂ))^r * ∏ i, A i) * (m.factorial : ℂ) *
      ∑ β : Fin 0 → Bool × Bool, ∫ᵛ y, packet7C3WardRetainedTest c L T d u β J y
        ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M
          χ β (.inr ⟨0, hm⟩)] at hRead
  have hTest (γ : Fin 0 → Bool × Bool) (y : (Fin 0 ⊕ Fin m) → ℝ × ℝ) :
      packet7C3WardRetainedTest c L T d u γ J y =
        ∏ i, J i (referenceUV_toSquareTorus T (y (.inr i))) := by
    unfold packet7C3WardRetainedTest
    let w (i : Fin 0) := packet7C3RetainedPositionProbe c L T d (γ i) (y (.inl i))
    change (∏ i, J i (referenceUV_toSquareTorus T (y (.inr i)))) *
      (basis (irDim c L)).coord ∅ (ExteriorAlgebra.ιMulti ℂ 0 w) = _
    rw [ExteriorAlgebra.ιMulti_zero_apply, show (basis (irDim c L)).coord ∅ 1 = 1 from scalarPart_one,
      mul_one]
  rw [hRead]
  simp only [hTest, Fintype.sum_unique]
  let read (β : Fin 0 → Bool × Bool) :=
    ((g / (P.discriminant : ℂ))^r * ∏ i, A i) * (m.factorial : ℂ) *
      ∫ᵛ y, (∏ i, J i (referenceUV_toSquareTorus T (y (.inr i))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M
          χ β (.inr ⟨0, hm⟩)]
  change read _ = read _
  exact congrArg read (Subsingleton.elim _ _)

private def chiralityEquiv : ℤˣ ≃ Bool where
  toFun ω := decide (ω = 1)
  invFun χ := if χ then 1 else -1
  left_inv ω := by rcases Int.units_eq_one_or ω with rfl | rfl <;> decide
  right_inv χ := by cases χ <;> decide

/-- The full signed finite-period Ward UV group, summed over the labelled
chiralities and coupling orders, has the one-integrated-source bound.
All source calibration factors are on the same selected native chart. -/
theorem packet9UV_finiteWardScalarGroups_scaled_le_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hPos : K ⊆ Set.Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ γ > (0 : ℝ), ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      let s := packet7InitialRadius D / 2
      let P := packet7C3Parameters D
      ∀ (g : ℝ), ‖(g : ℂ) / (P.discriminant : ℂ)‖ ≤ γ →
        ∀ (q : ℕ) (A : ℝ), 0 ≤ A → ∃ C ≥ (0 : ℝ),
          ∀ (L : ℝ) (hL : 0 < L), ∀ [Fact (0 < s*L)], 1 ≤ s*L →
          ∀ (j₀ : ℤ), (2 : ℝ)^j₀ ≤ s →
          ∀ (top : NativeUVC3TopDilation) (M : ℕ), 1 ≤ M →
          (∀ n, P.uvCutoff L ((M : ℤ)+j₀+1) n = nativeUVC3TopCutoff (s*L) top M n) →
          ∀ (k : ℝ), 0 < k →
          ∀ (S : Fin (q+3) → ℤˣ → Finset (ℤ × ℤ))
            (a : Fin (q+3) → ℤˣ → (ℤ × ℤ) → ℂ),
            (∀ i ω z, z ∉ S i ω → a i ω z = 0) →
            let J i ω := packet7C3WardSpatialProfile (s*L) (S i ω) (a i ω)
            (∀ ω, (∫⁻ x, ‖J 0 ω x‖ₑ ∂volume) ≤ ENNReal.ofReal (A*k)) →
            (∀ i ω x, ‖J i ω x‖ ≤ A/k) →
            let H r := ∑ ω : Fin (q+3) → ℤˣ,
              packet7C3WardUVOrder D g L ((M : ℤ)+j₀+1) r ω (fun i => a i (ω i)) ∅
            Summable (fun r => ‖H r‖) ∧ ‖∑' r, H r‖ ≤ C * k ^ (2 - ((q+3 : ℕ) : ℝ)) := by
  classical
  obtain ⟨γ, hγ, hTest⟩ := packet9UV_higherScalarGroups_scaled_le K hK hPos ε hε hsmall
  refine ⟨γ, hγ, ?_⟩
  intro D hDK s P
  have hs : 0 < s := hPos hDK
  intro g hg q A hA
  let Q (ω : ℤˣ) := ((s : ℂ) * (P.sqrtDisc : ℂ) * packet7C3WardInitialDensity D g ω)⁻¹
  let D₀ := max ‖Q 1‖ ‖Q (-1)‖
  have hD₀ : 0 ≤ D₀ := le_trans (norm_nonneg _) (le_max_left _ _)
  have hQ (ω : ℤˣ) : ‖Q ω‖ ≤ D₀ := by
    rcases Int.units_eq_one_or ω with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  obtain ⟨C, hC, hTest⟩ := hTest q (D₀*A) (mul_nonneg hD₀ hA)
  refine ⟨(Nat.factorial (q+3) : ℝ) * C, by positivity, ?_⟩
  intro L hL _ hSide j₀ hj₀ top M hM htop k hk S a ha J hAnchor hSup H
  let T := s*L
  let hT : 0 < T := mul_pos hs hL
  let v := nativeUVTorusPotential T s hT hs
  let J' i (χ : Bool) (x : ReferenceUVSquareTorus T) :=
    Q (chiralityEquiv.symm χ) * J i (chiralityEquiv.symm χ) x
  have hJ i ω : Continuous (J i ω) := packet7C3WardSpatialProfile_continuous T _ _
  have hJ' i χ : Measurable (J' i χ) := ((hJ i _).const_mul _).measurable
  have hJ'₀ χ : (∫⁻ x, ‖J' 0 χ x‖ₑ ∂volume) ≤ ENNReal.ofReal (D₀*A*k) := by
    simp only [J', enorm_mul]
    rw [lintegral_const_mul' _ _ (by finiteness), mul_assoc D₀, ENNReal.ofReal_mul hD₀]
    refine mul_le_mul' ?_ (hAnchor _)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hQ _)
  have hJ'sup i χ x : ‖J' i χ x‖ ≤ D₀*A/k := by
    change ‖Q (chiralityEquiv.symm χ) * J i (chiralityEquiv.symm χ) x‖ ≤ _
    rw [norm_mul, mul_div_assoc]
    exact mul_le_mul (hQ _) (hSup _ _ _) (norm_nonneg _) hD₀
  let U (r : ℕ) := (g / (P.discriminant : ℂ)) ^ r * ∑ χ : Fin (q+3) → Bool,
    ∫ᵛ y, (∏ i, J' i (χ i) (referenceUV_toSquareTorus T (y (.inr i))))
      ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M
        χ (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 0)]
  obtain ⟨hSumm, hBound⟩ := hTest s hDK T hT hSide top M _ hg k hk J'
    hJ' hJ'₀ hJ'sup
  obtain ⟨_, _, _, _, _, _, hPot⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv := (hPot T hT hSide).continuous
  have hev := (hPot T hT hSide).even
  have hEq (r : ℕ) : H r = (Nat.factorial (q+3) : ℂ) * U r := by
    unfold H U
    simp only [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.piCongrRight (fun _ => chiralityEquiv)) _ _ fun ω => ?_
    have h := packet9UV_finiteWardScalarOrder_eq_restoredPairing D g L hL j₀ hs hj₀ top M hM htop
      (by omega : 0 < q+3) ω (fun i => S i (ω i)) (fun i => a i (ω i))
      (fun i z => ha i (ω i) z) r hv hev
    rw [h]
    have hCal (i : Fin (q+3)) : (s : ℂ) * (L : ℂ)^2 /
        ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity D g (ω i)) = Q (ω i) := by
      unfold Q T
      push_cast
      rw [mul_pow]
      by_cases h : packet7C3WardInitialDensity D g (ω i) = 0
      · simp only [h, mul_zero, div_zero, inv_zero]
      field_simp [h, Complex.ofReal_ne_zero.mpr hs.ne', Complex.ofReal_ne_zero.mpr hL.ne',
        Complex.ofReal_ne_zero.mpr P.sqrtDisc_pos.ne']
    let μ := nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M
      (fun i => chiralityEquiv (ω i)) (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 0)
    let : IsFiniteMeasure μ.variation := by
      letI : Nonempty (Fin (r+(q+3))) := ⟨⟨0, by omega⟩⟩
      exact topFullCoefficient_finiteVariation T hT v hv top 0 M _ _ _
    let F (y : (Fin 0 ⊕ Fin (q+3)) → ℝ × ℝ) :=
      ∏ i, J i (ω i) (referenceUV_toSquareTorus T (y (.inr i)))
    change ((g / (P.discriminant : ℂ)) ^ r *
        ∏ i, (s : ℂ) * (L : ℂ)^2 /
          ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity D g (ω i))) *
        (Nat.factorial (q+3) : ℂ) *
        (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = _
    simp_rw [hCal]
    simp only [Equiv.piCongrRight_apply, Pi.map_apply, J', Equiv.symm_apply_apply,
      Finset.prod_mul_distrib]
    have hFinite : μ.Integrable F := by
      have hmeas : Measurable F := Finset.measurable_prod _ (fun i _ =>
        (hJ i _).measurable.comp ((referenceUV_toSquareTorus_measurable T).comp (measurable_pi_apply _)))
      refine Integrable.of_bound hmeas.aestronglyMeasurable ((A/k)^(q+3))
        (Filter.Eventually.of_forall fun y => ?_)
      dsimp only [F]
      rw [norm_prod]
      calc
        _ ≤ ∏ _ : Fin (q+3), (A/k) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hSup i _ _)
        _ = _ := by simp [div_pow]
    have hScale := referenceUV_pair_const_mul μ F hFinite (∏ i, Q (ω i))
    change _ = (Nat.factorial (q+3) : ℂ) * ((g / (P.discriminant : ℂ)) ^ r *
      ∫ᵛ y, (∏ i, Q (ω i)) * F y ∂[ContinuousLinearMap.mul ℝ ℂ; μ])
    rw [hScale]
    ring
  simp_rw [hEq, norm_mul, Complex.norm_natCast]
  refine ⟨hSumm.mul_left _, ?_⟩
  rw [tsum_mul_left, norm_mul, Complex.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left hBound (by positivity)

/-- The fixed-chart Ward bound follows by taking a singleton compact set. -/
theorem packet9UV_finiteWardScalarGroups_scaled_le
    (D : AdaptedInfraredCutoffData) (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    let s := packet7InitialRadius D / 2
    let P := packet7C3Parameters D
    ∃ γ > (0 : ℝ), ∀ (g : ℝ), ‖(g : ℂ) / (P.discriminant : ℂ)‖ ≤ γ →
      ∀ (q : ℕ) (A : ℝ), 0 ≤ A → ∃ C ≥ (0 : ℝ),
        ∀ (L : ℝ) (hL : 0 < L), ∀ [Fact (0 < s*L)], 1 ≤ s*L →
        ∀ (j₀ : ℤ), (2 : ℝ)^j₀ ≤ s →
        ∀ (top : NativeUVC3TopDilation) (M : ℕ), 1 ≤ M →
        (∀ n, P.uvCutoff L ((M : ℤ)+j₀+1) n = nativeUVC3TopCutoff (s*L) top M n) →
        ∀ (k : ℝ), 0 < k →
        ∀ (S : Fin (q+3) → ℤˣ → Finset (ℤ × ℤ))
          (a : Fin (q+3) → ℤˣ → (ℤ × ℤ) → ℂ),
          (∀ i ω z, z ∉ S i ω → a i ω z = 0) →
          let J i ω := packet7C3WardSpatialProfile (s*L) (S i ω) (a i ω)
          (∀ ω, (∫⁻ x, ‖J 0 ω x‖ₑ ∂volume) ≤ ENNReal.ofReal (A*k)) →
          (∀ i ω x, ‖J i ω x‖ ≤ A/k) →
          let H r := ∑ ω : Fin (q+3) → ℤˣ,
            packet7C3WardUVOrder D g L ((M : ℤ)+j₀+1) r ω (fun i => a i (ω i)) ∅
          Summable (fun r => ‖H r‖) ∧ ‖∑' r, H r‖ ≤ C * k ^ (2 - ((q+3 : ℕ) : ℝ)) := by
  intro s P
  have hs : 0 < s := packet7C3PositionScale_pos D
  have hpos : ({s} : Set ℝ) ⊆ Set.Ioi 0 :=
    fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ hs
  obtain ⟨γ, hγ, H⟩ := packet9UV_finiteWardScalarGroups_scaled_le_on_compact
    {s} isCompact_singleton hpos ε hε hsmall
  exact ⟨γ, hγ, H D (Set.mem_singleton s)⟩

end TiltedIsing.Impl.RG.Weak51
