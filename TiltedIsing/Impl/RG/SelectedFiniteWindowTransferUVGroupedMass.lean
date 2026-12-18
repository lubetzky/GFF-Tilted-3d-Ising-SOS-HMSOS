-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferUVGrouped
public import TiltedIsing.Impl.RG.SelectedUVFiniteSeedBudget
import TiltedIsing.Impl.RG.O4ReferenceMassFourierTransport

/-! # A native mass bound for the signed marked UV rows -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The weighted marked UV rows are paid for by the evaluated seed
slice at a reserved degree weight. The coupling power, outgoing field
units and ordered source calibrations enter only once. -/
theorem finiteWindowMarkedUV_orderMass_le_of_seedMass
    (w : Window) (g : ℝ) (top : NativeUVC3TopDilation) (N : ℕ)
    {f m : ℕ} (he : Even f) (hf : 0 < f) (B : Fin m → ℤˣ → ℂ)
    (κ ρ d : ℝ) (hρ : 0 ≤ ρ) (hd : 1 ≤ d) (K : ℝ≥0∞)
    (hz : ‖(1 + zAt w g 0)⁻¹‖ ≤ d) (r : ℕ) :
    let P := packet7C3Parameters w.D
    let s := packet7InitialRadius w.D / 2
    let T := s*w.L
    let hs : 0 < s := packet7InitialRadius_half_pos w.D
    let hT : 0 < T := mul_pos hs w.pos
    let : Fact (0 < T) := ⟨hT⟩
    let : Fact (0 < (1:ℝ)*T) := ⟨by simpa using hT⟩
    (∀ ω : Fin m → ℤˣ, ‖(m.factorial : ℂ) *
      (∏ i, ((s : ℂ) * P.sqrtDisc * packet9InitialDensity w.D g (ω i))⁻¹) *
      ∏ i, B i (ω i)‖ₑ ≤ K) →
    (∑ ω : Fin m → ℤˣ, ∑ β : Fin f → Bool × Bool,
      nativeJetMass T κ ρ 1 1 (fun _ => []) (finiteWindowMarkedUVRow w g top N hf B β r ω)) ≤
      K * (‖(g : ℂ) / P.discriminant‖ₑ ^ r *
        nativeUVC3TopSteinerInputMass T s hT hs top N 0 κ (ρ*d) r m f) := by
  classical
  intro P s T hs hT _ _ hCal
  let dₑ := ENNReal.ofReal d
  let u := (g : ℂ) / P.discriminant
  let pin : Fin f ⊕ Fin m := .inl ⟨0,hf⟩
  let U (χ : Fin m → Bool) (β : Fin f → Bool × Bool) :=
    nativeUVC3TopCoefficient T s hT hs top 0 N r χ β pin
  let sz (χ : Fin m → Bool) (β : Fin f → Bool × Bool) :=
    ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(U χ β).variation
  let cal (ω : Fin m → ℤˣ) :=
    (m.factorial : ℂ) * (∏ i, ((s : ℂ) * P.sqrtDisc * packet9InitialDensity w.D g (ω i))⁻¹) *
      ∏ i, B i (ω i)
  let χ := Equiv.piCongrRight (fun _ : Fin m => o4SpatialChirality)
  have hd₀ : 0 ≤ d := zero_le_one.trans hd
  have hDiv : ‖(1+zAt w g 0)⁻¹‖ₑ ^ (f/2) ≤ dₑ^f := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow hd₀, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      ((pow_le_pow_left₀ (norm_nonneg _) hz _).trans (pow_le_pow_right₀ hd (Nat.div_le_self _ _)))
  have hTerm (ω : Fin m → ℤˣ) (β : Fin f → Bool × Bool) :
      nativeJetMass T κ ρ 1 1 (fun _ => []) (finiteWindowMarkedUVRow w g top N hf B β r ω) ≤
        (K * (‖u‖ₑ^r * ENNReal.ofReal ((ρ*d)^f))) * sz (χ ω) β := by
    have hRow : finiteWindowMarkedUVRow w g top N hf B β r ω =
        ((1+zAt w g 0)⁻¹ ^ (f/2) * u^r * cal ω) • U (χ ω) β := by
      unfold finiteWindowMarkedUVRow
      change (_ : ℂ) • U (χ ω) β = _
      congr 1
      unfold cal u
      ring
    rw [hRow]
    unfold nativeJetMass
    simp only [ordinaryJetOrder, List.length_nil, Finset.sum_const_zero,
      one_mul, Real.sqrt_one, one_pow, mul_one, div_one, one_smul,
      VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
      ← enorm_eq_nnnorm, enorm_mul, enorm_pow]
    change ENNReal.ofReal (ρ^f) *
      ((‖(1+zAt w g 0)⁻¹‖ₑ ^ (f/2) * ‖u‖ₑ^r * ‖cal ω‖ₑ) * sz (χ ω) β) ≤ _
    refine (mul_le_mul' le_rfl (mul_le_mul'
      (mul_le_mul' (mul_le_mul' hDiv le_rfl) (hCal ω)) le_rfl)).trans_eq ?_
    rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hρ _), ENNReal.ofReal_pow hd₀]
    ac_rfl
  have hS : nativeUVC3TopSteinerInputMass T s hT hs top N 0 κ (ρ*d) r m f =
      ENNReal.ofReal ((ρ*d)^f) * ∑ χ', ∑ β, sz χ' β := by
    have hf₂ : 2 ≤ f := by obtain ⟨n, hn⟩ := he; omega
    unfold nativeUVC3TopSteinerInputMass
    rw [dite_eq_left ⟨hf₂, he⟩]
    have hPin : finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (f+m)) = pin :=
      finSumFinEquiv_symm_apply_castAdd (n := m) ⟨0,hf⟩
    rw [hPin]
  refine (Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun β _ => hTerm ω β).trans_eq ?_
  simp only [← Finset.mul_sum]
  rw [Equiv.sum_comp χ (fun χ' => ∑ β, sz χ' β), hS]
  ac_rfl

/-- A finite evaluated UV seed slice supplies the variation summability
needed for the grouped marked words on that same window. -/
theorem finiteWindowMarkedUV_groupedVariation_of_seedMass
    (w : Window) (g : ℝ) (top : NativeUVC3TopDilation) (N : ℕ)
    {f m : ℕ} (he : Even f) (hf : 0 < f) (B : Fin m → ℤˣ → ℂ)
    (κ ρ d : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hd : 1 ≤ d)
    (K : ℝ≥0∞) (hK : K < ⊤) (hz : ‖(1 + zAt w g 0)⁻¹‖ ≤ d) :
    let P := packet7C3Parameters w.D
    let s := packet7InitialRadius w.D / 2
    let T := s*w.L
    let hs : 0 < s := packet7InitialRadius_half_pos w.D
    let hT : 0 < T := mul_pos hs w.pos
    let : Fact (0 < T) := ⟨hT⟩
    (∀ ω : Fin m → ℤˣ, ‖(m.factorial : ℂ) *
      (∏ i, ((s : ℂ) * P.sqrtDisc * packet9InitialDensity w.D g (ω i))⁻¹) *
      ∏ i, B i (ω i)‖ₑ ≤ K) →
    (∑' r, ‖(g : ℂ) / P.discriminant‖ₑ ^ r *
      nativeUVC3TopSteinerInputMass T s hT hs top N 0 κ (ρ*d) r m f) < ⊤ →
    ∀ β, (∑' i : ℕ × (Fin m → ℤˣ),
      (finiteWindowMarkedUVRow w g top N hf B β i.1 i.2).variation Set.univ) ≠ ⊤ := by
  classical
  intro P s T hs hT _ hCal hMass β
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < (1:ℝ)*T) := ⟨by simpa using hT⟩
  let W (r : ℕ) (ω : Fin m → ℤˣ) (α : Fin f → Bool × Bool) :=
    finiteWindowMarkedUVRow w g top N hf B α r ω
  let a := ENNReal.ofReal (ρ^f)
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hrow (r : ℕ) (ω : Fin m → ℤˣ) :
      a * (W r ω β).variation Set.univ ≤ nativeJetMass T κ ρ 1 1 (fun _ => []) (W r ω β) := by
    let : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0,hf⟩⟩
    unfold nativeJetMass
    simp only [Real.sqrt_one, one_pow, mul_one, div_one, one_smul, one_mul]
    rw [← lintegral_one]
    exact mul_le_mul' le_rfl (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le T κ hκ x)
  have hOrder (r : ℕ) :
      a * (∑ ω, (W r ω β).variation Set.univ) ≤
        K * (‖(g : ℂ) / P.discriminant‖ₑ ^ r *
          nativeUVC3TopSteinerInputMass T s hT hs top N 0 κ (ρ*d) r m f) := by
    rw [Finset.mul_sum]
    apply le_trans ?_ (finiteWindowMarkedUV_orderMass_le_of_seedMass w g top N he hf B κ ρ d
      hρ.le hd K hz r hCal)
    exact Finset.sum_le_sum fun ω _ => (hrow r ω).trans
      (Finset.single_le_sum
        (f := fun α : Fin f → Bool × Bool =>
          nativeJetMass T κ ρ 1 1 (fun _ => []) (W r ω α))
        (fun _ _ => zero_le) (Finset.mem_univ β))
  have hAll := ENNReal.tsum_le_tsum hOrder
  simp only [ENNReal.tsum_mul_left] at hAll
  change (∑' i : ℕ × (Fin m → ℤˣ), (W i.1 i.2 β).variation Set.univ) ≠ ⊤
  rw [ENNReal.tsum_prod']
  simp_rw [tsum_fintype]
  exact (ENNReal.lt_top_of_mul_ne_top_right (hAll.trans_lt (ENNReal.mul_lt_top hK hMass)).ne ha).ne

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
