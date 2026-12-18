-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferUVGroupedMass

/-! # Summable coupling-order prices for calibrated marked seed rows -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- A reserve between the evaluated coupling and the joint UV bound gives
an orderwise geometric price on the same signed calibrated rows. The
price sums over coupling orders before grouping any chirality fibre. -/
theorem finiteWindowMarkedUV_orders_le_of_couplingReserve
    (w : Window) (g : ℝ) (top : NativeUVC3TopDilation) (N : ℕ)
    {f m : ℕ} (he : Even f) (hf : 0 < f) (B : Fin m → ℤˣ → ℂ)
    (κ ρ d : ℝ) (hρ : 0 ≤ ρ) (hd : 1 ≤ d)
    (γ σ K A θ : ℝ≥0∞) (hσ : σ ≠ 0) (hσt : σ ≠ ⊤)
    (hK : K < ⊤) (hA : A < ⊤) (hθ : θ < 1)
    (hz : ‖(1 + zAt w g 0)⁻¹‖ ≤ d) :
    let P := packet7C3Parameters w.D
    let s := packet7InitialRadius w.D/2
    let T := s*w.L
    let hs := packet7InitialRadius_half_pos w.D
    let hT := mul_pos hs w.pos
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < (1:ℝ)*T) := ⟨by simpa using hT⟩
    let mass := nativeUVC3TopSteinerInputMass T s hT hs top N 0 κ (ρ*d)
    let e (r : ℕ) := θ^r * (K * ((σ^m)⁻¹*A))
    ‖(g : ℂ) / P.discriminant‖ₑ ≤ θ*γ →
    (∀ ω : Fin m → ℤˣ, ‖(m.factorial : ℂ) *
      (∏ i, ((s : ℂ) * P.sqrtDisc * packet9InitialDensity w.D g (ω i))⁻¹) *
      ∏ i, B i (ω i)‖ₑ ≤ K) →
    referenceUV_uvJointMass γ σ mass ≤ A →
    (∑' r, e r) < ⊤ ∧
      ∀ r, (∑ ω : Fin m → ℤˣ, ∑ β : Fin f → Bool × Bool,
        nativeJetMass T κ ρ 1 1 (fun _ => [])
          (finiteWindowMarkedUVRow w g top N hf B β r ω)) ≤ e r := by
  intro P s T hs hT mass e hg hCal hJoint
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < (1 : ℝ)*T) := ⟨by simpa using hT⟩
  have hs0 : σ^m ≠ 0 := pow_ne_zero _ hσ
  have hsT : σ^m ≠ ⊤ := ENNReal.pow_ne_top hσt
  have hC : K * ((σ^m)⁻¹*A) < ⊤ :=
    ENNReal.mul_lt_top hK (ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hs0).lt_top hA)
  refine ⟨?_,?_⟩
  · change (∑' r : ℕ, θ^r * (K * ((σ^m)⁻¹*A))) < ⊤
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top (tsum_geometric_lt_top.mpr hθ) hC
  · intro r
    have hTerm : γ^r * σ^m * mass r m f ≤ A := by
      unfold referenceUV_uvJointMass at hJoint
      exact (ENNReal.le_tsum (f := fun f => γ^r * σ^m * mass r m f) f).trans
        ((ENNReal.le_tsum (f := fun m => ∑' f, γ^r * σ^m * mass r m f) m).trans
          ((ENNReal.le_tsum (f := fun r => ∑' m, ∑' f, γ^r * σ^m * mass r m f) r).trans hJoint))
    have hBare : γ^r * mass r m f ≤ (σ^m)⁻¹ * A := by
      have h := mul_le_mul' (le_refl (a := (σ^m)⁻¹)) hTerm
      rw [show (σ^m)⁻¹ * (γ^r * σ^m * mass r m f) =
        ((σ^m)⁻¹ * σ^m) * (γ^r * mass r m f) by ac_rfl,
        ENNReal.inv_mul_cancel hs0 hsT, one_mul] at h
      exact h
    refine (finiteWindowMarkedUV_orderMass_le_of_seedMass w g top N he hf B κ ρ d hρ hd K
      hz r hCal).trans ?_
    change K * (‖(g : ℂ) / P.discriminant‖ₑ^r * mass r m f) ≤ e r
    calc
      _ ≤ K * ((θ*γ)^r * mass r m f) :=
        mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' hg _) le_rfl)
      _ = θ^r * (K * (γ^r * mass r m f)) := by rw [mul_pow]; ac_rfl
      _ ≤ e r := mul_le_mul' le_rfl (mul_le_mul' le_rfl hBare)

/-- The uniform finite UV budget provides an order price before the
physical period and cutoff. The two remaining scalar bounds are on the
actual incoming divisor and the chosen calibrated source amplitudes. -/
theorem finiteWindowMarkedUV_orders_on_compact
    (S : Set ℝ) (hS : IsCompact S) (hpos : S ⊆ Ioi 0) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (κ : ℝ) (δ σ A : ℝ≥0∞), 0 < κ ∧ 0 < δ ∧ 0 < σ ∧ σ < ⊤ ∧ A < ⊤ ∧
      ∀ (w : Window) (g : ℝ) (top : NativeUVC3TopDilation) (N : ℕ)
        {f m : ℕ} (hf : 0 < f) (he : Even f) (B : Fin m → ℤˣ → ℂ) (K : ℝ≥0∞),
      let P := packet7C3Parameters w.D
      let s := packet7InitialRadius w.D/2
      let T := s*w.L
      letI : Fact (0 < (1:ℝ)*T) := ⟨by
        simpa only [one_mul] using mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
      let e (r : ℕ) := (1/2 : ℝ≥0∞)^r * (K * ((σ^m)⁻¹*A))
      s ∈ S → 1 ≤ T → ‖(g : ℂ) / P.discriminant‖ₑ ≤ δ →
      ‖(1 + zAt w g 0)⁻¹‖ ≤ 2 → K < ⊤ →
      (∀ ω : Fin m → ℤˣ, ‖(m.factorial : ℂ) *
        (∏ i, ((s : ℂ) * P.sqrtDisc * packet9InitialDensity w.D g (ω i))⁻¹) *
        ∏ i, B i (ω i)‖ₑ ≤ K) →
      (∑' r, e r) < ⊤ ∧
        ∀ r, (∑ ω : Fin m → ℤˣ, ∑ β : Fin f → Bool × Bool,
          nativeJetMass T κ ρ 1 1 (fun _ => [])
            (finiteWindowMarkedUVRow w g top N hf B β r ω)) ≤ e r := by
  obtain ⟨κ,hκ,σ,hσ,γ,hγ,A,hA,H⟩ :=
    nativeUVC3Top_finitePreparedSeed_jointDegree_on_compact S hS hpos (ρ*2) (by positivity)
  let δ := (1/2 : ℝ≥0∞) * ENNReal.ofReal γ
  let ζ := ENNReal.ofReal σ
  have hδ : 0 < δ := ENNReal.mul_pos_iff.mpr
    ⟨ENNReal.half_pos (by norm_num), ENNReal.ofReal_pos.mpr hγ⟩
  have hζ : 0 < ζ := ENNReal.ofReal_pos.mpr hσ
  refine ⟨κ,δ,ζ,A,hκ,hδ,hζ,ENNReal.ofReal_lt_top,hA.lt_top,?_⟩
  intro w g top N f m hf he B K P s T e hWidth hSize hg hz hK hCal
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  letI : Fact (0 < T) := ⟨hT⟩
  exact finiteWindowMarkedUV_orders_le_of_couplingReserve w g top N he hf B κ ρ 2 hρ.le
    (by norm_num) (ENNReal.ofReal γ) ζ K A (1/2) hζ.ne' ENNReal.ofReal_ne_top hK hA.lt_top
    (by norm_num [ENNReal.div_lt_iff]) hz hg hCal (H ⟨s,hWidth⟩ T hT hSize top N)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
