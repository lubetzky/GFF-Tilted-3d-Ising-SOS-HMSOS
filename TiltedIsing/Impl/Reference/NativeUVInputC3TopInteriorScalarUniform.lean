-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopInteriorShellBounds
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformMass
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopCompactBudgets
import TiltedIsing.Impl.Reference.NativeUVInputC3VacuumOneStep
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellMass
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian
import Mathlib.Tactic

/-! # Uniform scalar bounds on the ordinary interior UV shells

Lemma 5.49 [`lem:gaussian-uv-input`]. The fixed-width family shares the absolute incoming mass
bound. Shrinking the two activities pays the shell branching cap.
The vacuum normalization is the per-area coupling trace.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem factor_le_twice_mass (lam T : ℝ≥0∞) (h : lam*T ≤ 1) :
    (1/32 : ℝ≥0∞)*T + lam*T^2/2 ≤ 2*T := by
  rw [pow_two, ← mul_assoc, two_mul]
  have hsmall : (1/32 : ℝ≥0∞) ≤ 1 := by
    rw [one_div]
    exact ENNReal.inv_le_one.mpr (by norm_num)
  refine add_le_add (mul_le_of_le_one_left' hsmall) ?_
  rw [div_eq_mul_inv]
  exact (mul_le_of_le_one_right' (ENNReal.inv_le_one.mpr (by norm_num))).trans
    (mul_le_of_le_one_left' h)

/-- The signed scalar shells, including the vacuum, satisfy the
engineering bound on every ordinary interior shell with common
positive spatial exponent, source radius and coupling radius. -/
theorem nativeUVC3TopScalarShellMass_interior_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ κ > 0, ∃ b > 0, ∃ γ > 0, ∃ C > 0,
      ∀ (w : ℝ) (hw : w ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (top : NativeUVC3TopDilation) (M h : ℕ), 1 ≤ h → h ≤ M →
      ∀ m : ℕ,
        (∑' r, (ENNReal.ofReal γ)^r *
          nativeUVC3TopScalarShellMass L w hL (hpos hw) top κ h M m r) ≤
          ENNReal.ofReal (C*b⁻¹^m*(2 : ℝ)^((h : ℤ)*(2-(m : ℤ)))) := by
  obtain ⟨κ₀,hκ₀,b,hb,γ,hγ,N,hN,H⟩ := nativeUVC3Top_uniformComparison_on_compact K hK hpos ε hε hsmall
  obtain ⟨κ₁,C,hκ₁,hC,hLine⟩ := nativeUVC3TorusShellEdgeMass_le 1 zero_lt_one
  let κ := min κ₀ κ₁
  have hκ : 0 < κ := lt_min hκ₀ hκ₁
  obtain ⟨vInf,_,_,hvInf,_,_,hPotential⟩ :=
    nativeUVTorusPotential_uniformBounds_on_compact K hK hpos κ hκ.le
  let branching := C/1000
  let θ := (1 + branching*N)⁻¹
  have hbranching : 0 ≤ branching := by unfold branching; positivity
  have hd : 0 < 1+branching*N := by positivity
  have hθ : 0 < θ := inv_pos.mpr hd
  have hθ₁ : θ ≤ 1 := (inv_le_one₀ hd).mpr (le_add_of_nonneg_right (mul_nonneg hbranching hN.le))
  let b' := θ*b
  let γ' := θ*γ
  have hb' : 0 < b' := mul_pos hθ hb
  have hγ' : 0 < γ' := mul_pos hθ hγ
  let C' := 1+2*N+2*vInf*γ'*b'⁻¹^2*(2*N)
  have hExtra : 0 ≤ 2*vInf*γ'*b'⁻¹^2*(2*N) := by positivity
  have hC' : 0 < C' := by unfold C'; positivity
  have hCmain : 2*N ≤ C' := by unfold C'; linarith
  refine ⟨κ,hκ,b',hb',γ',hγ',C',hC',?_⟩
  intro w hw L _ hL hside top M h hh hM m
  let lam := ENNReal.ofReal branching
  let τ := referenceUV_uvNormScale (h : ℤ)
  let A := referenceUV_fermionFugacity ε h
  let G := ENNReal.ofReal γ'
  let ζ := referenceUV_sourceFugacity b' h
  let W := nativeUVC3TopSteinerInputMass L w hL (hpos hw) top M h κ A
  let T := τ * referenceUV_uvJointMass G ζ W
  have hmass : τ * referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity b h) W ≤
      ENNReal.ofReal N := by
    have hmono := topJointMass_le_of_exponent_le L w hL (hpos hw) top M h
      (min_le_left κ₀ κ₁) A (ENNReal.ofReal γ) (referenceUV_sourceFugacity b h)
    exact (mul_le_mul' (le_rfl (a := τ)) hmono).trans
      (((H γ hγ.le le_rfl w hw L hL hside).1 top M h hM).2)
  let t := ENNReal.ofReal θ
  have hG : G = t * ENNReal.ofReal γ := ENNReal.ofReal_mul hθ.le
  have hζ : ζ = t * referenceUV_sourceFugacity b h := by
    unfold ζ b' t referenceUV_sourceFugacity
    rw [mul_assoc, ENNReal.ofReal_mul hθ.le]
  have hT : T ≤ t*ENNReal.ofReal N := by
    unfold T
    rw [hG,hζ]
    refine (mul_le_mul' le_rfl
      (nativeUVC3TopSteinerInputMass_joint_shrink_le L w hL (hpos hw) top M h κ A t
        (ENNReal.ofReal γ) (referenceUV_sourceFugacity b h)
        (by simpa [t] using ENNReal.ofReal_le_ofReal hθ₁))).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul' le_rfl hmass
  have hLamT : lam*T ≤ 1 := by
    refine (mul_le_mul' le_rfl hT).trans ?_
    unfold lam t
    rw [← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_mul hbranching, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (branching*N)/(1+branching*N) := by unfold θ; rw [div_eq_mul_inv]; ring
      _ ≤ _ := (div_le_one hd).mpr (le_add_of_nonneg_left zero_le_one)
  have hTN : T ≤ ENNReal.ofReal N := hT.trans (mul_le_of_le_one_left'
    (by simpa [t] using ENNReal.ofReal_le_ofReal hθ₁))
  have hfactor : (1/32 : ℝ≥0∞)*T + lam*T^2/2 ≤ ENNReal.ofReal (2*N) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simpa only [ENNReal.ofReal_ofNat] using
      (factor_le_twice_mass lam T hLamT).trans (mul_le_mul' (le_rfl (a := (2 : ℝ≥0∞))) hTN)
  have hEdge (ω : Bool) :=
    hLine L hL (M+1) (h : ℤ) ω κ (by omega) (by omega)
      (one_le_mul_of_one_le_of_one_le hside (one_le_zpow₀ one_le_two (by omega))) (min_le_right κ₀ κ₁)
  have hp := hPotential w hw L hL hside
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 := nativeUVC3Input_vacuumInteriorStep_of_shellBudget L w hL (hpos hw) hside top M h
      hh hM hp.continuous hp.even vInf hp.supNorm κ ε b' C hκ.le hε hb' hC.le hsmall hEdge G hLamT
    refine h0.trans ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hfactor)).trans ?_)
    simp only [pow_zero, mul_one, Nat.cast_zero, sub_zero]
    unfold G
    have he : (2 : ℝ≥0∞)*ENNReal.ofReal vInf*ENNReal.ofReal γ'*
        (ENNReal.ofReal (b'⁻¹^2)*ENNReal.ofReal (2*N)) =
        ENNReal.ofReal (2*vInf*γ'*b'⁻¹^2*(2*N)) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2*vInf*γ'*b'⁻¹^2),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2*vInf*γ'),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2*vInf)]
      simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      ac_rfl
    rw [he]
    apply ENNReal.ofReal_le_ofReal
    refine (show 2*vInf*γ'*b'⁻¹^2*(2*N) ≤ C' from by unfold C'; linarith).trans ?_
    exact le_mul_of_one_le_right hC'.le (one_le_zpow₀ one_le_two (by omega))
  · have hm' := nativeUVC3TopScalarShellMass_interior_le_of_shellBudget
      L w hL (hpos hw) hside top M h hh hM hp.continuous κ ε b' C hκ.le hε hb' hC.le
      hsmall hEdge G hLamT m hm
    refine hm'.trans ((mul_le_mul' le_rfl hfactor).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm _ (2*N), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      hCmain (by positivity)) (by positivity)

end TiltedIsing.Impl.Reference
