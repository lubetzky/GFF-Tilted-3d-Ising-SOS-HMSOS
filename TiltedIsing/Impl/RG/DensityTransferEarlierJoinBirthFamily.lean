-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthTuple
import all TiltedIsing.Impl.RG.DensityTransferTerminalMasked
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrack
import Mathlib.Data.Nat.Choose.Bounds

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The birth tuple lists the ordinary vertices and then the two marked vertices. -/
@[expose] def earlierJoinBirthArity (r : ℕ) (k : Fin (r+2)) : ℕ :=
  if r ≤ k.val then 1 else 0

/-- The source labels follow the order of the two marked input vertices. -/
@[expose] def earlierJoinBirthSlots (r : ℕ) : Fin 2 ≃ Σ k, Fin (earlierJoinBirthArity r k) where
  toFun k := ⟨Fin.natAdd r k, ⟨0, by simp [earlierJoinBirthArity]⟩⟩
  invFun x := ⟨x.1.val-r, by omega⟩
  left_inv k := Fin.ext (Nat.add_sub_cancel_left r k.val)
  right_inv := fun ⟨k,l⟩ => by
    have hk : r ≤ k.val := by
      by_contra! h
      simpa [earlierJoinBirthArity, not_le.mpr h] using l.isLt
    have hidx : Fin.natAdd r ⟨k.val-r, by omega⟩ = k := Fin.ext (Nat.add_sub_of_le hk)
    apply Sigma.ext hidx
    have hSub : Subsingleton (Fin (earlierJoinBirthArity r k)) := by
      simp only [earlierJoinBirthArity, if_pos hk]
      infer_instance
    exact (eqRec_heq (φ := fun k => Fin (earlierJoinBirthArity r k)) hidx _).symm.trans
      (heq_of_eq (Subsingleton.elim _ _))

/-- The signed order and retained-subset family at creation. Each word
is the positive-field coefficient on the already prepared inputs. -/
@[expose] noncomputable def earlierJoinBirthFamily
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)] (j : ℕ)
    {I : (r : ℕ) → Fin (r+2) → Type}
    (words : ∀ r k, I r k → NativeEarlierJoinWord (earlierJoinBirthArity r k)) :
    Σ H : Type, H → NativeEarlierJoinWord 2 :=
  ⟨Σ (r : ℕ) (p : ∀ k, I r k),
      NativePositionRetainedSubset (fun k => (words r k (p k)).degree)
        (fun k => (words r k (p k)).colors),
    fun ⟨r, p, K⟩ =>
      let dirs k := (words r k (p k)).dirs
      ⟨K.degree, K.colors, K.directions dirs, K.degree_even, K.degree_pos,
        fun _ => (words r _ (p _)).dirs_length _,
        earlierJoinBirthCoefficient D g L j 0 dirs (earlierJoinBirthSlots r)
          (fun k => (words r k (p k)).measure) (fun _ => 1) K⟩⟩

private theorem earlierJoinBirth_order_mul_le (r : ℕ) (θ e M : ℝ≥0∞)
    (h : θ * e ≤ 1 / 4) :
    128 * ‖((r+1 : ℕ) : ℂ)‖ₑ * θ^(r+1) * (M * e^r) ≤
      (128 * θ * M) * ((2 : ℝ≥0∞)⁻¹)^r := by
  have hNat : r+1 ≤ 2^r := by
    simpa [Nat.choose_one_right] using Nat.choose_succ_le_two_pow r 1
  have hCoeff : ‖((r+1 : ℕ) : ℂ)‖ₑ ≤ (2 : ℝ≥0∞)^r := by
    change (↑‖((r+1 : ℕ) : ℂ)‖₊ : ℝ≥0∞) ≤ _
    rw [Complex.nnnorm_natCast, ENNReal.coe_natCast]
    exact_mod_cast hNat
  refine (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hCoeff) le_rfl) le_rfl).trans ?_
  have hSmall : 2 * (θ * e) ≤ (2 : ℝ≥0∞)⁻¹ := by
    refine (mul_le_mul' (le_refl (2 : ℝ≥0∞)) h).trans_eq ?_
    have hFour : (1 : ℝ≥0∞) / 4 = ENNReal.ofReal ((4 : ℝ)⁻¹) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    have hTwo : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    rw [hFour, hTwo, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  calc
    _ = (128 * θ * M) * (2 * (θ * e))^r := by rw [pow_succ, mul_pow, mul_pow]; ac_rfl
    _ ≤ (128 * θ * M) * ((2 : ℝ≥0∞)⁻¹)^r :=
      mul_le_mul' le_rfl (pow_le_pow_left' hSmall _)

set_option backward.isDefEq.respectTransparency false in
/-- Sum the actual creation family over every ordinary order. All
volume dependence on the right is through the two marked input masses
bounded in the product premise. -/
theorem selectedEarlierJoinBirthFamily_mass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius D / 2 * L
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      ‖nativeStepRatio D g j‖ ≤ 1/201 → 1 ≤ R*L →
      ∀ (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 100 * Real.sqrt Γ ≤ ρ →
      ∀ {I : (r : ℕ) → Fin (r+2) → Type}
        (words : ∀ r k, I r k → NativeEarlierJoinWord (earlierJoinBirthArity r k))
        (B : ∀ r, Fin (r+2) → ℝ≥0∞) (M e : ℝ≥0∞),
        (∀ r k, B r k < ⊤) →
        (∀ r k, nativeEarlierJoinFamilyMass (words r k) T κ ρ R ≤ B r k) →
        (∀ r, ∏ k, B r k ≤ M * e^r) →
        ENNReal.ofReal θ * e ≤ 1 / 4 →
        nativeEarlierJoinFamilyMass (earlierJoinBirthFamily D g L j words).2 T κ ρ (R/2) ≤
          256 * ENNReal.ofReal θ * M := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hTuple⟩ := selectedEarlierJoinBirthTuple_mass_le P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j L hL D R T hz hSide κ ρ hκ hCap hρΓ I words B M e hB hRows hProd hSmall
  have hR : 0 < R := by dsimp [R]; positivity
  have hρ : 0 < ρ := (mul_pos (by norm_num)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
  let mass r k (a : I r k) :=
    nativeJetMass T κ ρ R R (words r k a).dirs (words r k a).measure
  have hIn r k : (∑' a, mass r k a) ≤ B r k := by
    simpa only [mass, nativeEarlierJoinFamilyMass, nativeJetFamilyMassAt,
      dite_eq_left (Fact.out : 0 < R*T), nativeJetFamilyMass] using hRows r k
  rw [nativeEarlierJoinFamilyMass, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < (R/2)*T)]
  simp only [earlierJoinBirthFamily, nativeJetFamilyMass, ENNReal.tsum_sigma']
  calc
    _ ≤ ∑' r : ℕ, 128 * ‖((r+1 : ℕ) : ℂ)‖ₑ * ENNReal.ofReal θ^(r+1) * (M * e^r) := by
      apply ENNReal.tsum_le_tsum
      intro r
      refine (ENNReal.tsum_le_tsum (g := fun p : ∀ k, I r k =>
        128 * ‖((r+1 : ℕ) : ℂ)‖ₑ * ENNReal.ofReal θ^(r+1) * ∏ k, mass r k (p k)) ?_).trans ?_
      · intro p
        let a (k : Fin (r+2)) := words r k (p k)
        have hVar (k : Fin (r+2)) :
            (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(a k).measure.variation) < ⊤ :=
          earlierJoinMass_lt_top_weight (a k) T κ ρ R hR hρ
            ((ENNReal.le_tsum (f := mass r k) (p k)).trans_lt ((hIn r k).trans_lt (hB r k)))
        have hPrice := hTuple i g j L hL hz hSide κ ρ hκ hCap hρΓ
          (r := r) (f := fun k => (a k).degree) (src := earlierJoinBirthArity r)
          (fun k => (words r k (p k)).colors) 0 (fun k => (words r k (p k)).dirs)
          (earlierJoinBirthSlots r) (fun k => (words r k (p k)).measure) (fun _ => 1)
          (fun _ => by norm_num)
          (fun k => (words r k (p k)).dirs_length) (fun k => (words r k (p k)).positive)
          hVar
        exact hPrice
      · rw [ENNReal.tsum_mul_left, tsum_terminalInputProduct (mass r)]
        exact mul_le_mul' le_rfl ((Finset.prod_le_prod fun k _ => hIn r k).trans (hProd r))
    _ ≤ ∑' r : ℕ, (128 * ENNReal.ofReal θ * M) * ((2 : ℝ≥0∞)⁻¹)^r :=
      ENNReal.tsum_le_tsum fun r => earlierJoinBirth_order_mul_le r (ENNReal.ofReal θ) e M hSmall
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]; ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
