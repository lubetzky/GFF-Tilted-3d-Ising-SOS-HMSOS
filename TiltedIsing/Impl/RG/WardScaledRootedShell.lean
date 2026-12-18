-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedShellAssembly
import all TiltedIsing.Impl.RG.WardRootedShellAssembly
import TiltedIsing.Impl.RG.ReferencePlanarIntegratedHistory
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Tactic

@[expose] public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoBlock

private theorem wardMixed_scaled_budget (C M a b v : ℝ≥0∞)
    (hM : 1 ≤ M) (hCM : 4*C ≤ M) (hv : v ≤ C*a*b) :
    v + (M*(C*a*b) + (ENNReal.ofReal q*(M*a))*(ENNReal.ofReal q*(M*b))) ≤ (M*a)*(M*b) := by
  let Q := ENNReal.ofReal q
  have hq : q = Real.sqrt (1/2) := by
    unfold q
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
    norm_num
  have hHalf : ENNReal.ofReal (1/2 : ℝ) = 1/2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hQ : Q*Q = 1/2 := by
    change ENNReal.ofReal q * ENNReal.ofReal q = _
    rw [← ENNReal.ofReal_mul (by rw [hq]; positivity), ← pow_two, hq, Real.sq_sqrt (by norm_num)]
    exact hHalf
  let z := (M*a)*(M*b)
  have hCarry : (Q*(M*a))*(Q*(M*b)) = (1/2 : ℝ≥0∞)*z := by
    rw [← hQ]
    dsimp only [z]
    ac_rfl
  have hC : 2*C ≤ (1/2 : ℝ≥0∞)*M := by
    calc
      _ = (1/2 : ℝ≥0∞) * (4*C) := by
        rw [← mul_assoc, ← hHalf, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      _ ≤ _ := mul_le_mul' le_rfl hCM
  have hMixed : 2*(M*(C*a*b)) ≤ (1/2 : ℝ≥0∞)*z := by
    calc
      _ = (2*C)*M*a*b := by ac_rfl
      _ ≤ ((1/2 : ℝ≥0∞)*M)*M*a*b := mul_le_mul' (mul_le_mul' (mul_le_mul' hC le_rfl) le_rfl) le_rfl
      _ = _ := by dsimp only [z]; ac_rfl
  change v + (M*(C*a*b) + (Q*(M*a))*(Q*(M*b))) ≤ z
  rw [hCarry]
  calc
    _ ≤ M*(C*a*b) + (M*(C*a*b) + (1/2 : ℝ≥0∞)*z) :=
      add_le_add_left (hv.trans (le_mul_of_one_le_left' hM)) _
    _ = 2*(M*(C*a*b)) + (1/2 : ℝ≥0∞)*z := by rw [← add_assoc, two_mul]
    _ ≤ (1/2 : ℝ≥0∞)*z + (1/2 : ℝ≥0∞)*z := add_le_add_left hMixed _
    _ = z := by rw [← add_mul, ← hHalf, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- A single finite rescaling of the rooted mass pays for both mixed
outputs, while preserving the one-source decay and the empty terminal
mask. The point-word field reserve pays for that rescaling at depth zero. -/
theorem pointShellDecay_of_boundedRootedMergers
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L)
    [hT : Fact (0 < (packet7InitialRadius D / 2)*L)]
    (κ ρ ε M : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hM : 1 ≤ M) (hρε : M*ρ ≤ ε⁻¹)
    (C : ℝ≥0∞) (hCM : 4*C ≤ ENNReal.ofReal M) (hC : C < ⊤)
    (H N : ℕ) (hHN : H ≤ N)
    (hcut : L / (2 : ℝ)^N ≤ Real.pi / (2*packet7InitialRadius D))
    (hGuard : ∀ j < N, RootedWardShellGuards D g L j) :
    let R := RootedWardRepresented D L hT.out κ ρ
    let Q := ENNReal.ofReal q
    (∀ j < N, ∀ x a, a < ⊤ → R j x a →
      ∃ b c, R (j+1) (nativeSelfContraction D g L j x) b ∧
        R (j+1) (nativeInteractionInsertion D g L j x) c ∧
        ENNReal.ofReal (2/3) * a + (b+c) ≤ Q*a ∧
        ‖scalarPart (read D g L false j 0 0 x)‖ₑ + Q*a ≤ a) →
    (∀ j < N, ∀ x y a b, a < ⊤ → b < ⊤ → R j x a → R j y b →
      R (j+1) (advance D g L j x y 0) (C*a*b) ∧
      ‖scalarPart (read D g L false j x y 0)‖ₑ ≤ C*a*b) →
    PointShellDecay D g L κ ε H := by
  intro R Q hContract hJoin
  let Mₑ := ENNReal.ofReal M
  have hMₑ : 1 ≤ Mₑ := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hM
  have hMn : Mₑ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hMₑ)
  have hMt : Mₑ ≠ ⊤ := ENNReal.ofReal_ne_top
  let Rf (j : ℕ) (x : Field D L) (a : ℝ≥0∞) :=
    ∃ a₀, a₀ < ⊤ ∧ R j x a₀ ∧ a = Mₑ*a₀
  refine ⟨N, hHN, Rf, ?_, ?_⟩
  · refine ⟨fun j _ => ⟨0, ENNReal.zero_lt_top, rootedWardRepresented_zero D L hT.out κ ρ j,
        (mul_zero _).symm⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rintro j hj x _ ⟨a, ha, hx, rfl⟩
      obtain ⟨hr, -, -, hW, -⟩ := hGuard j hj
      have hd : ‖nativeDivisor D g j - 1‖ ≤ 1/4 := by
        rw [nativeDivisor_eq_one_add_stepRatio, add_sub_cancel_left]
        exact hr.trans (by norm_num)
      obtain ⟨b, c, hb, hc, hTotal, hEmit⟩ := hContract j hj x a ha hx
      have hCarry := rootedWardRepresented_carry D g L hT.out κ ρ hκ hρ.le j hd x a hx
      have hRest := rootedWardRepresented_add D L hT.out κ ρ (j+1) hb hc
      refine ⟨⟨Q*a, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha, ?_, by dsimp only [Q]; ac_rfl⟩, ?_⟩
      · rw [nativeReceivingTransfer_eq_carry_add_contractions D g L j x hW]
        exact (rootedWardRepresented_add D L hT.out κ ρ (j+1) hCarry hRest).mono hTotal
      · let v := ‖scalarPart (read D g L false j 0 0 x)‖ₑ
        calc
          _ ≤ Mₑ*v + Q*(Mₑ*a) := add_le_add_left (le_mul_of_one_le_left' hMₑ) _
          _ = Mₑ*(v+Q*a) := by rw [mul_add]; ac_rfl
          _ ≤ _ := mul_le_mul' le_rfl hEmit
    · rintro j hj x _ y _ ⟨a, ha, hx, rfl⟩ ⟨b, hb, hy, rfl⟩
      obtain ⟨hRow, hv⟩ := hJoin j hj x y a b ha hb hx hy
      exact ⟨_, ⟨C*a*b, ENNReal.mul_lt_top (ENNReal.mul_lt_top hC ha) hb, hRow, rfl⟩,
        wardMixed_scaled_budget C Mₑ a b _ hMₑ hCM hv⟩
    · rintro x _ ⟨a, _, hx, rfl⟩
      have h0 := rootedWardRepresented_zero D L hT.out κ ρ N
      rw [(rootedWardRepresented_last D g L hL hT.out κ ρ N hcut 0 0 x 0 0 a h0 h0 hx).1,
        enorm_zero]
      exact zero_le
    · rintro x _ y _ ⟨a, _, hx, rfl⟩ ⟨b, _, hy, rfl⟩
      have h0 := rootedWardRepresented_zero D L hT.out κ ρ N
      rw [(rootedWardRepresented_last D g L hL hT.out κ ρ N hcut x y 0 a b 0 hx hy h0).2,
        enorm_zero]
      exact zero_le
    · rintro j hj x _ y _ z _ ⟨a, _, hx, rfl⟩ ⟨b, _, hy, rfl⟩ ⟨c, _, hz, rfl⟩
      obtain ⟨hr, hV, hEven, hW, hRet⟩ := hGuard j hj
      exact rootedWardRepresented_decompose D g L hL hT.out κ ρ j x y z a b c hx hy hz
        (hr.trans_lt (by norm_num)) hV hEven hW hRet
  · intro m hm _ f hf β y
    let T := (packet7InitialRadius D / 2)*L
    let w := referenceUV_torusSteinerWeight T κ y
    let a := ENNReal.ofReal (ε⁻¹^f) * w
    have : Nonempty (Fin f ⊕ Fin m) := ⟨.inr ⟨0, by omega⟩⟩
    obtain ⟨B, _, hB⟩ := referencePlanar_torusSteinerWeight_bounded (I := Fin f ⊕ Fin m) T κ
    have ha : a < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hB y).trans_lt ENNReal.ofReal_lt_top)
    refine ⟨a/Mₑ, ENNReal.div_lt_top ha.ne hMn, ?_, ?_⟩
    swap
    · change a = Mₑ*(a/Mₑ)
      rw [mul_comm Mₑ, ENNReal.div_mul_cancel hMn hMt]
    have h := rootedWardRepresented_point D L hT.out κ ρ ρ⁻¹ hρ.le
      (by rw [inv_inv]) (by omega : 0 < f) hf.2 (by omega : 0 < m) β y
    rw [inv_inv] at h
    apply h.mono
    rw [ENNReal.le_div_iff_mul_le (Or.inl hMn) (Or.inl hMt), mul_right_comm]
    change (ENNReal.ofReal (ρ^f)*Mₑ)*w ≤ ENNReal.ofReal (ε⁻¹^f)*w
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    calc
      _ ≤ (M*ρ)^f := by
        rw [mul_pow, mul_comm (ρ^f)]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [pow_one] using pow_le_pow_right₀ hM (show 1 ≤ f by omega)) (by positivity)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hρε _

end TiltedIsing.Impl.RG.Weak51.WardMerger
