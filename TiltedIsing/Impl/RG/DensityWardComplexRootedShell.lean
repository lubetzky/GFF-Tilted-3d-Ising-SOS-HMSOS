-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardComplexRootedRead
public import TiltedIsing.Impl.Reference.ReceivingContractions
import all TiltedIsing.Impl.RG.WardRootedShellAssembly
import all TiltedIsing.Impl.RG.WardScaledRootedShell
import TiltedIsing.Impl.RG.ReferencePlanarIntegratedHistory
import TiltedIsing.Impl.Reference.C3WardTerminalVacuumFactor
import TiltedIsing.Impl.Reference.ReceivingScalar
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Tactic

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoBlock

/-- Ordinary guards on the fixed native run at one receiving depth.
The retained checks use the ordinary weight of each neighboring
depth, independently of any rooted insertion or source profile. -/
def ComplexRootedWardShellGuards (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ) : Prop :=
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
  let r := nativeStepRatio D g j
  let K := localQuadratic c L (fun _ => 0) (fun w =>
    (r * Complex.I * P.sqrtDisc, -r * ((w : ℤ) : ℂ) * P.sqrtDisc))
  ‖r‖ ≤ 1/201 ∧ scalarPart (V j L) = 0 ∧
    (∀ u : Finset (Fin (4 * irDim c L)), ¬ Even u.card → (basis _).repr (V j L - K) u = 0) ∧
    nativeReceivingVacuum D g L j ≠ 0 ∧
    (∀ k ∈ ({j,j+1} : Finset ℕ), scalarPart (packet7C3IntegrateMarks
      (packet7C3RetainedCovariance D L k) (V k L) (0,0,0)).ordinary ≠ 0)

/-- The rooted decomposition uses the same receiving vacua as the
ordinary history. The zero-stop retained vacuum propagates through
the prefix, regardless of the length chosen for this period. -/
theorem complexRootedWardShellGuards_of_vacua
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hRatio : ∀ j < N, ‖nativeStepRatio D g j‖ ≤ 1/201)
    (hVac : ∀ j < N, nativeReceivingVacuum D g L j ≠ 0) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    (∀ᶠ M : ℤ in atTop, scalarPart (gmt20NativeUVWeight P packet7C3UVProfile c
      packet7Gaussian g L M) ≠ 0) →
    scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L 0)
      (V 0 L) (0,0,0)).ordinary ≠ 0 →
    ∀ j < N, ComplexRootedWardShellGuards D g L j := by
  intro P c V hUV hInitial
  let a : (ℤ × ℤ) → ℂ := fun _ => 0
  let A := packet7C3WardAbsorbedMarks D g L 1 1 a a
  have hShell (j : ℕ) (hj : j < N) :
      ‖P.scalarRatio (limitLocalValues c (V j))‖ < 1 ∧
      scalarPart (packet7C3WardAbsorbedWeight D g L j (A j)).ordinary ≠ 0 := by
    refine ⟨(hRatio j hj).trans_lt (by norm_num), ?_⟩
    change nativeReceivingVacuum D g L j ≠ 0
    exact hVac j hj
  have hStart : scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L 0)
      (V 0 L) (A 0)).ordinary ≠ 0 := by
    simpa only [packet7C3IntegrateMarks] using hInitial
  have hRet := (packet7C3WardRetainedGuards_of_initialVacuum_and_shellGuards D g L hL
    1 1 a a N hUV hStart hShell).2
  intro j hj
  refine ⟨hRatio j hj, scalarPart_nativePotential_eq_zero_of_vacua D g L j hUV
    (fun k hk => hVac k (hk.trans hj)), ?_, hVac j hj, ?_⟩
  · intro u hu
    exact (packet7C3WardEvenIncomings D g L 1 1 a a j u hu).1
  · intro k hk
    have hkN : k ≤ N := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    have ht := hRet k hkN
    simpa only [packet7C3IntegrateMarks] using ht

/-- Scalar logarithm summability at one period propagates the native
vacuum guards through the full prescribed horizon at that period. -/
theorem complexRootedWardShellGuards_of_vacuumLogs
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hRatio : ∀ j < N, ‖nativeStepRatio D g j‖ ≤ 1/201) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    (∀ᶠ M : ℤ in atTop, scalarPart (gmt20NativeUVWeight P packet7C3UVProfile c
      packet7Gaussian g L M) ≠ 0) →
    scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L 0)
      (V 0 L) (0,0,0)).ordinary ≠ 0 →
    (∀ j < N, Summable (fun n => ‖scalarPart (stepLogCoefficient
      (nativeReceivingCovariance D g L j)
      (substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L))) n)‖)) →
    ∀ j < N, ComplexRootedWardShellGuards D g L j := by
  intro P c V hUV hInitial hLog
  have hVac (d : ℕ) (hd : d ≤ N) : ∀ j < d, nativeReceivingVacuum D g L j ≠ 0 := by
    induction d with
    | zero => intro j hj; exact (Nat.not_lt_zero _ hj).elim
    | succ d ih =>
      exact nativeReceivingVacuum_ne_zero_succ_of_vacuumLog D g L d hUV
        (ih (Nat.le_of_succ_le hd)) (hLog d (Nat.lt_of_succ_le hd))
  exact complexRootedWardShellGuards_of_vacua D g L hL N hRatio (hVac N le_rfl) hUV hInitial

/-- A single finite rescaling of the rooted mass pays for both mixed
outputs, while preserving the one-source decay and the empty terminal
mask. The point-word field reserve pays for that rescaling at depth zero. -/
theorem complexPointShellDecay_of_boundedRootedMergers
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    [hT : Fact (0 < (packet7InitialRadius D / 2)*L)]
    (κ ρ ε M : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hM : 1 ≤ M) (hρε : M*ρ ≤ ε⁻¹)
    (C : ℝ≥0∞) (hCM : 4*C ≤ ENNReal.ofReal M) (hC : C < ⊤)
    (H N : ℕ) (hHN : H ≤ N)
    (hcut : L / (2 : ℝ)^N ≤ Real.pi / (2*packet7InitialRadius D))
    (hGuard : ∀ j < N, ComplexRootedWardShellGuards D g L j) :
    let R := RootedWardRepresented D L hT.out κ ρ
    let Q := ENNReal.ofReal q
    (∀ j < N, ∀ x a, a < ⊤ → R j x a →
      ∃ b c, R (j+1) (nativeSelfContraction D g L j x) b ∧
        R (j+1) (nativeInteractionInsertion D g L j x) c ∧
        ENNReal.ofReal (2/3) * a + (b+c) ≤ Q*a ∧
        ‖scalarPart (complexWardRead D g L false j 0 0 x)‖ₑ + Q*a ≤ a) →
    (∀ j < N, ∀ x y a b, a < ⊤ → b < ⊤ → R j x a → R j y b →
      R (j+1) (complexWardAdvance D g L j x y 0) (C*a*b) ∧
      ‖scalarPart (complexWardRead D g L false j x y 0)‖ₑ ≤ C*a*b) →
    ComplexWardPointShellDecay D g L κ ε H := by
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
      as_aux_lemma =>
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
        · let v := ‖scalarPart (complexWardRead D g L false j 0 0 x)‖ₑ
          calc
            _ ≤ Mₑ*v + Q*(Mₑ*a) := add_le_add_left (le_mul_of_one_le_left' hMₑ) _
            _ = Mₑ*(v+Q*a) := by rw [mul_add]; ac_rfl
            _ ≤ _ := mul_le_mul' le_rfl hEmit
    · rintro j hj x _ y _ ⟨a, ha, hx, rfl⟩ ⟨b, hb, hy, rfl⟩
      obtain ⟨hRow, hv⟩ := hJoin j hj x y a b ha hb hx hy
      exact ⟨_, ⟨C*a*b, ENNReal.mul_lt_top (ENNReal.mul_lt_top hC ha) hb, hRow, rfl⟩,
        wardMixed_scaled_budget C Mₑ a b _ hMₑ hCM hv⟩
    · rintro x _ ⟨a, _, hx, rfl⟩
      rw [complexWardRead_scalar_eq_zero_of_below_volume D g L hL N hcut 0 0 x
        (map_zero _) (map_zero _) hx.1, enorm_zero]
      exact zero_le
    · rintro x _ y _ ⟨a, _, hx, rfl⟩ ⟨b, _, hy, rfl⟩
      rw [complexWardRead_scalar_eq_zero_of_below_volume D g L hL N hcut x y 0
        hx.1 hy.1 (map_zero _), enorm_zero]
      exact zero_le
    · rintro j hj x _ y _ z _ ⟨a, _, hx, rfl⟩ ⟨b, _, hy, rfl⟩ ⟨c, _, hz, rfl⟩
      as_aux_lemma =>
        obtain ⟨hr, hV, hEven, hW, hRet⟩ := hGuard j hj
        exact complexRootedWardRepresented_decompose D g L hL hT.out κ ρ j x y z a b c hx hy hz
          (hr.trans_lt (by norm_num)) hV hEven hW hRet
  · intro m hm _ f hf β y
    as_aux_lemma =>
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
