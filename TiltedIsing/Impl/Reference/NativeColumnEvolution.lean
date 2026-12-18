-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeLagPath
public import TiltedIsing.Impl.Reference.NativeColumnShellMass
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import Mathlib.Tactic

/-! # Fixed-depth evolution of the centred native columns -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A bound on the carry and Wick rows gives a bound on the complete
centred shell. At depth zero the carry budget may include nonlocal UV rows. -/
theorem nativePositionColumnRowsT_mass_le_of_noncontactBudget
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * ((packet7InitialRadius D / 2) * L))]
    (κ ρ η : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hη : η ≤ 1)
    (U : NativePositionWords labels) (x : Alg (irDim (packet7InitialRadius D) L)) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹/2
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionColumnRowsT labels D g w j L U x
    let Y := nativeReceivingRemainder D g w L j x
    let Q := nativeReceivingLowModeProjection c L (j+1)
    let corners : Finset (ℤ × ℤ) := {(0,0), (-1,0), (0,-1), (-1,-1)}
    (∀ n ∈ corners, n ∈ irModes c L ∧ planeNorm (adaptedMode L n) ≤ c / 2^(j+1)) →
    Real.pi / T ≤ η*R →
    ‖nativeStepRatio D g (j+1)‖ ≤ 1/201 →
    nativeChargeMap c L Y = Y →
    packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL Y = (Complex.I * ((w : ℤ) : ℂ)) • Y →
    (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q Z) = read Z) →
      HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a (new.colors 1 l)
        (new.directions 1 l) (nativePositionShellRowsT_withContacts labels D g j L U 1 l)))
        (read (Q (nativeReceivingTransfer D g L j x)))) →
    let mass (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
      nativeJetMass T κ ρ R R (new.directions 1 l) (rows 1 l)
    ∀ {B : ℝ≥0∞}, B < ⊤ →
    (∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
      ∀ d : NativePositionLocalLabel 1, l ≠ .contact d}, mass l.val) ≤ B →
    (∑' l, mass l) ≤ (1 + ENNReal.ofReal (12 * η)) * B := by
  intro c T R a new rows Y Q corners hmodes hπ hz hcharge hturn hrep mass B hB hrows
  letI (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :
      IsFiniteMeasure (rows 1 l).variation :=
    nativePositionColumnRowsT_variation_finite_of_noncontactMass labels D g w j L κ ρ hκ hρ U x
      (hrows.trans_lt hB) l
  have hd := nativeDivisor_ne_zero_of_stepRatio_le D g (j+1) (hz.trans (by norm_num))
  exact (nativePositionColumnRowsT_mass_le_of_transferReads labels D g w j L hL κ ρ η hκ hρ hη
    U x hmodes hπ hd hcharge hturn hrep).trans (mul_le_mul' le_rfl hrows)

/-- Fix the working degree weight and activity ceiling before the depth,
simultaneously for the carry, unary and rooted connected budgets. -/
theorem nativeColumn_exists_uniform_reserves
    {Γ θ cost : ℝ} (hΓ : 1 ≤ Γ) (hθ : 0 < θ) (hc : 0 ≤ cost) :
    ∃ ρ e : ℝ, 0 < ρ ∧ 0 < e ∧
      20 * Real.sqrt Γ ≤ ρ ∧ θ * e ≤ 1/2 ∧
      512 * Γ / (((24/25 : ℝ) * ρ)^2) * cost ≤ 3/100 ∧ 64*cost*θ*e ≤ 3/100 := by
  let N := 512 * Γ * cost
  let ρ := max (20 * Real.sqrt Γ) ((25/24) * Real.sqrt ((100/3) * N + 1))
  let e := min (1/(2*θ)) ((3/100)/(64*cost*θ + 1))
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hρ : 0 < ρ := (by positivity : 0 < (25/24 : ℝ) * Real.sqrt ((100/3)*N+1)).trans_le
    (le_max_right ..)
  have hA : 0 < (24/25 : ℝ)*ρ := by positivity
  have hsq : (100/3 : ℝ)*N + 1 ≤ ((24/25 : ℝ)*ρ)^2 := by
    have h := le_max_right (20 * Real.sqrt Γ) ((25/24) * Real.sqrt ((100/3)*N+1))
    change _ ≤ ρ at h
    have hs : Real.sqrt ((100/3)*N+1) ≤ (24/25 : ℝ)*ρ := by linarith
    simpa only [Real.sq_sqrt (by positivity : 0 ≤ (100/3 : ℝ)*N+1)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  refine ⟨ρ, e, hρ, lt_min (by positivity) (by positivity),
    le_max_left .., ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (min_le_left (1/(2*θ)) ((3/100)/(64*cost*θ+1))) hθ.le
    have hEq : θ * (1 / (2 * θ)) = 1/2 := by field_simp
    exact h.trans_eq hEq
  · rw [div_mul_eq_mul_div]
    change N / ((24/25 : ℝ)*ρ)^2 ≤ 3/100
    exact (div_le_iff₀ (sq_pos_of_pos hA)).mpr (by linarith)
  · have hx : 0 < 64*cost*θ + 1 := by positivity
    have he : 0 ≤ e := le_of_lt (lt_min (by positivity) (by positivity))
    have h := (le_div_iff₀ hx).mp (min_le_right (1/(2*θ)) ((3/100)/(64*cost*θ+1)))
    change e * (64*cost*θ + 1) ≤ 3/100 at h
    linarith only [he, h, show e * (64*cost*θ + 1) = 64*cost*θ*e + e by ring]

/-- The four shell modes and an arbitrarily small positive corner fraction
are available eventually at each fixed depth. -/
theorem eventually_nativeColumn_cornerGuards
    (D : AdaptedInfraredCutoffData) (j : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧
      1 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L) ∧
      (∀ n ∈ ({(0,0), (-1,0), (0,-1), (-1,-1)} : Finset (ℤ × ℤ)),
        n ∈ irModes (packet7InitialRadius D) L ∧
          planeNorm (adaptedMode L n) ≤ packet7InitialRadius D / 2^(j+1)) ∧
      Real.pi / ((packet7InitialRadius D / 2) * L) ≤ η * (((2 : ℝ)^j)⁻¹/2) := by
  let R := ((2 : ℝ)^j)⁻¹
  have hc := (packet7C3_selectedTopCarrier D).1
  have hR : 0 < R := by positivity
  have hm : Tendsto (fun L : ℝ => R * ((packet7InitialRadius D / 2) * L)) atTop atTop :=
    Tendsto.const_mul_atTop hR (Tendsto.const_mul_atTop hc tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hm.eventually_gt_atTop 1,
    hm.eventually_ge_atTop (2 * Real.pi / η),
    eventually_nativeMarkedContactModes_in_lowShell D (j+1)
      {(0,0), (-1,0), (0,-1), (-1,-1)}] with L hL hside hmesh hmodes
  have hT := mul_pos hc hL
  have hp := (div_le_iff₀ hη).mp hmesh
  refine ⟨hL, hside, hmodes, (div_le_iff₀ hT).mpr ?_⟩
  change Real.pi ≤ η * (R / 2) * ((packet7InitialRadius D / 2) * L)
  linarith only [hp, show η * (R / 2) * ((packet7InitialRadius D / 2) * L) =
    (R * ((packet7InitialRadius D / 2) * L) * η) / 2 by ring]

/-- A depth-independent shell rate propagates mass through a fixed-depth
native remainder iterate. The period threshold can be chosen at the
receiving depth, since the induction combines only finitely many eventual
conditions. The same statement accepts either a birth seed or the UV seed. -/
theorem nativeRemainderEvolution_eventually_of_rowStep
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (birth : ℕ)
    (seed : (L : ℝ) → Alg (irDim (packet7InitialRadius D) L))
    (rep : (L : ℝ) → ℕ → Alg (irDim (packet7InitialRadius D) L) → ℝ≥0∞ → Prop)
    (θ M : ℝ≥0∞)
    (hseed : ∀ᶠ L : ℝ in atTop, rep L birth (seed L) M)
    (hstep : ∀ j, birth ≤ j → ∀ᶠ L : ℝ in atTop, ∀ x m,
      rep L j x m → rep L (j+1) (nativeReceivingRemainder D g w L j x) (θ * m))
    (j : ℕ) (hj : birth ≤ j) :
    ∀ᶠ L : ℝ in atTop, rep L j
      (sourceRemainderEvolution (nativeReceivingRemainder D g w L) birth j (seed L))
      (θ ^ (j-birth) * M) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction n with
  | zero =>
    simpa [sourceRemainderEvolution_self] using hseed
  | succ n ih =>
    have hn : birth ≤ birth + n := Nat.le_add_right _ _
    filter_upwards [ih, hstep (birth+n) hn] with L hprev hnext
    rw [Nat.add_succ, sourceRemainderEvolution, ite_eq_left hn, LinearMap.comp_apply]
    rw [show birth + n + 1 - birth = (birth + n - birth) + 1 by omega, pow_succ', mul_assoc]
    exact hnext _ _ hprev

end TiltedIsing.Impl.Reference.Packet7R1
