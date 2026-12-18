-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedSeminorm
public import TiltedIsing.Impl.Reference.GMT17PureLocalScaleGram
import Mathlib.Tactic

/-! # The covariance constant of the shell covariance 

The first constant after the chart `D` in the order of the constants: the position-space size of
the shell covariance `C_j` (`j` the stage, `s = 2^{-j}`) in the units of the jets of the transfer
words (`nativeOrdinaryOccurrenceJet`). The jet of a leg at `x` has the components
`(T²)⁻¹ a⁻¹ exp(phase_k(±x))`, `T = (c/2) L`, `a⁻¹ = √((c/2)³ √Δ)`, on the generators of the modes
`k` of the matching chirality; the shell covariance is diagonal in the modes, with weights
`g_i = L² f̃_j(p_i)/D̄_ω(M p_i)` (`stagedShellCov`).

* `stagedShellCov_sum_norm_le`: `Σ_i ‖g_i‖ ≤ 2 L⁴ Γ 2^{-j}`, `Γ = 192 c/(π² √Δ)`, for `‖z‖ ≤ 1/2`
 (from `sum_norm_shellMultiplier_le_scale`, Gawedzki--Kupiainen 1985, Brydges 1984 style mode
 counting of the shell, already in the repository);
* `stagedJetUnit_sq`: `‖(T²)⁻¹ a⁻¹‖² = 2 √Δ/(c L⁴)`;
* `stagedCovConst = 768/π²` and `stagedShellCov_weight_le`: the covariance weight
 `Σ_i ‖g_i‖ ‖(T²)⁻¹ a⁻¹‖² ≤ A s`, `A = 768/π²`, an absolute constant (the chart cancels);
* `stagedJet_normSq_le`: the same with `d` coordinate derivatives on the leg,
 `≤ A 4^d s^{1+2d}`;
* `stagedCovPair_jets_le`: the position-space sup bound `‖C_j(x,y)‖ ≤ A s (2 s)^{d+d'}` of the
 contraction of two jets with `d, d'` derivatives (`norm_stagedCovPair_le`, Cauchy--Schwarz).

All statements hold for every window and every `j`, uniformly (`A` depends on nothing). -/

@[expose] public section

open Filter TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- The shell covariance `C_j` of the window: the diagonal covariance of the partial Gaussian
integration at stage `j` with scalar ratio `z` (the argument of `partialWick` in
`stagedFreeStep`). -/
def stagedShellCov (w : Window) (j : ℕ) (z : ℂ) : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ :=
  (packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) w.L j z

/-- The `ℓ¹` norm of the shell covariance of a parameter record is `O(L⁴ 2^{-j})`, uniformly in
`L`, `j`, `z` (PROVEN, premise `‖z‖ ≤ 1/2`). -/
theorem shellCovariance_sum_norm_le (P : GMT20Parameters) {c L : ℝ} (hc0 : 0 < c) (hL : 0 < L)
    (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ∑ i, ‖P.shellCovariance c L j z i‖ ≤
      2 * L ^ 4 * (192 * c / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ j) := by
  classical
  have hconv : ∀ p : IRPair c L, ‖P.shellCovariance c L j z (irEquiv c L p)‖ =
      L ^ 2 * ‖P.shellMultiplier c j z p.2 (adaptedMode L p.1.1)‖ := by
    intro p
    simp only [GMT20Parameters.shellCovariance, Equiv.symm_apply_apply,
      GMT20Parameters.shellMultiplier, norm_div, norm_mul]
    rw [show (P.modeMomentum L p.1.1) = P.chart (adaptedMode L p.1.1) from rfl]
    simp [norm_pow, Complex.norm_real, abs_of_pos hL, mul_div_assoc]
  rw [← (irEquiv c L).sum_comp]
  simp_rw [hconv]
  rw [Fintype.sum_prod_type_right]
  have hω : ∀ ω : ℤˣ, ∑ n : {n // n ∈ irModes c L},
      L ^ 2 * ‖P.shellMultiplier c j z ω (adaptedMode L n.1)‖ ≤
        L ^ 4 * (192 * c / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ j) := by
    intro ω
    rw [← Finset.mul_sum, Finset.sum_coe_sort (irModes c L)
      (fun n => ‖P.shellMultiplier c j z ω (adaptedMode L n)‖)]
    have h := P.sum_norm_shellMultiplier_le_scale c hc0 hL j hz ω
    have h2 : ∑ n ∈ irModes c L, ‖P.shellMultiplier c j z ω (adaptedMode L n)‖ ≤
        L ^ 2 * (192 * c / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ j) := by
      rw [inv_mul_le_iff₀ (by positivity)] at h
      exact h
    calc L ^ 2 * ∑ n ∈ irModes c L, ‖P.shellMultiplier c j z ω (adaptedMode L n)‖
        ≤ L ^ 2 * (L ^ 2 * (192 * c / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ j)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  calc _ ≤ ∑ _ω : ℤˣ, L ^ 4 * (192 * c / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ j) :=
        Finset.sum_le_sum fun ω _ => hω ω
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_units_int, nsmul_eq_mul]
        push_cast; ring

/-- The `ℓ¹` norm of the shell covariance of the window (PROVEN, premise `‖z‖ ≤ 1/2`). -/
theorem stagedShellCov_sum_norm_le (w : Window) (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ∑ i, ‖stagedShellCov w j z i‖ ≤
      2 * w.L ^ 4 * (192 * packet7InitialRadius w.D /
        (Real.pi ^ 2 * (packet7C3Parameters w.D).sqrtDisc) / 2 ^ j) :=
  shellCovariance_sum_norm_le (packet7C3Parameters w.D) (packet7InitialRadius_pos w.D) w.pos j hz

/-- The modulus `‖(T²)⁻¹ a⁻¹‖` of the jet coefficient, before the mode phases. -/
def stagedJetUnit (w : Window) : ℝ :=
  (stagedTorus w ^ 2)⁻¹ *
    Real.sqrt ((packet7InitialRadius w.D / 2) ^ 3 * (packet7C3Parameters w.D).sqrtDisc)

theorem norm_stagedJetUnit (w : Window) :
    ‖((stagedTorus w : ℂ) ^ 2)⁻¹‖ * ‖(stagedFieldUnit w)⁻¹‖ = stagedJetUnit w := by
  have hT : 0 < stagedTorus w :=
    mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  have hs := (packet7C3Parameters w.D).sqrtDisc_pos
  have hh := packet7InitialRadius_half_pos w.D
  simp only [stagedFieldUnit, stagedJetUnit, inv_inv, norm_inv, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hT, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem stagedJetUnit_sq (w : Window) :
    stagedJetUnit w ^ 2 =
      2 * (packet7C3Parameters w.D).sqrtDisc / (packet7InitialRadius w.D * w.L ^ 4) := by
  have hs := (packet7C3Parameters w.D).sqrtDisc_pos
  have hh := packet7InitialRadius_half_pos w.D
  have hL := w.pos
  have hc := packet7InitialRadius_pos w.D
  unfold stagedJetUnit
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  simp only [stagedTorus]
  field_simp

/-- The covariance constant `A = 768/π²` (an absolute constant: the chart cancels). -/
def stagedCovConst : ℝ := 768 / Real.pi ^ 2

theorem stagedCovConst_pos : 0 < stagedCovConst := by
  unfold stagedCovConst; positivity

/-- **The covariance constant** (PROVEN, premise `‖z‖ ≤ 1/2`): the shell covariance weighted by
the squared modulus of the jet coefficient has `ℓ¹` mass at most `A s`, `s = 2^{-j}`, uniformly in
the window and in `j`: `Σ_i ‖g_i‖ ‖(T²)⁻¹ a⁻¹‖² ≤ A s`. -/
theorem stagedShellCov_weight_le (w : Window) (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    (∑ i, ‖stagedShellCov w j z i‖) * stagedJetUnit w ^ 2 ≤ stagedCovConst * stagedScale j := by
  have hs := (packet7C3Parameters w.D).sqrtDisc_pos
  have hL := w.pos
  have hc := packet7InitialRadius_pos w.D
  have h1 := stagedShellCov_sum_norm_le w j hz
  rw [stagedJetUnit_sq]
  calc _ ≤ (2 * w.L ^ 4 * (192 * packet7InitialRadius w.D /
        (Real.pi ^ 2 * (packet7C3Parameters w.D).sqrtDisc) / 2 ^ j)) *
        (2 * (packet7C3Parameters w.D).sqrtDisc / (packet7InitialRadius w.D * w.L ^ 4)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = stagedCovConst * stagedScale j := by
        unfold stagedCovConst stagedScale
        field_simp
        ring

/-! ### Jets: the component bound and the momentum support -/

theorem norm_exp_rawPhase (T : ℝ) (k : ℤ × ℤ) (y : ℝ × ℝ) :
    ‖Complex.exp (referenceDensityTorusRawFourierPhase T k y)‖ = 1 := by
  unfold referenceDensityTorusRawFourierPhase
  rw [Complex.norm_exp]
  simp

theorem norm_list_prod_map_le {α : Type*} (l : List α) (φ : α → ℂ) (b : ℝ)
    (h : ∀ v ∈ l, ‖φ v‖ ≤ b) : ‖(l.map φ).prod‖ ≤ b ^ l.length := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have h1 := h v (by simp)
    have h2 := ih (fun u hu => h u (by simp [hu]))
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, norm_mul]
    calc ‖φ v‖ * ‖(l.map φ).prod‖ ≤ b * b ^ l.length :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = b ^ l.length * b := mul_comm _ _

/-- **The component bound of a jet** (PROVEN): every component of the jet of a leg is at most
`‖(T²)⁻¹‖ ‖a⁻¹‖ b^{|dirs|}` when every derivative direction contributes a phase factor of modulus
at most `b` at the mode of the component. -/
theorem norm_jet_phiIdx_le (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (dirs : List (ℝ × ℝ))
    (x : ℝ × ℝ) (i : Fin (irDim c L)) (p : Bool) (b : ℝ)
    (hb : ∀ v ∈ dirs, ‖referenceDensityTorusRawFourierPhase T ((irEquiv c L).symm i).1.val
      (if β.2 then v else -v)‖ ≤ b) :
    ‖nativeOrdinaryOccurrenceJet c L T a β dirs x (phiIdx i p)‖ ≤
      ‖((T : ℂ) ^ 2)⁻¹‖ * ‖a⁻¹‖ * b ^ dirs.length := by
  classical
  have hprod := norm_list_prod_map_le dirs
    (fun v => referenceDensityTorusRawFourierPhase T ((irEquiv c L).symm i).1.val
      (if β.2 then v else -v)) b hb
  have hnn : 0 ≤ ‖((T : ℂ) ^ 2)⁻¹‖ * ‖a⁻¹‖ := by positivity
  have hbl : 0 ≤ b ^ dirs.length := (norm_nonneg _).trans hprod
  have hR : 0 ≤ ‖((T : ℂ) ^ 2)⁻¹‖ * ‖a⁻¹‖ * b ^ dirs.length := mul_nonneg hnn hbl
  simp only [nativeOrdinaryOccurrenceJet, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hp : p = !β.2
  · subst hp
    rw [Finset.sum_eq_single ((irEquiv c L).symm i)]
    · simp only [Pi.single_eq_same, Equiv.apply_symm_apply, mul_one]
      by_cases hch : decide (((irEquiv c L).symm i).2 = 1) = β.1
      · have hσ : ‖(if β.2 then -a⁻¹ else a⁻¹)‖ = ‖a⁻¹‖ := by split_ifs <;> simp
        rw [if_pos hch, norm_mul, norm_mul, norm_mul, norm_exp_rawPhase, mul_one, hσ]
        calc _ ≤ ‖((T : ℂ) ^ 2)⁻¹‖ * b ^ dirs.length * ‖a⁻¹‖ := by gcongr
          _ = _ := by ring
      · rw [if_neg hch, zero_mul, norm_zero]
        exact hR
    · intro j' _ hj'
      have hne : phiIdx (irEquiv c L ((irEquiv c L).symm i)) (!β.2) ≠
          phiIdx (irEquiv c L j') (!β.2) := by
        intro h
        rw [phiIdx_inj] at h
        exact hj' ((irEquiv c L).injective h.1).symm
      rw [Equiv.apply_symm_apply] at hne
      rw [Pi.single_eq_of_ne hne, mul_zero, mul_zero]
    · simp
  · have hz : ∀ j' : IRPair c L, (Pi.single (phiIdx (irEquiv c L j') (!β.2)) (1 : ℂ) :
        Gen (irDim c L)) (phiIdx i p) = 0 := by
      intro j'
      refine Pi.single_eq_of_ne ?_ _
      intro h
      rw [phiIdx_inj] at h
      exact hp h.2
    simp only [hz, mul_zero, Finset.sum_const_zero, norm_zero]
    exact hR

/-- **The momentum support of the shell** (PROVEN): a mode with nonzero shell covariance has
`2^j |p_n| < c`. -/
theorem shellCovariance_ne_zero_lt (P : GMT20Parameters) {c L : ℝ} (hc : 0 < c) (j : ℕ) (z : ℂ)
    (i : Fin (irDim c L)) (hi : P.shellCovariance c L j z i ≠ 0) :
    2 ^ j * planeNorm (adaptedMode L ((irEquiv c L).symm i).1.1) < c := by
  by_contra hge
  push Not at hge
  apply hi
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have hsh : P.irShell c j (adaptedMode L ((irEquiv c L).symm i).1.1) = 0 := by
    rw [P.irShell_scale c j]
    apply P.irShell_zero_eq_zero_of_le c hc
    rw [planeNorm_smul, abs_of_pos h2j]
    exact hge
  simp [GMT20Parameters.shellCovariance, GMT20Parameters.absorbedShell, hsh]

/-- A unit-direction phase of a mode has modulus at most `(2/c) |p_n|` (PROVEN; `T = (c/2) L`). -/
theorem norm_rawPhase_unit_le {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (k : ℤ × ℤ) (v : ℝ × ℝ)
    (hv : v = (1, 0) ∨ v = (0, 1)) (b : Bool) :
    ‖referenceDensityTorusRawFourierPhase (c / 2 * L) k (if b then v else -v)‖ ≤
      2 / c * planeNorm (adaptedMode L k) := by
  have hT : 0 < c / 2 * L := by positivity
  have hp : referenceDensityShellMomentum (c / 2 * L) k =
      (2 * Real.pi / (c / 2 * L)) • ((k.1 : ℝ) + 1 / 2, (k.2 : ℝ) + 1 / 2) := rfl
  have hfac : 2 * Real.pi / (c / 2 * L) = 2 / c * (2 * Real.pi / L) := by field_simp
  have hnorm : ∀ y : ℝ × ℝ, ‖referenceDensityTorusRawFourierPhase (c / 2 * L) k y‖ =
      |(referenceDensityShellMomentum (c / 2 * L) k).1 * y.1 +
        (referenceDensityShellMomentum (c / 2 * L) k).2 * y.2| := by
    intro y
    unfold referenceDensityTorusRawFourierPhase
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simp
  have h1 : ‖(2 : ℝ) / c * (2 * Real.pi / L) * |(k.1 : ℝ) + 1 / 2|‖ =
      2 / c * |(2 * Real.pi / L * ((k.1 : ℝ) + 1 / 2))| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / L), Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    ring
  have hb1 : |(referenceDensityShellMomentum (c / 2 * L) k).1| ≤
      2 / c * planeNorm (adaptedMode L k) := by
    rw [hp]
    simp only [Prod.smul_fst, smul_eq_mul, hfac, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 / c * (2 * Real.pi / L))]
    calc 2 / c * (2 * Real.pi / L) * |(k.1 : ℝ) + 1 / 2|
        = 2 / c * |(2 * Real.pi / L * ((k.1 : ℝ) + 1 / 2))| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / L)]; ring
      _ ≤ 2 / c * planeNorm (adaptedMode L k) := by
          gcongr
          exact abs_fst_le_planeNorm (adaptedMode L k)
  have hb2 : |(referenceDensityShellMomentum (c / 2 * L) k).2| ≤
      2 / c * planeNorm (adaptedMode L k) := by
    rw [hp]
    simp only [Prod.smul_snd, smul_eq_mul, hfac, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 / c * (2 * Real.pi / L))]
    calc 2 / c * (2 * Real.pi / L) * |(k.2 : ℝ) + 1 / 2|
        = 2 / c * |(2 * Real.pi / L * ((k.2 : ℝ) + 1 / 2))| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / L)]; ring
      _ ≤ 2 / c * planeNorm (adaptedMode L k) := by
          gcongr
          exact abs_snd_le_planeNorm (adaptedMode L k)
  rw [hnorm]
  rcases hv with rfl | rfl <;> cases b <;> simpa using by first | exact hb1 | exact hb2

/-- **The jet bound with derivatives** (PROVEN, premise `‖z‖ ≤ 1/2`): the shell covariance
weighted by the squared moduli of the components of a jet with coordinate derivative directions
`dirs` has mass at most `A s (2 s)^{2 |dirs|}`. -/
theorem stagedJet_normSq_le (w : Window) (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (β : Bool × Bool)
    (dirs : List (ℝ × ℝ)) (hd : ∀ v ∈ dirs, v = (1, 0) ∨ v = (0, 1)) (x : ℝ × ℝ) (p : Bool) :
    ∑ i, ‖stagedShellCov w j z i‖ * ‖stagedJet w β dirs x (phiIdx i p)‖ ^ 2 ≤
      stagedCovConst * stagedScale j * (2 * stagedScale j) ^ (2 * dirs.length) := by
  have hc := packet7InitialRadius_pos w.D
  have hL := w.pos
  have hs0 := stagedScale_pos j
  have hbase := stagedShellCov_weight_le w j hz
  have hterm : ∀ i, ‖stagedShellCov w j z i‖ * ‖stagedJet w β dirs x (phiIdx i p)‖ ^ 2 ≤
      ‖stagedShellCov w j z i‖ * (stagedJetUnit w * (2 * stagedScale j) ^ dirs.length) ^ 2 := by
    intro i
    by_cases hi : stagedShellCov w j z i = 0
    · simp [hi]
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hsupp := shellCovariance_ne_zero_lt (packet7C3Parameters w.D) hc j z i hi
      have hb : ∀ v ∈ dirs, ‖referenceDensityTorusRawFourierPhase (stagedTorus w)
          ((irEquiv (packet7InitialRadius w.D) w.L).symm i).1.val (if β.2 then v else -v)‖ ≤
          2 * stagedScale j := by
        intro v hv
        refine (norm_rawPhase_unit_le hc hL _ v (hd v hv) β.2).trans ?_
        have hlt : planeNorm (adaptedMode w.L
            ((irEquiv (packet7InitialRadius w.D) w.L).symm i).1.1) <
            packet7InitialRadius w.D / 2 ^ j := by
          rw [lt_div_iff₀ (by positivity)]; linarith
        calc 2 / packet7InitialRadius w.D * planeNorm (adaptedMode w.L
              ((irEquiv (packet7InitialRadius w.D) w.L).symm i).1.1)
            ≤ 2 / packet7InitialRadius w.D * (packet7InitialRadius w.D / 2 ^ j) := by
              gcongr
          _ = 2 * stagedScale j := by
              unfold stagedScale; field_simp
      have h := norm_jet_phiIdx_le (packet7InitialRadius w.D) w.L (stagedTorus w)
        (stagedFieldUnit w) β dirs x i p _ hb
      rw [norm_stagedJetUnit] at h
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
  calc _ ≤ ∑ i, ‖stagedShellCov w j z i‖ *
        (stagedJetUnit w * (2 * stagedScale j) ^ dirs.length) ^ 2 :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = ((∑ i, ‖stagedShellCov w j z i‖) * stagedJetUnit w ^ 2) *
        (2 * stagedScale j) ^ (2 * dirs.length) := by
        rw [← Finset.sum_mul]; rw [mul_pow, ← pow_mul]; ring
    _ ≤ (stagedCovConst * stagedScale j) * (2 * stagedScale j) ^ (2 * dirs.length) := by
        gcongr

/-- The contraction of two jets by the diagonal covariance `g`: the position-space covariance
`Σ_a g_a J(φ^-_a) J'(φ^+_a)` of the Wick pairing of a `φ^-`-component of `J` with a
`φ^+`-component of `J'`. -/
def stagedCovPair {m : ℕ} (g : Fin m → ℂ) (J J' : Gen m) : ℂ :=
  ∑ i, g i * J (phiIdx i false) * J' (phiIdx i true)

/-- Cauchy--Schwarz for the contraction of two jets (PROVEN). -/
theorem norm_stagedCovPair_le {m : ℕ} (g : Fin m → ℂ) (J J' : Gen m) :
    ‖stagedCovPair g J J'‖ ≤
      Real.sqrt (∑ i, ‖g i‖ * ‖J (phiIdx i false)‖ ^ 2) *
        Real.sqrt (∑ i, ‖g i‖ * ‖J' (phiIdx i true)‖ ^ 2) := by
  unfold stagedCovPair
  refine (norm_sum_le _ _).trans ?_
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => Real.sqrt ‖g i‖ * ‖J (phiIdx i false)‖)
    (fun i => Real.sqrt ‖g i‖ * ‖J' (phiIdx i true)‖)
  have e1 : ∀ i, (Real.sqrt ‖g i‖ * ‖J (phiIdx i false)‖) ^ 2 =
      ‖g i‖ * ‖J (phiIdx i false)‖ ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
  have e2 : ∀ i, (Real.sqrt ‖g i‖ * ‖J' (phiIdx i true)‖) ^ 2 =
      ‖g i‖ * ‖J' (phiIdx i true)‖ ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
  simp only [e1, e2] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_mul, norm_mul]
  have : ‖g i‖ = Real.sqrt ‖g i‖ * Real.sqrt ‖g i‖ :=
    (Real.mul_self_sqrt (norm_nonneg _)).symm
  nth_rewrite 1 [this]
  ring

/-- **The position-space sup bound of the shell covariance** (PROVEN, premise `‖z‖ ≤ 1/2`):
for every window, every `j`, every pair of leg positions `x, y` and colours, and derivative
directions `dirs, dirs'` among the coordinate directions,
`‖C_j(x,y)‖ ≤ A s (2s)^{|dirs|+|dirs'|}`, `s = 2^{-j}`, `A = 768/π²` (`stagedCovConst`). -/
theorem stagedCovPair_jets_le (w : Window) (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    (β β' : Bool × Bool) (dirs dirs' : List (ℝ × ℝ))
    (hd : ∀ v ∈ dirs, v = (1, 0) ∨ v = (0, 1)) (hd' : ∀ v ∈ dirs', v = (1, 0) ∨ v = (0, 1))
    (x y : ℝ × ℝ) :
    ‖stagedCovPair (stagedShellCov w j z) (stagedJet w β dirs x) (stagedJet w β' dirs' y)‖ ≤
      stagedCovConst * stagedScale j * (2 * stagedScale j) ^ (dirs.length + dirs'.length) := by
  have hA := stagedCovConst_pos
  have hs0 := stagedScale_pos j
  refine (norm_stagedCovPair_le _ _ _).trans ?_
  have h1 := stagedJet_normSq_le w j hz β dirs hd x false
  have h2 := stagedJet_normSq_le w j hz β' dirs' hd' y true
  have hsq : ∀ (d : ℕ) (X : ℝ), X ≤ stagedCovConst * stagedScale j * (2 * stagedScale j) ^ (2 * d) →
      Real.sqrt X ≤ Real.sqrt (stagedCovConst * stagedScale j) * (2 * stagedScale j) ^ d := by
    intro d X hX
    calc Real.sqrt X ≤ Real.sqrt (stagedCovConst * stagedScale j * (2 * stagedScale j) ^ (2 * d)) :=
          Real.sqrt_le_sqrt hX
      _ = _ := by
          rw [Real.sqrt_mul (by positivity), pow_mul', Real.sqrt_sq (by positivity)]
  calc _ ≤ (Real.sqrt (stagedCovConst * stagedScale j) * (2 * stagedScale j) ^ dirs.length) *
        (Real.sqrt (stagedCovConst * stagedScale j) * (2 * stagedScale j) ^ dirs'.length) :=
        mul_le_mul (hsq _ _ h1) (hsq _ _ h2) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
        have := Real.mul_self_sqrt (by positivity : 0 ≤ stagedCovConst * stagedScale j)
        rw [pow_add]
        calc _ = (Real.sqrt (stagedCovConst * stagedScale j) *
              Real.sqrt (stagedCovConst * stagedScale j)) *
              ((2 * stagedScale j) ^ dirs.length * (2 * stagedScale j) ^ dirs'.length) := by ring
          _ = _ := by rw [this]

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
