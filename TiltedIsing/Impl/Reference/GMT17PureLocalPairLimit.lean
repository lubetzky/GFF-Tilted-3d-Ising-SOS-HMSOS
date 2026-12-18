-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalPairIntegrand
import Mathlib.Tactic

/-!
# The two-point readouts of the first effective potential converge as `L → ∞`

Clause (i) of the construction lemma at the first step, for the two-point readouts:
for small `|t|` the finite-volume two-point kernels `ŵ^{(1)}_{2,ω}(p_n)` of
`V^{(1)} = pureLocalPotential c0 t 1` at the four minimal modes converge as `L → ∞`; hence so does
the value readout `ν_ω` of `finiteLocalValues`.

Proof (GMT20 App. B, A. Giuliani, V. Mastropietro, F. L. Toninelli, arXiv:1904.07526, for the
method; GMT17 §6.1, arXiv:1406.7710, for the tree expansion):

1. The readout is the connected series `Σ_n firstReadoutTerm n`, dominated by `e²ρⁿ` uniformly in
 `L` (`GMT17PureLocalFirstReadout`);
2. each order is, by translation invariance, the rooted Riemann sum
 `(t^{r+1}/(r+1)!) (L/N)^{2r} Σ_{τ'} f_L(y_{τ'})` on a grid of mesh `L/N ≤ 1/L`
 (`firstReadoutTerm_pair_eq`);
3. The rooted integrand has the volume-uniform majorant `K(1+‖y‖)^{-(2r+1)}` and converges
 continuously (`GMT17PureLocalPairIntegrand`), so each order converges to
 `(t^{r+1}/(r+1)!) ∫ f_∞` (`tendsto_gridSum`);
4. Tannery's theorem (`tendsto_of_tsum_termwise`).

## Statement

* `firstReadoutTerm_pair_eq` (PROVEN): for `L ≥ 1`, the rooted Riemann-sum form of the order-`(r+1)`
 readout term of the two-point coordinate at `(n, ω)`, on the grid of size `limitGridSize c0 L`.
* `tendsto_firstReadoutTerm_pair` (PROVEN, premise `0 < c₀`): for every minimal mode `m`, chirality
 `ω`, history value `t` and order `n`, the readout term converges as `L → ∞`.
* `tendsto_twoPointKernel_pureLocalPotential_one` (PROVEN, premise `0 < c₀`): one `ε > 0` such that
 for `|t| < ε`, every minimal mode `m` and chirality `ω`, `twoPointKernel c0 L (V^{(1)} L) m ω`
 converges as `L → ∞`.
* `tendsto_nu_pureLocalPotential_one` (PROVEN, premise `0 < c₀`): the same `ε`; the value readout
 `(finiteLocalValues c0 L (V^{(1)} L)).nu ω` converges. This is the first conjunct of
 `LocalValuesConverge c0 (P.pureLocalPotential c0 t 1)`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-! ### The grid used for the limit -/

/-- The sample size used for the limit: exact sampling of the infrared modes and mesh `≤ 1/L`. -/
noncomputable def limitGridSize (L : ℝ) : ℕ := 4 * (irBoxRadius c0 L).toNat + ⌈L ^ 2⌉₊ + 1

theorem limitGridSize_pos (L : ℝ) : 0 < limitGridSize c0 L := by
  unfold limitGridSize; omega

theorem limitGridSize_modes (L : ℝ) :
    ∀ n ∈ irModes c0 L, 4 * |n.1| < limitGridSize c0 L ∧ 4 * |n.2| < limitGridSize c0 L := by
  intro n hn
  unfold irModes at hn
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hn
  obtain ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, -⟩ := hn
  have hR := Int.self_le_toNat (irBoxRadius c0 L)
  unfold limitGridSize
  constructor
  · push_cast
    rcases abs_cases n.1 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
  · push_cast
    rcases abs_cases n.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega

theorem limitGridSize_mesh_le {L : ℝ} (hL : 1 ≤ L) : L / limitGridSize c0 L ≤ 1 / L := by
  have hL0 : 0 < L := by linarith
  have hN : (L ^ 2 : ℝ) ≤ limitGridSize c0 L := by
    unfold limitGridSize
    have := Nat.le_ceil (L ^ 2)
    push_cast
    linarith [(by positivity : (0 : ℝ) ≤ ((irBoxRadius c0 L).toNat : ℝ))]
  rw [div_le_div_iff₀ (by exact_mod_cast limitGridSize_pos c0 L) hL0]
  nlinarith

theorem tendsto_limitGridSize_mesh : Tendsto (fun L => L / limitGridSize c0 L) atTop (𝓝 0) := by
  have hinv : Tendsto (fun L : ℝ => 1 / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ hinv
  · filter_upwards [eventually_ge_atTop 0] with L hL
    exact div_nonneg hL (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with L hL
    exact limitGridSize_mesh_le c0 hL

theorem tendsto_adaptedMode (m : ℤ × ℤ) : Tendsto (fun L => adaptedMode L m) atTop (𝓝 0) := by
  have h : ∀ a : ℝ, Tendsto (fun L : ℝ => 2 * Real.pi / L * a) atTop (𝓝 0) := by
    intro a
    have := (tendsto_const_nhds (x := 2 * Real.pi)).div_atTop (tendsto_id (α := ℝ))
    simpa using this.mul_const a
  exact (h _).prodMk_nhds (h _)

theorem eventually_minimalMode_mem (hc : 0 < c0) {m : ℤ × ℤ}
    (hm : m = (0, 0) ∨ m = (-1, 0) ∨ m = (0, -1) ∨ m = (-1, -1)) :
    ∀ᶠ L in atTop, m ∈ irModes c0 L := by
  have hlim : Tendsto (fun L : ℝ => 2 * (Real.pi / L) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => Real.pi / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (h1.pow 2).const_mul 2
  filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c0 ^ 2)),
    eventually_gt_atTop 0] with L hL hL0
  exact minimalModes_mem c0 hL0 hc hL m hm

/-! ### The rooted form of one order -/

/-- **The rooted Riemann-sum form of one readout order** (PROVEN). -/
theorem firstReadoutTerm_pair_eq (t : ℝ) {L : ℝ} (hL : 1 ≤ L) (r : ℕ)
    (n : {n // n ∈ irModes c0 L}) (w : ℤˣ) :
    P.firstReadoutTerm c0 t L (pairSet (irEquiv c0 L (n, w))) (r + 1) =
      ((t : ℂ) ^ (r + 1) * (((r + 1).factorial : ℂ))⁻¹) *
        (((L / limitGridSize c0 L : ℝ) : ℂ) ^ (2 * r) *
          ∑ τ' : Fin r → Fin (limitGridSize c0 L) × Fin (limitGridSize c0 L),
            pairIntegrand r w (fun w => P.positionPropagator c0 L 0 0 w) (adaptedMode L n.1)
              (gridTuple L (limitGridSize c0 L) τ')) := by
  set N := limitGridSize c0 L with hNdef
  have hN0 : 0 < N := limitGridSize_pos c0 L
  have hL0 : L ≠ 0 := by positivity
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL0
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  set T := pairSet (irEquiv c0 L (n, w))
  have hroot := P.sum_coord_tupleCumulant_eq_rooted c0 hL0 hN0 r T
    (fun a => prod_modePhase_pairSet c0 N a n w) (gridCentre N hN0)
  have hcell : ∀ τ' : Fin r → Fin N × Fin N, (monomialBasis _).coord T
      (gaussianCovarianceJointCumulant (P.probeCovariance c0 L N)
        (fun i => probeVertex c0 L N ((Fin.cons (gridCentre N hN0) τ' :
          Fin (r + 1) → Fin N × Fin N) i))) =
      (((L : ℂ) ^ 2) ^ 2)⁻¹ * pairIntegrand r w (fun w => P.positionPropagator c0 L 0 0 w)
        (adaptedMode L n.1) (gridTuple L N τ') := by
    intro τ'
    rw [← P.coord_rootedCumulant_pair c0 hL0 hN0 r τ' n w, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  unfold firstReadoutTerm firstCumulant
  rw [P.pureLocalCumulant_zero_eq_probe c0 t hL0 hN0 (limitGridSize_modes c0 L) (r + 1),
    probeExponent, cumulant_const_smul_sum, map_smul, map_sum, smul_eq_mul, hroot,
    Finset.sum_congr rfl fun τ' _ => hcell τ', ← Finset.mul_sum, pairSet_card]
  push_cast
  field_simp
  have hX : (L : ℂ) ^ 2 = ((L : ℂ) / N) ^ 2 * (N : ℂ) ^ 2 := by field_simp
  have hX2 : (L : ℂ) ^ 2 * t / (N : ℂ) ^ 2 = ((L : ℂ) / N) ^ 2 * t := by field_simp
  rw [hX2]
  conv_rhs => rw [hX]
  ring

/-! ### Order-by-order convergence -/

/-- The two-point readout term as a function of the volume. -/
noncomputable def pairReadoutTerm (t : ℝ) (m : ℤ × ℤ) (w : ℤˣ) (n : ℕ) (L : ℝ) : ℂ :=
  if h : m ∈ irModes c0 L then P.firstReadoutTerm c0 t L (pairSet (irEquiv c0 L (⟨m, h⟩, w))) n
  else 0

/-- **Every order of the two-point readout converges** (PROVEN, premise `0 < c₀`). -/
theorem tendsto_pairReadoutTerm (hc : 0 < c0) (t : ℝ) {m : ℤ × ℤ}
    (hm : m = (0, 0) ∨ m = (-1, 0) ∨ m = (0, -1) ∨ m = (-1, -1)) (w : ℤˣ) (n : ℕ) :
    ∃ a, Tendsto (P.pairReadoutTerm c0 t m w n) atTop (𝓝 a) := by
  cases n with
  | zero =>
    refine ⟨0, tendsto_const_nhds.congr' (Eventually.of_forall fun L => ?_)⟩
    unfold pairReadoutTerm
    split_ifs
    · have h0 : P.firstCumulant c0 t L 0 = 0 := by
        simp [firstCumulant, gaussianCovarianceJointCumulant, gaussianJointCumulant]
      rw [firstReadoutTerm, h0, map_zero, mul_zero, mul_zero]
    · rfl
  | succ r =>
    obtain ⟨K, hK0, hK⟩ := P.norm_pairIntegrand_grid_le c0 hc r (2 * r + 1)
    have hp : (((2 * r : ℕ) : ℝ)) < ((2 * r + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (2 * r)
    have hlim := tendsto_gridSum (r := r) (limitGridSize c0)
      (fun L => pairIntegrand r w (fun w => P.positionPropagator c0 L 0 0 w) (adaptedMode L m))
      (pairIntegrand r w (fun w => shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w)) 0)
      (Eventually.of_forall fun L => limitGridSize_pos c0 L) (tendsto_limitGridSize_mesh c0) hp hK0
      (by
        filter_upwards [eventually_ge_atTop 1] with L hL τ'
        refine (hK L hL _ (limitGridSize_pos c0 L) w _ τ').trans (le_of_eq ?_)
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast])
      (fun u q hq => P.tendsto_pairIntegrand c0 hc r w (tendsto_adaptedMode m) hq)
    refine ⟨((t : ℂ) ^ (r + 1) * (((r + 1).factorial : ℂ))⁻¹) * _, (hlim.const_mul _).congr' ?_⟩
    filter_upwards [eventually_minimalMode_mem c0 hc hm, eventually_ge_atTop 1] with L hmL hL
    unfold pairReadoutTerm
    rw [dite_eq_left hmL, P.firstReadoutTerm_pair_eq c0 t hL r ⟨m, hmL⟩ w]

/-! ### Tannery -/

/-- **The two-point readouts of `V^{(1)}` converge** (PROVEN, premise `0 < c₀`). -/
theorem tendsto_twoPointKernel_pureLocalPotential_one (hc : 0 < c0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ∀ {m : ℤ × ℤ},
      (m = (0, 0) ∨ m = (-1, 0) ∨ m = (0, -1) ∨ m = (-1, -1)) → ∀ w : ℤˣ,
      ∃ x, Tendsto (fun L => twoPointKernel c0 L (P.pureLocalPotential c0 t 1 L) m w) atTop
        (𝓝 x) := by
  obtain ⟨ε₁, hε₁, hrep⟩ := P.weighted_coord_pureLocalPotential_one c0 hc
  obtain ⟨D, hD0, hbd⟩ := P.norm_firstReadoutTerm_le c0 hc
  set A := P.rootedLegConst c0 2
  set M := max 1 (8 * D * Real.exp 2)
  have hA : 0 < A := by
    unfold A rootedLegConst
    have := le_max_left 1 (Real.sqrt ((c0 / Real.pi + 5) ^ 2 * (4 / (P.sqrtDisc * c0))))
    push_cast
    linarith
  have hM : 1 ≤ M := le_max_left _ _
  have hAM : 0 < A ^ 4 * M := by positivity
  refine ⟨min ε₁ (1 / (2 * (A ^ 4 * M))), lt_min hε₁ (by positivity), fun t ht m hm w => ?_⟩
  have ht₁ : |t| < ε₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht₂ : |t| < 1 / (2 * (A ^ 4 * M)) := lt_of_lt_of_le ht (min_le_right _ _)
  set ρ := |t| * A ^ 4 * M
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    have h1 : |t| * (A ^ 4 * M) < 1 / (2 * (A ^ 4 * M)) * (A ^ 4 * M) :=
      mul_lt_mul_of_pos_right ht₂ hAM
    have h2 : 1 / (2 * (A ^ 4 * M)) * (A ^ 4 * M) = 1 / 2 := by field_simp
    have h3 : ρ = |t| * (A ^ 4 * M) := by simp only [ρ]; ring
    linarith
  refine tendsto_of_tsum_termwise (F := fun n L => -P.pairReadoutTerm c0 t m w n L) hρ0 hρ1
    (K := Real.exp 2) ?_ ?_ ?_
  · filter_upwards [eventually_minimalMode_mem c0 hc hm, eventually_ge_atTop 1] with L hmL hL
    rw [twoPointKernel_eq_weighted c0 _ hmL, hrep t ht₁ L hL _ (pairSet_nonempty _), tsum_neg]
    unfold pairReadoutTerm
    simp only [dite_eq_left hmL]
  · filter_upwards [eventually_ge_atTop 1] with L hL n
    rw [norm_neg]
    unfold pairReadoutTerm
    split_ifs with hmL
    · have := hbd t L hL (pairSet (irEquiv c0 L (⟨m, hmL⟩, w))) n
      rwa [pairSet_card] at this
    · rw [norm_zero]; positivity
  · intro n
    obtain ⟨a, ha⟩ := P.tendsto_pairReadoutTerm c0 hc t hm w n
    exact ⟨-a, ha.neg⟩

/-- **The value readouts of `V^{(1)}` converge** (PROVEN, premise `0 < c₀`): the first conjunct of
`LocalValuesConverge c0 (P.pureLocalPotential c0 t 1)` for small `|t|`. -/
theorem tendsto_nu_pureLocalPotential_one (hc : 0 < c0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ∀ w : ℤˣ, ∃ x,
      Tendsto (fun L => (finiteLocalValues c0 L (P.pureLocalPotential c0 t 1 L)).nu w) atTop
        (𝓝 x) := by
  obtain ⟨ε, hε, h⟩ := P.tendsto_twoPointKernel_pureLocalPotential_one c0 hc
  refine ⟨ε, hε, fun t ht w => ?_⟩
  obtain ⟨a, ha⟩ := h t ht (m := (0, 0)) (Or.inl rfl) w
  obtain ⟨b, hb⟩ := h t ht (m := (-1, 0)) (Or.inr (Or.inl rfl)) w
  obtain ⟨c, hc'⟩ := h t ht (m := (0, -1)) (Or.inr (Or.inr (Or.inl rfl))) w
  obtain ⟨d, hd⟩ := h t ht (m := (-1, -1)) (Or.inr (Or.inr (Or.inr rfl))) w
  exact ⟨(a + b + c + d) / 4, (((ha.add hb).add hc').add hd).div_const 4⟩

end GMT20Parameters

end TiltedIsing.Impl.Reference
