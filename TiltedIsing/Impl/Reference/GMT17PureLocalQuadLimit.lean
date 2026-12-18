-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalQuadFactor
import Mathlib.Tactic

/-!
# The quartic readout of the first effective potential converges as `L → ∞`

Clause (i) of the construction lemma at the first step, quartic readout: for small
`|t|` the finite-volume local quartic coefficient `ŵ^{(1)}_4` (`quarticKernel`) of
`V^{(1)} = pureLocalPotential c0 t 1` converges as `L → ∞`. Same proof as the two-point readouts
(`GMT17PureLocalPairLimit`): connected series, rooted Riemann sums of the integrand
`Σ_S coord_S(formalCumulant) · quadFactor`, volume-uniform majorant, continuous convergence,
Riemann-sum limit (`tendsto_gridSum`) and Tannery (GMT20 App. B, A. Giuliani, V. Mastropietro,
F. L. Toninelli, arXiv:1904.07526; GMT17 §6.1, arXiv:1406.7710).

## Statement

* `coord_rootedCumulant_quad` (PROVEN): `(L²)⁴ coord_T κ(cons c τ') = quadIntegrand r G_L p₀ (y_{τ'})`.
* `tendsto_quarticKernel_pureLocalPotential_one` (PROVEN, premise `0 < c₀`): one `ε > 0` such that
 for `|t| < ε` the quartic readout `(finiteLocalValues c0 L (V^{(1)} L)).quartic` converges.
* `tendsto_nu_quartic_pureLocalPotential_one` (PROVEN, premise `0 < c₀`): one `ε > 0` for both the
 value and the quartic readouts: the first and fourth conjuncts of
 `LocalValuesConverge c0 (P.pureLocalPotential c0 t 1)`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The rooted quartic integrand at propagator `G` and momentum `p`. -/
noncomputable def quadIntegrand (r : ℕ) (G : ℤˣ → ℝ × ℝ → ℂ) (p : ℝ × ℝ) (y : Fin r → ℝ × ℝ) :
    ℂ :=
  ∑ S, (monomialBasis _).coord S (formalCumulant r (realCovariance r G (rootedPos y))) *
    quadFactor r p (rootedPos y) S

/-- **The rooted quartic coordinate as the rooted integrand** (PROVEN). -/
theorem coord_rootedCumulant_quad {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N)
    (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) (r : ℕ) (τ' : Fin r → Fin N × Fin N) :
    ((L : ℂ) ^ 2) ^ 4 * (monomialBasis _).coord (quadSet (irEquiv c0 L (⟨(0, 0), h0⟩, 1))
        (irEquiv c0 L (⟨(0, 0), h0⟩, -1)))
        (gaussianCovarianceJointCumulant (P.probeCovariance c0 L N)
          (fun i => probeVertex c0 L N ((Fin.cons (gridCentre N hN) τ' :
            Fin (r + 1) → Fin N × Fin N) i))) =
      quadIntegrand r (fun w => P.positionPropagator c0 L 0 0 w) (adaptedMode L (0, 0))
        (gridTuple L N τ') := by
  rw [P.probeTupleCumulant_eq_formal c0 L N r, coord_map_eq_sum, Finset.mul_sum,
    P.localCovariance_rooted_eq c0 L hN τ']
  unfold quadIntegrand
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_left_comm, coord_quadSet_map_monomial c0 hL hN h0, samplePoint_cons_sub L hN τ']

/-- **The volume-uniform majorant of the rooted quartic integrand** (PROVEN, premise `0 < c₀`). -/
theorem norm_quadIntegrand_grid_le (hc : 0 < c0) (r q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L → ∀ (N : ℕ), 0 < N → ∀ (p : ℝ × ℝ)
      (τ' : Fin r → Fin N × Fin N),
      ‖quadIntegrand r (fun w => P.positionPropagator c0 L 0 0 w) p (gridTuple L N τ')‖ ≤
        K * ((1 + ‖gridTuple L N τ'‖) ^ q)⁻¹ := by
  obtain ⟨K, hK0, hK⟩ := P.sum_norm_coord_rooted_le c0 hc r q
  set B := ∑ S : Finset (Fin (2 * (2 * (r + 1)))), ‖quadConst r S‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨B * K, by positivity, fun L hL N hN p τ' => ?_⟩
  set y := gridTuple L N τ'
  have hfac : ∀ S, ‖quadFactor r p (rootedPos y) S‖ ≤ B := fun S =>
    (norm_quadFactor_le r p _ S).trans
      (Finset.single_le_sum (f := fun S => ‖quadConst r S‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ S))
  unfold quadIntegrand
  calc ‖∑ S, (monomialBasis _).coord S (formalCumulant r (realCovariance r
        (fun w => P.positionPropagator c0 L 0 0 w) (rootedPos y))) * quadFactor r p (rootedPos y) S‖
      ≤ ∑ S, ‖(monomialBasis _).coord S (formalCumulant r (realCovariance r
        (fun w => P.positionPropagator c0 L 0 0 w) (rootedPos y)))‖ * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hfac S) (norm_nonneg _)
    _ = B * ∑ S, ‖(monomialBasis _).coord S (formalCumulant r (realCovariance r
        (fun w => P.positionPropagator c0 L 0 0 w) (rootedPos y)))‖ := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ B * (K * ((1 + ‖y‖) ^ q)⁻¹) := by gcongr; exact hK L hL N hN τ'
    _ = _ := by ring

theorem tendsto_quadFactor {r : ℕ} {p : ℝ → ℝ × ℝ} (hp : Tendsto p atTop (𝓝 0))
    {Y : ℝ → Fin (r + 1) → ℝ × ℝ} {Y₀ : Fin (r + 1) → ℝ × ℝ} (hY : Tendsto Y atTop (𝓝 Y₀))
    (S : Finset (Fin (2 * (2 * (r + 1))))) :
    Tendsto (fun L => quadFactor r (p L) (Y L) S) atTop (𝓝 (quadFactor r 0 Y₀ S)) := by
  have h : Tendsto ((fun x : (ℝ × ℝ) × (Fin (r + 1) → ℝ × ℝ) => quadFactor r x.1 x.2 S) ∘
      fun L => (p L, Y L)) atTop (𝓝 (quadFactor r 0 Y₀ S)) :=
    ((continuous_quadFactor r S).tendsto ((0 : ℝ × ℝ), Y₀)).comp (hp.prodMk_nhds hY)
  exact h

/-- **Continuous convergence of the rooted quartic integrand** (PROVEN, premise `0 < c₀`). -/
theorem tendsto_quadIntegrand (hc : 0 < c0) (r : ℕ) {p : ℝ → ℝ × ℝ}
    (hp : Tendsto p atTop (𝓝 0)) {q : ℝ → Fin r → ℝ × ℝ} {u : Fin r → ℝ × ℝ}
    (hq : Tendsto q atTop (𝓝 u)) :
    Tendsto (fun L => quadIntegrand r (fun w => P.positionPropagator c0 L 0 0 w) (p L) (q L))
      atTop (𝓝 (quadIntegrand r
        (fun w => shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w)) 0 u)) := by
  have hY : Tendsto (fun L => rootedPos (q L)) atTop (𝓝 (rootedPos u)) :=
    ((continuous_rootedPos r).tendsto u).comp hq
  have hC := P.tendsto_realCovariance c0 hc hY
  unfold quadIntegrand
  refine tendsto_finsetSum _ fun S _ => ?_
  exact (((continuous_coord_formalCumulant r S).tendsto _).comp hC).mul
    (tendsto_quadFactor hp hY S)

/-- **The rooted Riemann-sum form of one quartic readout order** (PROVEN). -/
theorem firstReadoutTerm_quad_eq (t : ℝ) {L : ℝ} (hL : 1 ≤ L)
    (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) (r : ℕ) :
    P.firstReadoutTerm c0 t L (quadSet (irEquiv c0 L (⟨(0, 0), h0⟩, 1))
        (irEquiv c0 L (⟨(0, 0), h0⟩, -1))) (r + 1) =
      ((t : ℂ) ^ (r + 1) * (((r + 1).factorial : ℂ))⁻¹) *
        (((L / limitGridSize c0 L : ℝ) : ℂ) ^ (2 * r) *
          ∑ τ' : Fin r → Fin (limitGridSize c0 L) × Fin (limitGridSize c0 L),
            quadIntegrand r (fun w => P.positionPropagator c0 L 0 0 w) (adaptedMode L (0, 0))
              (gridTuple L (limitGridSize c0 L) τ')) := by
  set N := limitGridSize c0 L with hNdef
  have hN0 : 0 < N := limitGridSize_pos c0 L
  have hL0 : L ≠ 0 := by positivity
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL0
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  set T := quadSet (irEquiv c0 L (⟨(0, 0), h0⟩, 1)) (irEquiv c0 L (⟨(0, 0), h0⟩, -1))
  have hroot := P.sum_coord_tupleCumulant_eq_rooted c0 hL0 hN0 r T
    (fun a => prod_modePhase_quadSet c0 N a ⟨(0, 0), h0⟩) (gridCentre N hN0)
  have hcell : ∀ τ' : Fin r → Fin N × Fin N, (monomialBasis _).coord T
      (gaussianCovarianceJointCumulant (P.probeCovariance c0 L N)
        (fun i => probeVertex c0 L N ((Fin.cons (gridCentre N hN0) τ' :
          Fin (r + 1) → Fin N × Fin N) i))) =
      (((L : ℂ) ^ 2) ^ 4)⁻¹ * quadIntegrand r (fun w => P.positionPropagator c0 L 0 0 w)
        (adaptedMode L (0, 0)) (gridTuple L N τ') := by
    intro τ'
    rw [← P.coord_rootedCumulant_quad c0 hL0 hN0 h0 r τ', ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  unfold firstReadoutTerm firstCumulant
  rw [P.pureLocalCumulant_zero_eq_probe c0 t hL0 hN0 (limitGridSize_modes c0 L) (r + 1),
    probeExponent, cumulant_const_smul_sum, map_smul, map_sum, smul_eq_mul, hroot,
    Finset.sum_congr rfl fun τ' _ => hcell τ', ← Finset.mul_sum, quadSet_card_eq_four]
  push_cast
  field_simp
  have hX : (L : ℂ) ^ 2 = ((L : ℂ) / N) ^ 2 * (N : ℂ) ^ 2 := by field_simp
  have hX2 : (L : ℂ) ^ 2 * t / (N : ℂ) ^ 2 = ((L : ℂ) / N) ^ 2 * t := by field_simp
  rw [hX2]
  conv_rhs => rw [hX]
  ring

/-- The quartic readout term as a function of the volume. -/
noncomputable def quadReadoutTerm (t : ℝ) (n : ℕ) (L : ℝ) : ℂ :=
  if h : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L then
    P.firstReadoutTerm c0 t L (quadSet (irEquiv c0 L (⟨(0, 0), h⟩, 1))
      (irEquiv c0 L (⟨(0, 0), h⟩, -1))) n
  else 0

/-- **Every order of the quartic readout converges** (PROVEN, premise `0 < c₀`). -/
theorem tendsto_quadReadoutTerm (hc : 0 < c0) (t : ℝ) (n : ℕ) :
    ∃ a, Tendsto (P.quadReadoutTerm c0 t n) atTop (𝓝 a) := by
  cases n with
  | zero =>
    refine ⟨0, tendsto_const_nhds.congr' (Eventually.of_forall fun L => ?_)⟩
    unfold quadReadoutTerm
    split_ifs
    · have h0 : P.firstCumulant c0 t L 0 = 0 := by
        simp [firstCumulant, gaussianCovarianceJointCumulant, gaussianJointCumulant]
      rw [firstReadoutTerm, h0, map_zero, mul_zero, mul_zero]
    · rfl
  | succ r =>
    obtain ⟨K, hK0, hK⟩ := P.norm_quadIntegrand_grid_le c0 hc r (2 * r + 1)
    have hp : (((2 * r : ℕ) : ℝ)) < ((2 * r + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (2 * r)
    have hlim := tendsto_gridSum (r := r) (limitGridSize c0)
      (fun L => quadIntegrand r (fun w => P.positionPropagator c0 L 0 0 w) (adaptedMode L (0, 0)))
      (quadIntegrand r (fun w => shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w)) 0)
      (Eventually.of_forall fun L => limitGridSize_pos c0 L) (tendsto_limitGridSize_mesh c0) hp hK0
      (by
        filter_upwards [eventually_ge_atTop 1] with L hL τ'
        refine (hK L hL _ (limitGridSize_pos c0 L) _ τ').trans (le_of_eq ?_)
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast])
      (fun u q hq => P.tendsto_quadIntegrand c0 hc r (tendsto_adaptedMode (0, 0)) hq)
    refine ⟨((t : ℂ) ^ (r + 1) * (((r + 1).factorial : ℂ))⁻¹) * _, (hlim.const_mul _).congr' ?_⟩
    filter_upwards [eventually_minimalMode_mem c0 hc (Or.inl rfl), eventually_ge_atTop 1]
      with L hmL hL
    unfold quadReadoutTerm
    rw [dite_eq_left hmL, P.firstReadoutTerm_quad_eq c0 t hL hmL r]

/-- **The quartic readout of `V^{(1)}` converges** (PROVEN, premise `0 < c₀`). -/
theorem tendsto_quarticKernel_pureLocalPotential_one (hc : 0 < c0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ∃ x,
      Tendsto (fun L => (finiteLocalValues c0 L (P.pureLocalPotential c0 t 1 L)).quartic) atTop
        (𝓝 x) := by
  obtain ⟨ε₁, hε₁, hrep⟩ := P.weighted_coord_pureLocalPotential_one c0 hc
  obtain ⟨D, hD0, hbd⟩ := P.norm_firstReadoutTerm_le c0 hc
  set A := P.rootedLegConst c0 4
  set M := max 1 (8 * D * Real.exp 2)
  have hA : 0 < A := by
    unfold A rootedLegConst
    have := le_max_left 1 (Real.sqrt ((c0 / Real.pi + 5) ^ 2 * (4 / (P.sqrtDisc * c0))))
    push_cast
    linarith
  have hM : 1 ≤ M := le_max_left _ _
  have hAM : 0 < A ^ 4 * M := by positivity
  refine ⟨min ε₁ (1 / (2 * (A ^ 4 * M))), lt_min hε₁ (by positivity), fun t ht => ?_⟩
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
  refine tendsto_of_tsum_termwise (F := fun n L => P.quadReadoutTerm c0 t n L) hρ0 hρ1
    (K := Real.exp 2) ?_ ?_ ?_
  · filter_upwards [eventually_minimalMode_mem c0 hc (Or.inl rfl), eventually_ge_atTop 1]
      with L hmL hL
    simp only [finiteLocalValues]
    rw [quarticKernel_eq_weighted c0 _ hmL, hrep t ht₁ L hL _ (quadSet_nonempty _ _)]
    unfold quadReadoutTerm
    simp only [dite_eq_left hmL]
  · filter_upwards [eventually_ge_atTop 1] with L hL n
    unfold quadReadoutTerm
    split_ifs with hmL
    · have := hbd t L hL (quadSet (irEquiv c0 L (⟨(0, 0), hmL⟩, 1))
        (irEquiv c0 L (⟨(0, 0), hmL⟩, -1))) n
      rwa [quadSet_card_eq_four] at this
    · rw [norm_zero]; positivity
  · exact fun n => P.tendsto_quadReadoutTerm c0 hc t n

/-- **Value and quartic readouts of `V^{(1)}` converge** (PROVEN, premise `0 < c₀`): the first and
the fourth conjuncts of `LocalValuesConverge c0 (P.pureLocalPotential c0 t 1)` on one interval
`|t| < ε`. -/
theorem tendsto_nu_quartic_pureLocalPotential_one (hc : 0 < c0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε →
      (∀ w, ∃ x, Tendsto (fun L => (finiteLocalValues c0 L (P.pureLocalPotential c0 t 1 L)).nu w)
        atTop (𝓝 x)) ∧
      ∃ x, Tendsto (fun L => (finiteLocalValues c0 L (P.pureLocalPotential c0 t 1 L)).quartic)
        atTop (𝓝 x) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := P.tendsto_nu_pureLocalPotential_one c0 hc
  obtain ⟨ε₂, hε₂, h₂⟩ := P.tendsto_quarticKernel_pureLocalPotential_one c0 hc
  exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht =>
    ⟨h₁ t (lt_of_lt_of_le ht (min_le_left _ _)), h₂ t (lt_of_lt_of_le ht (min_le_right _ _))⟩⟩

end GMT20Parameters

end TiltedIsing.Impl.Reference
