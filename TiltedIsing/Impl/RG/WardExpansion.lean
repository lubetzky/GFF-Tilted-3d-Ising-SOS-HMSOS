-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardExpansionAux
public import TiltedIsing.Impl.RG.WardChart
import Mathlib.Tactic

/-! # Coupling by `c_{r,ω}`, rank-one form, conjugate term

From the multiplier `packet8WardMultiplier` of the plane run (`WardInputs.lean`) and the
density coefficients `c: Fin 3 → Bool → ℂ` (`packet9ChiralityTransport D M.c`):

* (coupling) `packet8WardInput_coupled`: the coupled profile pair `(c i, c t)` in the Ward multiplier input gives the
 tested identity for `W_{it}(k) = ∑_{ω₁ω₂} c_{iω₁} c_{tω₂} M_{ω₁ω₂}(k)` (`packet8WardCoupled`);
* (rank-one form and conjugate term) `packet8WardCoupled_expansion`: in height momentum
 `k = (p 0, -(p 1))`, `W_{it}(k) = Cw_{it} + a_i a_t conj L/L + b_i b_t L/conj L + O(|p|)` with
 `a_i = s c_{i,σ}`, `b_i = s' c_{i,!σ}`, `s, s' ≠ 0`, `L = heightComplexForm (packet8HeightDispersionOfChart D)`
 and `σ` the plane chirality of the lattice flavor `0`. Rank one is by construction (`a`, `b` are
 vectors); `b_i b_t = conj(a_i a_t)` is NOT asserted: it follows from the Hermitian symmetry of the
 edge spectral density (`edgeSpectralExpansion_of_twoTerm`), since `c_{r,-}` is only `c_close`-close
 to `conj c_{r,+}`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open scoped ComplexConjugate SchwartzMap

/-- `W_{it}(k) = ∑_{ω₁ω₂} c_{iω₁} c_{tω₂} M_{ω₁ω₂}(k)`: the Ward multiplier coupled by the density
coefficients (the profile `J_ω = ∑_r c_{r,ω} A(·, r)`, §5.7.1 [`sec:sharp-source-flow`]). -/
noncomputable def packet8WardCoupled (D : AdaptedInfraredCutoffData) (g : ℝ) (κ : Bool → ℂ)
    (c : Fin 3 → Bool → ℂ) (i t : Fin 3) (k : ℝ × ℝ) : ℂ :=
  ∑ w₁, ∑ w₂, c i w₁ * c t w₂ * packet8WardMultiplier D g κ w₁ w₂ k

/-- The coupling by `c_{r,ω}`: the Ward multiplier input at the coefficient vectors `a₁ = c i`, `a₂ = c t`. -/
theorem packet8WardInput_coupled {D : AdaptedInfraredCutoffData} {g : ℝ} {U : Set (ℝ × ℝ)}
    (h : Packet8WardMultiplierInput D g U) (c : Fin 3 → Bool → ℂ) :
    ∃ κ : Bool → ℂ, ∀ (i t : Fin 3) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
      Packet8WardTestProfiles U ψ J₁ J₂ →
      Summable (fun j => ‖packet9PlaneShell D g (packet8CoupledProfiles (c i) (c t) J₁ J₂) j‖) ∧
      (∑' j, packet9PlaneShell D g (packet8CoupledProfiles (c i) (c t) J₁ J₂) j) +
          packet9PlaneUVScalar D g (packet8CoupledProfiles (c i) (c t) J₁ J₂) =
        packet8PlanePairing ψ (packet8WardCoupled D g κ c i t) := by
  obtain ⟨κ, hκ⟩ := h
  exact ⟨κ, fun i t ψ J₁ J₂ ht => hκ (c i) (c t) ψ J₁ J₂ ht⟩

/-- The constant `c_ω(g) = 1/(4πΔ n_ω(g)²)` of the Ward multiplier. -/
noncomputable def packet8WardConst (D : AdaptedInfraredCutoffData) (g : ℝ) (w : Bool) : ℂ :=
  1 / (4 * (Real.pi : ℂ) * ((packet7C3Parameters D).discriminant : ℂ) *
    packet9InitialDensity D g (packet8ChiralitySign w) ^ 2)

theorem packet8WardConst_ne_zero (D : AdaptedInfraredCutoffData) (g : ℝ) (w : Bool)
    (hn : packet9InitialDensity D g (packet8ChiralitySign w) ≠ 0) :
    packet8WardConst D g w ≠ 0 := by
  unfold packet8WardConst
  have hΔ : ((packet7C3Parameters D).discriminant : ℂ) ≠ 0 := by
    exact_mod_cast (packet7C3Parameters D).discriminant_pos.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact one_div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hπ) hΔ)
    (pow_ne_zero 2 hn))

theorem packet8WardSame_eq (D : AdaptedInfraredCutoffData) (g : ℝ) (w : Bool) (k : ℝ × ℝ) :
    packet8WardSame D g w k = packet8WardConst D g w *
      ((1 / (1 - ((packet7C3Parameters D).tau g) ^ 2 * (packet8WardGaussian (packet7C3Parameters D) k) ^ 2) :
        ℝ) : ℂ) *
      (conj ((packet7C3Parameters D).dispersion (packet8ChiralitySign w) k) /
        (packet7C3Parameters D).dispersion (packet8ChiralitySign w) k) := by
  unfold packet8WardSame packet8WardConst
  push_cast
  ring

theorem packet8WardMixed_eq (D : AdaptedInfraredCutoffData) (g : ℝ) (κ : ℂ) (k : ℝ × ℝ) :
    packet8WardMixed D g κ k = κ * (((packet7C3Parameters D).tau g : ℝ) : ℂ) *
      ((packet8WardGaussian (packet7C3Parameters D) k /
        (1 - ((packet7C3Parameters D).tau g) ^ 2 * (packet8WardGaussian (packet7C3Parameters D) k) ^ 2) :
        ℝ) : ℂ) := by
  unfold packet8WardMixed
  push_cast
  ring

theorem sum_bool_sigma {β : Type*} [AddCommMonoid β] (σ : Bool) (f : Bool → β) :
    ∑ w, f w = f σ + f (!σ) := by
  cases σ <;> simp [add_comm]

/-- The pure algebra of the rank-one form. -/
theorem ward_core (cs cs' κs κs' τ' a1 a2 b1 b2 A A0 B B0 u ubar s s' : ℂ)
    (hs : s ^ 2 = cs * A0) (hs' : s' ^ 2 = cs' * A0) :
    (a1 * a2 * (cs * A * u) + a1 * b2 * (κs * τ' * B) + b1 * a2 * (κs' * τ' * B) +
        b1 * b2 * (cs' * A * ubar)) -
      ((a1 * b2 * (κs * τ' * B0) + b1 * a2 * (κs' * τ' * B0)) + (s * a1) * (s * a2) * u +
        (s' * b1) * (s' * b2) * ubar) =
    a1 * a2 * cs * (A - A0) * u + b1 * b2 * cs' * (A - A0) * ubar +
      (a1 * b2 * κs + b1 * a2 * κs') * τ' * (B - B0) := by
  linear_combination (-(a1 * a2 * u)) * hs - (b1 * b2 * ubar) * hs'

theorem bool_ne_not (b : Bool) : b ≠ !b := by cases b <;> decide

theorem norm_conj_div_self {L : ℂ} (hL : L ≠ 0) : ‖conj L / L‖ = 1 := by
  rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 hL)]

theorem norm_self_div_conj {L : ℂ} (hL : L ≠ 0) : ‖L / conj L‖ = 1 := by
  have hc : conj L ≠ 0 := by simpa using hL
  rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 hL)]

/-- The Ward multiplier coupled by the density coefficients, in height momentum
`k = (p 0, -(p 1))`: constant term, a rank-one term `a_i a_t conj L/L` and a rank-one term
`b_i b_t L/conj L`, with `a_i = s c_{i,σ}`, `b_i = s' c_{i,!σ}`, `s, s' ≠ 0`, error `K |p|` for
`|p| ≤ 1`. Hypotheses: `|τ| < 1` (small coupling) and `n_ω(g) ≠ 0`. -/
theorem packet8WardCoupled_expansion (D : AdaptedInfraredCutoffData) (g : ℝ) (κ : Bool → ℂ)
    (c : Fin 3 → Bool → ℂ) (hτ : |(packet7C3Parameters D).tau g| < 1)
    (hn : ∀ w : Bool, packet9InitialDensity D g (packet8ChiralitySign w) ≠ 0) :
    ∃ (Cw : Fin 3 → Fin 3 → ℂ) (s s' : ℂ) (K : ℝ), s ≠ 0 ∧ s' ≠ 0 ∧ 0 ≤ K ∧
      ∀ (i t : Fin 3) (p : HeightTestPlane), p ≠ 0 → ‖p‖ ≤ 1 →
        ‖packet8WardCoupled D g κ c i t (p 0, -(p 1)) -
          (Cw i t +
            (s * c i (packet9FlavorChirality D 0)) * (s * c t (packet9FlavorChirality D 0)) *
              (conj (heightComplexForm (packet8HeightDispersionOfChart D) p) /
                heightComplexForm (packet8HeightDispersionOfChart D) p) +
            (s' * c i (!packet9FlavorChirality D 0)) * (s' * c t (!packet9FlavorChirality D 0)) *
              (heightComplexForm (packet8HeightDispersionOfChart D) p /
                conj (heightComplexForm (packet8HeightDispersionOfChart D) p)))‖ ≤ K * ‖p‖ := by
  classical
  set P := packet7C3Parameters D with hP
  set τ : ℝ := P.tau g with hτdef
  set σ : Bool := packet9FlavorChirality D 0 with hσ
  set T : ℝ := τ ^ 2 with hT
  have hT0 : 0 ≤ T := sq_nonneg _
  have hT1 : T < 1 := by have := abs_lt.1 hτ; nlinarith
  have hv : 0 < 1 - T := by linarith
  set A0 : ℂ := ((1 / (1 - T) : ℝ) : ℂ) with hA0
  have hA0ne : A0 ≠ 0 := by
    rw [hA0]; exact_mod_cast (one_div_pos.2 hv).ne'
  set cs := packet8WardConst D g σ with hcs
  set cs' := packet8WardConst D g (!σ) with hcs'
  have hcs0 : cs ≠ 0 := packet8WardConst_ne_zero D g σ (hn σ)
  have hcs0' : cs' ≠ 0 := packet8WardConst_ne_zero D g (!σ) (hn (!σ))
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (cs * A0) (by norm_num : 0 < 2)
  obtain ⟨s', hs'⟩ := IsAlgClosed.exists_pow_nat_eq (cs' * A0) (by norm_num : 0 < 2)
  have hsne : s ≠ 0 := fun h => by
    rw [h] at hs; exact mul_ne_zero hcs0 hA0ne (by simpa using hs.symm)
  have hsne' : s' ≠ 0 := fun h => by
    rw [h] at hs'; exact mul_ne_zero hcs0' hA0ne (by simpa using hs'.symm)
  set N : Fin 3 → Fin 3 → ℝ := fun i t =>
    ‖c i σ * c t σ * cs‖ + ‖c i (!σ) * c t (!σ) * cs'‖ +
      (‖c i σ * c t (!σ) * κ σ‖ + ‖c i (!σ) * c t σ * κ (!σ)‖) * (2 * |τ|) with hN
  have hN0 : ∀ i t, 0 ≤ N i t := fun i t => by simp only [hN]; positivity
  set K : ℝ := packet8WardLambda P / (1 - T) ^ 2 * ∑ i, ∑ t, N i t with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ ∑ i, ∑ t, N i t := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ => hN0 i t
    have := packet8WardLambda_nonneg P
    rw [hK]; positivity
  refine ⟨fun i t => c i σ * c t (!σ) * (κ σ * τ * A0) + c i (!σ) * c t σ * (κ (!σ) * τ * A0),
    s, s', K, hsne, hsne', hK0, ?_⟩
  intro i t p hp0 hp1
  set L := heightComplexForm (packet8HeightDispersionOfChart D) p with hL
  have hL0 : L ≠ 0 := heightComplexForm_ne_zero _ hp0
  have hLc : conj L ≠ 0 := by simpa using hL0
  obtain ⟨hLσ, hLσ'⟩ := packet8_dispersion_height D p
  set k : ℝ × ℝ := (p 0, -(p 1)) with hk
  set ŝ := packet8WardGaussian P k with hŝ
  have hŝ0 : 0 < ŝ := packet8WardGaussian_pos P k
  have hŝ1 : ŝ ≤ 1 := packet8WardGaussian_le_one P k
  set Ac : ℂ := ((1 / (1 - T * ŝ ^ 2) : ℝ) : ℂ) with hAc
  set Bc : ℂ := ((ŝ / (1 - T * ŝ ^ 2) : ℝ) : ℂ) with hBc
  set u : ℂ := conj L / L with hu
  set ub : ℂ := L / conj L with hub
  -- the four terms
  have hMσσ : packet8WardMultiplier D g κ σ σ k = packet8WardSame D g σ k := if_pos rfl
  have hMσn : packet8WardMultiplier D g κ σ (!σ) k = packet8WardMixed D g (κ σ) k :=
    if_neg (bool_ne_not σ)
  have hMnσ : packet8WardMultiplier D g κ (!σ) σ k = packet8WardMixed D g (κ (!σ)) k :=
    if_neg (bool_ne_not σ).symm
  have hMnn : packet8WardMultiplier D g κ (!σ) (!σ) k = packet8WardSame D g (!σ) k := if_pos rfl
  have hSσ : packet8WardSame D g σ k = cs * Ac * u := by
    rw [packet8WardSame_eq, hLσ]
  have hSn : packet8WardSame D g (!σ) k = cs' * Ac * ub := by
    rw [packet8WardSame_eq, hLσ', map_neg, Complex.conj_conj, neg_div_neg_eq]
  have hMix : ∀ κ' : ℂ, packet8WardMixed D g κ' k = κ' * τ * Bc := fun κ' => by
    rw [packet8WardMixed_eq]
  have hW : packet8WardCoupled D g κ c i t k =
      c i σ * c t σ * (cs * Ac * u) + c i σ * c t (!σ) * (κ σ * τ * Bc) +
        c i (!σ) * c t σ * (κ (!σ) * τ * Bc) + c i (!σ) * c t (!σ) * (cs' * Ac * ub) := by
    unfold packet8WardCoupled
    rw [sum_bool_sigma σ]
    simp only [sum_bool_sigma σ]
    rw [hMσσ, hMσn, hMnσ, hMnn, hSσ, hSn, hMix, hMix]
    ring
  have hcore := ward_core cs cs' (κ σ) (κ (!σ)) (τ : ℂ) (c i σ) (c t σ) (c i (!σ)) (c t (!σ))
    Ac A0 Bc A0 u ub s s' hs hs'
  rw [hW]
  rw [hcore]
  -- the bounds
  have hAc0 : ‖Ac - A0‖ ≤ (1 - ŝ ^ 2) / (1 - T) ^ 2 := by
    rw [hAc, hA0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (inv_one_sub_lipschitz hT0 hT1 hŝ0.le hŝ1).1
  have hBc0 : ‖Bc - A0‖ ≤ 2 * (1 - ŝ ^ 2) / (1 - T) ^ 2 := by
    rw [hBc, hA0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (inv_one_sub_lipschitz hT0 hT1 hŝ0.le hŝ1).2
  have hkp : ‖k‖ ≤ ‖p‖ := by
    have h0 : |p 0| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p 0
    have h1 : |p 1| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p 1
    rw [hk, Prod.norm_def]
    refine max_le ?_ ?_
    · simpa [Real.norm_eq_abs] using h0
    · simpa [Real.norm_eq_abs] using h1
  have hgap : 1 - ŝ ^ 2 ≤ packet8WardLambda P * ‖p‖ := by
    have h1 := one_sub_gaussian_sq_le P k
    have h2 : ‖k‖ ^ 2 ≤ ‖p‖ := by
      have := norm_nonneg k
      nlinarith [norm_nonneg p]
    have h3 := packet8WardLambda_nonneg P
    nlinarith
  have hgap0 : 0 ≤ 1 - ŝ ^ 2 := by nlinarith
  set e : ℝ := (1 - ŝ ^ 2) / (1 - T) ^ 2 with he
  have he0 : 0 ≤ e := by positivity
  have hee : e ≤ packet8WardLambda P * ‖p‖ / (1 - T) ^ 2 := by
    rw [he]; gcongr
  have hu1 : ‖u‖ = 1 := norm_conj_div_self hL0
  have hub1 : ‖ub‖ = 1 := norm_self_div_conj hL0
  have hBc1 : ‖Bc - A0‖ ≤ 2 * e := by rw [he]; linarith [hBc0, show 2 * (1 - ŝ ^ 2) / (1 - T) ^ 2 =
    2 * ((1 - ŝ ^ 2) / (1 - T) ^ 2) by ring]
  calc ‖c i σ * c t σ * cs * (Ac - A0) * u + c i (!σ) * c t (!σ) * cs' * (Ac - A0) * ub +
        (c i σ * c t (!σ) * κ σ + c i (!σ) * c t σ * κ (!σ)) * (τ : ℂ) * (Bc - A0)‖
      ≤ ‖c i σ * c t σ * cs * (Ac - A0) * u‖ + ‖c i (!σ) * c t (!σ) * cs' * (Ac - A0) * ub‖ +
        ‖(c i σ * c t (!σ) * κ σ + c i (!σ) * c t σ * κ (!σ)) * (τ : ℂ) * (Bc - A0)‖ :=
        norm_add₃_le
    _ ≤ ‖c i σ * c t σ * cs‖ * e + ‖c i (!σ) * c t (!σ) * cs'‖ * e +
        (‖c i σ * c t (!σ) * κ σ‖ + ‖c i (!σ) * c t σ * κ (!σ)‖) * (2 * |τ|) * e := by
      gcongr
      · rw [norm_mul, norm_mul, hu1, mul_one]
        exact mul_le_mul_of_nonneg_left hAc0 (norm_nonneg _)
      · rw [norm_mul, norm_mul, hub1, mul_one]
        exact mul_le_mul_of_nonneg_left hAc0 (norm_nonneg _)
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖c i σ * c t (!σ) * κ σ + c i (!σ) * c t σ * κ (!σ)‖ * |τ| * ‖Bc - A0‖
            ≤ (‖c i σ * c t (!σ) * κ σ‖ + ‖c i (!σ) * c t σ * κ (!σ)‖) * |τ| * (2 * e) := by
              gcongr
              exact norm_add_le _ _
          _ = _ := by ring
    _ = N i t * e := by simp only [hN]; ring
    _ ≤ N i t * (packet8WardLambda P * ‖p‖ / (1 - T) ^ 2) := mul_le_mul_of_nonneg_left hee (hN0 i t)
    _ ≤ (∑ i', ∑ t', N i' t') * (packet8WardLambda P * ‖p‖ / (1 - T) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by have := packet8WardLambda_nonneg P; positivity)
        calc N i t ≤ ∑ t', N i t' :=
              Finset.single_le_sum (f := fun t' => N i t') (fun t' _ => hN0 i t') (Finset.mem_univ t)
          _ ≤ ∑ i', ∑ t', N i' t' :=
              Finset.single_le_sum (f := fun i' => ∑ t', N i' t')
                (fun i' _ => Finset.sum_nonneg fun t' _ => hN0 i' t') (Finset.mem_univ i)
    _ = K * ‖p‖ := by rw [hK]; ring

end TiltedIsing.Impl.RG.Weak51
