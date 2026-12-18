-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFCanonicalDerivative
import TiltedIsing.Impl.RG.JetKernelOneStepAbstractSelf
import Mathlib.Tactic

/-! # Carry and same-vertex contractions on the quotient chart -/

public section
open Classical
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The total one-input selection count, including the carry. -/
theorem finiteVolumeBBF_countedSingle_le (f : ℕ) (a τ lam : ℝ)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hreserve : a + τ ≤ 1) :
    jetKernelOneStepCountedBranching (fun _ : Fin 1 => f) a τ lam ≤ 4 := by
  unfold jetKernelOneStepCountedBranching
  simp only [Nat.sub_self, pow_zero, Nat.factorial_one, Nat.cast_one,
    div_one, mul_one, Fin.prod_univ_one]
  let E := Fintype.piFinset (fun _ : Fin 1 => Finset.range (f + 1))
  change 4 * (∑ e ∈ E, (Nat.card (JetKernelOneStepAssignedWickTrees
    (fun i => f - e i)) : ℝ) * (((f.choose (e 0) : ℝ) * a ^ e 0) * τ ^ (f - e 0))) ≤ 4
  have hsum : (∑ e ∈ E, (f.choose (e 0) : ℝ) * a ^ e 0 * τ ^ (f - e 0)) =
      (a + τ) ^ f := by
    rw [add_pow]
    refine Finset.sum_bij (fun e _ => e 0)
      (fun e he => (Fintype.mem_piFinset.mp he) 0)
      (fun e _ e' _ h => by funext i; simpa only [Subsingleton.elim i (0 : Fin 1)] using h)
      (fun j hj => ⟨fun _ => j, Fintype.mem_piFinset.mpr (fun _ => hj), rfl⟩) ?_
    intro e _
    ring
  calc
    _ ≤ 4 * (∑ e ∈ E, (f.choose (e 0) : ℝ) * a ^ e 0 * τ ^ (f - e 0)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro e _
      refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans_eq (one_mul _)
      exact_mod_cast jetKernelOneStep_single_assignment_count (fun i : Fin 1 => f - e i)
    _ = 4 * (a + τ) ^ f := by rw [hsum]
    _ ≤ _ := by
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (add_nonneg ha hτ) hreserve) (by norm_num)).trans_eq
        (mul_one _)

section Linear

variable (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ) (htwist : ∀ w z, ‖twist w z‖ = 1)
  (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
  (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
  (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
  (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
  (κ ρ s cΓ lam : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
  (hlam : 0 ≤ lam)
  (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s x) ≤
    lam / s ^ 2)
  (ζ : ℂ) (hζ : ζ ≠ 0)
  (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)

include htwist ht hg hU hV hκ hρ hs hcΓ hlam hgl hζ hreserve

/-- All one-input selections, including the carry, have an absolutely
summable degree expansion. The estimate also applies to errors with
nonzero relevant and marginal jets. -/
theorem finiteVolumeBBFColorChartSum_oneInput
    (u : FiniteVolumeJetChart Γ) :
    let F := fun n => finiteVolumeBBFColorChartSum Γ twist κ ρ s cΓ hρ hs ζ g (r := 0)
      (fun _ => n) (fun _ => u)
    Summable F ∧ ‖∑' n, F n‖ ≤ 4 * ‖u‖ := by
  intro F
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let τ := Real.sqrt cΓ / ρ
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hr : a + τ ≤ 1 := by change a + 4 * τ ≤ 1 at hreserve; linarith
  have hF (n : ℕ) : ‖F n‖ ≤ 4 * finiteVolumeJetChartDegreeMass Γ u n := by
    obtain ⟨hm, hc⟩ := finiteVolumeBBFColorChartSum_counted Γ twist htwist g ht U V hg hU hV
      κ ρ s cΓ lam hκ hρ hs hcΓ hlam hgl ζ hζ (r := 0) (fun _ => n) (fun _ => u)
    have hbound := mul_le_mul_of_nonneg_right (finiteVolumeBBF_countedSingle_le (n + 2) a τ lam ha hτ hr)
      (finiteVolumeJetChartDegreeMass_nonneg Γ u n)
    change _ ≤ jetKernelOneStepCountedBranching (fun _ : Fin 1 => n + 2) a τ lam *
      ∏ _ : Fin 1, finiteVolumeJetChartDegreeMass Γ u n at hc
    rw [Fin.prod_univ_one] at hc
    exact hm.trans (hc.trans hbound)
  have h := (finiteVolumeJetChartDegreeMass_tsum Γ u).1.mul_left 4
  have habs := h.of_nonneg_of_le (fun _ => norm_nonneg _) hF
  exact ⟨habs.of_norm, (norm_tsum_le_tsum_norm habs).trans
    ((habs.tsum_le_tsum hF h).trans_eq (by rw [tsum_mul_left,
      (finiteVolumeJetChartDegreeMass_tsum Γ u).2]))⟩

/-- The complete one-input chart is a continuous linear map. -/
noncomputable def finiteVolumeBBFColorChartLinear :
    FiniteVolumeJetChart Γ →L[ℂ] FiniteVolumeJetChart Γ := by
  let M (n : ℕ) := finiteVolumeBBFColorChartSumMultilinear Γ twist κ ρ s cΓ hρ hs ζ g
    (r := 0) (fun _ => n)
  let A (n : ℕ) := (M n).toLinearMap (fun _ => 0) 0
  have he (n : ℕ) (u : FiniteVolumeJetChart Γ) :
      A n u = finiteVolumeBBFColorChartSum Γ twist κ ρ s cΓ hρ hs ζ g
        (r := 0) (fun _ => n) (fun _ => u) := by
    change M n (Function.update (fun _ : Fin 1 => (0 : FiniteVolumeJetChart Γ)) 0 u) = _
    rw [show Function.update (fun _ : Fin 1 => (0 : FiniteVolumeJetChart Γ)) 0 u =
        (fun _ => u) by funext i; rw [Subsingleton.elim i (0 : Fin 1)]; simp]
    exact finiteVolumeBBFColorChartSumMultilinear_apply Γ twist κ ρ s cΓ hρ hs ζ g
      (fun _ => n) (fun _ => u)
  have hsum (u : FiniteVolumeJetChart Γ) :
      Summable (fun n => A n u) ∧ ‖∑' n, A n u‖ ≤ 4 * ‖u‖ := by
    simp only [he]
    exact finiteVolumeBBFColorChartSum_oneInput
      (Γ := Γ) (twist := twist) (g := g) (U := U) (V := V) (κ := κ) (ρ := ρ)
      (s := s) (cΓ := cΓ) (lam := lam) (ζ := ζ)
      (htwist := htwist) (ht := ht) (hg := hg) (hU := hU) (hV := hV)
      (hκ := hκ) (hρ := hρ) (hs := hs) (hcΓ := hcΓ) (hlam := hlam)
      (hgl := hgl) (hζ := hζ) (hreserve := hreserve) u
  let T : FiniteVolumeJetChart Γ →ₗ[ℂ] FiniteVolumeJetChart Γ :=
    { toFun := fun u => ∑' n, A n u
      map_add' := by
        intro u v
        simp only [map_add]
        exact (hsum u).1.tsum_add (hsum v).1
      map_smul' := by
        intro c u
        simp only [map_smul, RingHom.id_apply]
        exact tsum_const_smul'' c }
  exact T.mkContinuous 4 (fun u => (hsum u).2)

/-- The bound is the one-input degree count, independent of any
finite-volume truncation or of the number of quotient sites. -/
theorem finiteVolumeBBFColorChartLinear_norm_le :
    ‖finiteVolumeBBFColorChartLinear
      (Γ := Γ) (twist := twist) (g := g) (U := U) (V := V)
      (κ := κ) (ρ := ρ) (s := s) (cΓ := cΓ) (lam := lam) (ζ := ζ)
      (htwist := htwist) (ht := ht) (hg := hg) (hU := hU) (hV := hV)
      (hκ := hκ) (hρ := hρ) (hs := hs) (hcΓ := hcΓ) (hlam := hlam)
      (hgl := hgl) (hζ := hζ) (hreserve := hreserve)‖ ≤ 4 := by
  unfold finiteVolumeBBFColorChartLinear
  exact LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- One bounded response exponent for the complete chart step with the
prescribed bulk correction, counting both one-input and branching terms. -/
theorem finiteVolumeBBFColorChart_step_response
    (hlam' : 0 < lam) (bulkCorrection : FiniteVolumeJetChart Γ) (R : ℝ)
    (hR : lam * R ≤ 1) (x y : FiniteVolumeJetChart Γ) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    let linear := finiteVolumeBBFColorChartLinear
      (Γ := Γ) (twist := twist) (g := g) (U := U) (V := V)
      (κ := κ) (ρ := ρ) (s := s) (cΓ := cΓ) (lam := lam) (ζ := ζ)
      (htwist := htwist) (ht := ht) (hg := hg) (hU := hU) (hV := hV)
      (hκ := hκ) (hρ := hρ) (hs := hs) (hcΓ := hcΓ) (hlam := hlam)
      (hgl := hgl) (hζ := hζ) (hreserve := hreserve)
    let B := finiteVolumeBBFColorChartHomogeneous (Γ := Γ) (twist := twist)
      (g := g) (U := U) (V := V) (κ := κ) (ρ := ρ) (s := s) (cΓ := cΓ) (lam := lam)
      (ζ := ζ) (htwist := htwist) (ht := ht) (hg := hg) (hU := hU) (hV := hV)
      (hκ := hκ) (hρ := hρ) (hs := hs) (hcΓ := hcΓ) (hlam := hlam') (hgl := hgl)
      (hζ := hζ) (hreserve := hreserve)
    let F := fun z => linear z + ∑' k, B k (fun _ => z) - bulkCorrection
    ‖F x - F y‖ ≤ 8 * ‖x - y‖ := by
  intro linear B F
  have hlin : ‖linear‖ ≤ 4 :=
    finiteVolumeBBFColorChartLinear_norm_le
      (Γ := Γ) (twist := twist) (g := g) (U := U) (V := V)
      (κ := κ) (ρ := ρ) (s := s) (cΓ := cΓ) (lam := lam) (ζ := ζ)
      (htwist := htwist) (ht := ht) (hg := hg) (hU := hU) (hV := hV)
      (hκ := hκ) (hρ := hρ) (hs := hs) (hcΓ := hcΓ) (hlam := hlam)
      (hgl := hgl) (hζ := hζ) (hreserve := hreserve)
  have he : Real.exp (3 * Real.log 2) = 8 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hb : ‖linear‖ + 4 * lam * R ≤ Real.exp (3 * Real.log 2) := by
    rw [he]
    linarith
  rw [← he]
  exact finiteVolumeBBFColorChart_response_of_linearBound
    (Γ := Γ) (twist := twist) (g := g) (U := U) (V := V)
    (κ := κ) (ρ := ρ) (s := s) (cΓ := cΓ) (lam := lam) (ζ := ζ)
    (htwist := htwist) (ht := ht) (hg := hg) (hU := hU) (hV := hV)
    (hκ := hκ) (hρ := hρ) (hs := hs) (hcΓ := hcΓ) (hlam := hlam')
    (hgl := hgl) (hζ := hζ) (hreserve := hreserve)
    linear bulkCorrection R 3 hR hb x y hx hy

/-- The complete step's series is the sum of its selected one-input
and branching charts. In particular the response constant applies to
the literal chart sum. -/
theorem finiteVolumeBBFColorChartSum_response
    (hlam' : 0 < lam) (bulkCorrection : FiniteVolumeJetChart Γ) (R : ℝ)
    (hR : lam * R ≤ 1) (x y : FiniteVolumeJetChart Γ) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    let F (u : FiniteVolumeJetChart Γ) :=
      (∑' n, finiteVolumeBBFColorChartSum Γ twist κ ρ s cΓ hρ hs ζ g (r := 0)
        (fun _ => n) (fun _ => u)) +
      (∑' k, ∑' d, finiteVolumeBBFColorChartSum Γ twist κ ρ s cΓ hρ hs ζ g (r := k + 1)
        d (fun _ => u)) - bulkCorrection
    ‖F x - F y‖ ≤ 8 * ‖x - y‖ := by
  intro F
  have h := finiteVolumeBBFColorChart_step_response
    (Γ := Γ) (twist := twist) (g := g) (U := U) (V := V)
    (κ := κ) (ρ := ρ) (s := s) (cΓ := cΓ) (lam := lam) (ζ := ζ)
    (htwist := htwist) (ht := ht) (hg := hg) (hU := hU) (hV := hV)
    (hκ := hκ) (hρ := hρ) (hs := hs) (hcΓ := hcΓ) (hlam := hlam)
    (hgl := hgl) (hζ := hζ) (hreserve := hreserve) hlam' bulkCorrection R hR x y hx hy
  dsimp only [F, finiteVolumeBBFColorChartLinear, finiteVolumeBBFColorChartHomogeneous,
    LinearMap.mkContinuous_apply, MultilinearMap.coe_mkContinuous, LinearMap.coe_mk,
    MultilinearMap.coe_mk, MultilinearMap.toLinearMap] at h ⊢
  have hupdate (u : FiniteVolumeJetChart Γ) :
      Function.update (fun _ : Fin 1 => (0 : FiniteVolumeJetChart Γ)) 0 u = fun _ => u := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    simp
  simp only [hupdate, finiteVolumeBBFColorChartSumMultilinear_apply] at h
  exact h

end Linear

end TiltedIsing.Impl.RG
