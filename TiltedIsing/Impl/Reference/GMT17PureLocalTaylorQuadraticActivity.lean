-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityStep
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalAverage
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorWordSupport
import Mathlib.Tactic

/-! # Physical activity of a finite local quadratic correction

Each pair is pinned at one common site. The value coefficient costs
one inverse momentum scale. The two first derivatives have a
scale-independent engineering weight. The cell area is explicit.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

variable {N : ℕ} (L : ℝ) (k : ℕ) (κ ρ : ℝ)

private theorem diameterActivity_smul (c : ℂ) (V : Algebra (taylorJetDim N))
    (g : Fin (2*taylorJetDim N)) :
    taylorJetDiameterPhysicalActivity L N k κ ρ (c • V) g =
      ENNReal.ofReal ‖c‖ * taylorJetDiameterPhysicalActivity L N k κ ρ V g := by
  unfold taylorJetDiameterPhysicalActivity rootedJetActivity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, mul_assoc,
    ENNReal.ofReal_mul (norm_nonneg c)]

private theorem diameterActivity_sum_le {A : Type*} (s : Finset A)
    (V : A → Algebra (taylorJetDim N)) (g : Fin (2*taylorJetDim N)) :
    taylorJetDiameterPhysicalActivity L N k κ ρ (∑ a ∈ s, V a) g ≤
      ∑ a ∈ s, taylorJetDiameterPhysicalActivity L N k κ ρ (V a) g := by
  classical
  unfold taylorJetDiameterPhysicalActivity rootedJetActivity
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun S _ => ?_
  let t : ℝ := ((2 : ℝ)^k)⁻¹
  let q : ℝ := t ^ ((S.card : ℝ) / 2 - 2) *
    t ^ (∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2)
  have hq : 0 ≤ q := by dsimp [q, t]; positivity
  let W := ENNReal.ofReal (ρ^S.card) * taylorJetDiameterWeight L N k κ S
  simp only [map_sum, Finsupp.finsetSum_apply]
  change ENNReal.ofReal (‖∑ a ∈ s, (monomialBasis _).repr (V a) S‖ * q) * W ≤
    ∑ a ∈ s, ENNReal.ofReal (‖(monomialBasis _).repr (V a) S‖ * q) * W
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (norm_nonneg _) hq),
    ← Finset.sum_mul]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hq)) le_rfl

private theorem diameterActivity_onsite_pair (p : ProbeSite N) (o : TaylorJetOrder)
    (g : Fin (2*taylorJetDim N)) :
    let a : TaylorTrimLeg N := ⟨true, (p,0)⟩
    let b : TaylorTrimLeg N := ⟨false, (p,o)⟩
    taylorJetDiameterPhysicalActivity L N k κ ρ (a.field * b.field) g =
      if g ∈ ({a.index,b.index} : Finset _) then
        ENNReal.ofReal (ρ^2 * (((2 : ℝ)^k)⁻¹) ^ taylorJetDegree o * (2 : ℝ)^k) else 0 := by
  classical
  dsimp only
  let a : TaylorTrimLeg N := ⟨true,(p,0)⟩
  let b : TaylorTrimLeg N := ⟨false,(p,o)⟩
  let S : Finset (Fin (2*taylorJetDim N)) := {a.index,b.index}
  have hne : a.index ≠ b.index := by
    intro h
    have h' := congrArg genBlack h
    simp [TaylorTrimLeg.genBlack_index, a, b] at h'
  have hc : S.card = 2 := by simp [S, hne]
  let f : Fin 2 → Fin (2*taylorJetDim N) := ![a.index,b.index]
  have hf : Function.Injective f := by
    intro i j h
    revert h
    fin_cases i <;> fin_cases j <;> simp [f, hne, Ne.symm hne]
  obtain ⟨ε, hε⟩ := prod_ι_single_eq_sign_smul S 2 hc f hf (by
    intro i
    fin_cases i <;> simp [S,f])
  have hprod : a.field * b.field = ((ε : ℤ) : ℂ) • monomialBasis (taylorJetDim N) S := by
    simpa [f, List.ofFn_succ, TaylorTrimLeg.field_eq_generator] using hε
  change taylorJetDiameterPhysicalActivity L N k κ ρ (a.field * b.field) g = _
  rw [hprod, diameterActivity_smul]
  have hs : ‖((ε : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or ε with he | he <;> simp [he]
  rw [hs, ENNReal.ofReal_one, one_mul]
  have hd : S.image (taylorJetPosition L N k) = {scaleTorusPoint L N k p.1} := by
    simp [S, taylorJetPosition, TaylorTrimLeg.genSite_index, a, b]
  have hw : taylorJetDiameterWeight L N k κ S = 1 := by
    rw [taylorJetDiameterWeight, hd]
    simp
  have hdeg :
      (∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) = taylorJetDegree o := by
    simp [S, hne, TaylorTrimLeg.genSite_index, a, b, taylorJetDegree]
  change _ = if g ∈ S then _ else 0
  unfold taylorJetDiameterPhysicalActivity rootedJetActivity
  by_cases hg : g ∈ S
  · rw [ite_eq_left hg, Finset.sum_eq_single S]
    · simp only [Module.Basis.repr_self, Finsupp.single_eq_same, norm_one, one_mul, hc, hdeg, hw,
        mul_one, Nat.cast_ofNat]
      rw [show (2 : ℝ) / 2 - 2 = -1 by norm_num, Real.rpow_neg (by positivity), Real.rpow_one, inv_inv,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ)^k * (((2 : ℝ)^k)⁻¹)^taylorJetDegree o)]
      congr 1
      ring
    · intro T _ hTS
      simp [Module.Basis.repr_self, Ne.symm hTS]
    · simp [hg]
  · rw [ite_eq_right hg]
    apply Finset.sum_eq_zero
    intro T hT
    have hTS : T ≠ S := fun h => hg (h ▸ (Finset.mem_filter.mp hT).2)
    simp [Module.Basis.repr_self, Ne.symm hTS]

/-- A single coordinate-order quadratic, summed over the sampled sites,
has the engineering weight of degree two with that derivative order. -/
theorem taylorJetDiameterPhysicalActivity_quadraticComponent_le
    (o : TaylorJetOrder) (f : ℤˣ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ w, ‖f w‖ ≤ M) (g : Fin (2*taylorJetDim N)) :
    taylorJetDiameterPhysicalActivity L N k κ ρ
      (((L : ℂ)/N)^2 • ∑ p : ProbeSite N, f p.2 •
        (taylorJetGenerator N true (p,0) * taylorJetGenerator N false (p,o))) g ≤
      ENNReal.ofReal ((L/N)^2 * M * ρ^2 *
        (((2 : ℝ)^k)⁻¹)^taylorJetDegree o * (2 : ℝ)^k) := by
  classical
  let S (p : ProbeSite N) : Finset (Fin (2*taylorJetDim N)) :=
    {(⟨true,(p,0)⟩ : TaylorTrimLeg N).index, (⟨false,(p,o)⟩ : TaylorTrimLeg N).index}
  let A : ℝ := ρ^2 * (((2 : ℝ)^k)⁻¹)^taylorJetDegree o * (2 : ℝ)^k
  let p₀ := ((taylorJetEquiv N).symm (genSite g)).1
  rw [diameterActivity_smul]
  refine (mul_le_mul' le_rfl (diameterActivity_sum_le L k κ ρ _ _ g)).trans ?_
  have hsum :
      (∑ p : ProbeSite N, taylorJetDiameterPhysicalActivity L N k κ ρ
        (f p.2 • (taylorJetGenerator N true (p,0) * taylorJetGenerator N false (p,o))) g) ≤
      ENNReal.ofReal (M * A) := by
    change (∑ p : ProbeSite N, taylorJetDiameterPhysicalActivity L N k κ ρ
      (f p.2 • ((⟨true,(p,0)⟩ : TaylorTrimLeg N).field *
        (⟨false,(p,o)⟩ : TaylorTrimLeg N).field)) g) ≤ _
    simp only [diameterActivity_smul]
    simp_rw [diameterActivity_onsite_pair L k κ ρ]
    rw [Finset.sum_eq_single p₀]
    · by_cases h : g ∈ S p₀
      · simp only [S] at h
        rw [ite_eq_left h, ENNReal.ofReal_mul hM]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hf _)) le_rfl
      · simp [S] at h
        simp [h]
    · intro p _ hp
      have h : g ∉ S p := by
        intro hg
        apply hp
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with h | h <;>
          simp [p₀, h, TaylorTrimLeg.genSite_index]
      simp [S] at h
      simp [h]
    · simp
  apply (mul_le_mul' le_rfl hsum).trans
  have hcell : ‖((L : ℂ)/N)^2‖ = (L/N)^2 := by
    rw [norm_pow, norm_div, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
    rw [← sq_abs (L/(N : ℝ)), abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N)]
  rw [hcell, ← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by dsimp only [A]; ring)

/-- The on-site quadratic with both first derivatives has a rooted
bound with cost (2^k) on its value and unit cost on its slopes. -/
theorem taylorJetDiameterPhysicalActivity_localQuadratic_le
    (ν : ℤˣ → ℂ) (γ : ℤˣ → ℂ × ℂ) (M U V : ℝ)
    (hM : 0 ≤ M) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hν : ∀ w, ‖ν w‖ ≤ M) (hγ₁ : ∀ w, ‖(γ w).1‖ ≤ U)
    (hγ₂ : ∀ w, ‖(γ w).2‖ ≤ V) (g : Fin (2*taylorJetDim N)) :
    taylorJetDiameterPhysicalActivity L N k κ ρ
      (((L : ℂ)/N)^2 • taylorJetLocalQuadratic N ν γ) g ≤
      ENNReal.ofReal ((L/N)^2 * ρ^2 * (2^k * M + U + V)) := by
  let Q (o : TaylorJetOrder) (f : ℤˣ → ℂ) :=
    ((L : ℂ)/N)^2 • ∑ p : ProbeSite N, f p.2 •
      (taylorJetGenerator N true (p,0) * taylorJetGenerator N false (p,o))
  have he : ((L : ℂ)/N)^2 • taylorJetLocalQuadratic N ν γ =
      (Q 0 ν + Q (1,0) fun w => (γ w).1) + Q (0,1) fun w => (γ w).2 := by
    simp only [taylorJetLocalQuadratic, Q, ProbeSite, show (0 : TaylorJetOrder) = (0,0) from rfl,
      Fintype.sum_prod_type, mul_add,
      mul_smul_comm, Finset.sum_add_distrib, smul_add]
  have hpow : (2 : ℝ)^k ≠ 0 := by positivity
  have h₀ := taylorJetDiameterPhysicalActivity_quadraticComponent_le L k κ ρ 0 ν M hM hν g
  have h₁ := taylorJetDiameterPhysicalActivity_quadraticComponent_le L k κ ρ (1,0)
    (fun w => (γ w).1) U hU hγ₁ g
  have h₂ := taylorJetDiameterPhysicalActivity_quadraticComponent_le L k κ ρ (0,1)
    (fun w => (γ w).2) V hV hγ₂ g
  simp only [show taylorJetDegree (0 : TaylorJetOrder) = 0 from rfl, pow_zero, mul_one] at h₀
  simp only [show taylorJetDegree ((1,0) : TaylorJetOrder) = 1 from rfl, pow_one,
    mul_assoc, inv_mul_cancel₀ hpow, mul_one] at h₁
  simp only [show taylorJetDegree ((0,1) : TaylorJetOrder) = 1 from rfl, pow_one,
    mul_assoc, inv_mul_cancel₀ hpow, mul_one] at h₂
  rw [he]
  refine (taylorJetDiameterPhysicalActivity_add_le L N k κ ρ _ _ _).trans
    (add_le_add ((taylorJetDiameterPhysicalActivity_add_le L N k κ ρ _ _ _).trans
      (add_le_add h₀ h₁)) h₂) |>.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end TiltedIsing.Impl.Reference.GMT20Parameters
