-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksOneStepIdentification
import TiltedIsing.Impl.RG.JetKernelTrimScalar
import Mathlib.Tactic

/-! # The signed curvature pencil with the physical sampling instance

The closed-disc bound and coefficientwise summation of the selected
curvature data use the sampling kernel of the physical chart. Validity
of that sampler replaces the scale test for the default circular kernel.
-/

public section

namespace TiltedIsing.Impl.RG

open Classical Metric
open scoped BigOperators ENNReal

variable [JetSamplingKernel]

/-- Joint absolute convergence for the ordered sampled Taylor
integrand, with the tree index kept inside the same summability claim. -/
private theorem curvature_jointTaylor_summable {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (j : Fin (n + 2))
    (m : JetMultiIndex) (c : ℂ) (y : ℤ × ℤ) :
    Summable (fun ix : I × RGAnchoredPositionTuple (n + 1) =>
      ‖(K ix.1).value (n + 2) a ix.2.val * jetTaylorMonomial (ix.2.val j) m * c *
        jetTaylorSampling D k m.order (ix.2.val j) y‖) := by
  obtain ⟨C, hC, hb⟩ := jetTaylorSampling_norm_bound
  have hm := jetKernelTree_joint_moment_summable K κ ρ s hκ hρ hs hK n a m.order m.property
  apply (hm.mul_right (‖c‖ * C)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro ix
  simp only [norm_mul]
  have hmon := jetTaylorMonomial_norm_le_diameter ix.2 j m
  have hsam := hb D k hd m.order (ix.2.val j) y
  have hh := mul_le_mul hmon hsam (norm_nonneg _)
    (by positivity : 0 ≤ (jetPositionDiameter ix.2.val : ℝ) ^ m.order)
  calc
    _ = ‖(K ix.1).value (n + 2) a ix.2.val‖ * ‖c‖ *
        (‖jetTaylorMonomial (ix.2.val j) m‖ *
          ‖jetTaylorSampling D k m.order (ix.2.val j) y‖) := by ring
    _ ≤ ‖(K ix.1).value (n + 2) a ix.2.val‖ * ‖c‖ *
        ((jetPositionDiameter ix.2.val : ℝ) ^ m.order * C) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
/-- Quadratic Taylor coefficients commute with a normal tree sum. -/
private theorem curvature_quadraticTrim_tsum {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (a : Fin 2 → JetLeg) (y : ℤ × ℤ) :
    Summable (fun i => (K i).quadraticTrimCoefficient D k a y) ∧
      (JetKernel.tsum K).quadraticTrimCoefficient D k a y =
        ∑' i, (K i).quadraticTrimCoefficient D k a y := by
  let P := fun (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex) =>
    (∑ i, (b i).order) < 2 ∧ m.order = 2 - ∑ i, (b i).order ∧
      (a 0).2 = b 0 ∧ (a 1).2.val = (b 1).val + m.val
  let F := fun (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex) (i : I) (z : ℤ × ℤ) =>
    (K i).value 2 (fun j => ((a j).1, b j)) ![0,z] * jetTaylorMonomial z m *
      (Nat.factorial m.order : ℂ) * jetTaylorSampling D k m.order z y
  have hJ (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex) :
      Summable (Function.uncurry (F b m)) := by
    have hh := curvature_jointTaylor_summable K κ ρ s hκ hρ hs hK D k hd
      0 (fun j => ((a j).1, b j)) 1 m (Nat.factorial m.order : ℂ) y
    have he := hh.comp_injective
      (Equiv.prodCongr (Equiv.refl I) jetQuadraticRelativeEquiv.symm).injective
    exact he.of_norm
  have hterm (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex) :
      Summable (fun i => if P b m then ∑' z, F b m i z else 0) := by
    by_cases hp : P b m
    · simpa only [ite_eq_left hp, Function.uncurry] using (hJ b m).prod
    · simp only [ite_eq_right hp]; exact summable_zero
  have hsum : Summable (fun i => ∑ b : Fin 2 → JetMultiIndex, ∑ m : JetMultiIndex,
      if P b m then ∑' z, F b m i z else 0) :=
    summable_sum (fun b _ => summable_sum (fun m _ => hterm b m))
  refine ⟨hsum, ?_⟩
  change (JetKernel.tsum K).quadraticTrimCoefficient D k a y =
    ∑' i, ∑ b : Fin 2 → JetMultiIndex, ∑ m : JetMultiIndex,
      if P b m then ∑' z, F b m i z else 0
  rw [Summable.tsum_finsetSum
    (fun b _ => summable_sum (fun m _ => hterm b m))]
  unfold JetKernel.quadraticTrimCoefficient
  apply Finset.sum_congr rfl
  intro b _
  rw [Summable.tsum_finsetSum (fun m _ => hterm b m)]
  apply Finset.sum_congr rfl
  intro m _
  change (if P b m then _ else 0) = _
  by_cases hp : P b m
  · simp only [ite_eq_left hp]
    calc
      _ = ∑' z, ∑' i, F b m i z := by
        apply tsum_congr
        intro z
        simp only [JetKernel.tsum, F, tsum_mul_right]
      _ = _ := (hJ b m).tsum_comm
  · simp [hp]

set_option backward.isDefEq.respectTransparency false in
/-- Quartic Taylor coefficients commute with a normal tree sum, with
the same ordered telescope support and zero-jet input words. -/
private theorem curvature_quarticTrim_tsum {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ) :
    Summable (fun i => (K i).quarticTrimCoefficient D k a x) ∧
      (JetKernel.tsum K).quarticTrimCoefficient D k a x =
        ∑' i, (K i).quarticTrimCoefficient D k a x := by
  let P := fun (j : Fin 3) (e : Fin 2) =>
    ∀ i : Fin 4, (a i).2 = if i = j.succ then JetMultiIndex.unit e else JetMultiIndex.zero
  let F := fun (j : Fin 3) (e : Fin 2) (i : I) (z : RGAnchoredPositionTuple 3) =>
    if jetQuarticTelescopeSupport j x z then
      (K i).value 4 (fun v => ((a v).1, JetMultiIndex.zero)) z.val *
        jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
          jetTaylorSampling D k 1 (z.val j.succ) (x j.succ) else 0
  have hJ (j : Fin 3) (e : Fin 2) : Summable (Function.uncurry (F j e)) := by
    have he : (JetMultiIndex.unit e).order = 1 := by
      fin_cases e <;> simp [JetMultiIndex.unit, JetMultiIndex.order]
    have hh := curvature_jointTaylor_summable K κ ρ s hκ hρ hs hK D k hd
      2 (fun v => ((a v).1, JetMultiIndex.zero)) j.succ (JetMultiIndex.unit e) 1 (x j.succ)
    simp only [he, mul_one] at hh
    apply hh.of_norm_bounded
    intro iz
    dsimp [F, Function.uncurry]
    split_ifs <;> simp only [norm_zero, le_refl, norm_nonneg]
  have hterm (j : Fin 3) (e : Fin 2) :
      Summable (fun i => if P j e then ∑' z, F j e i z else 0) := by
    by_cases hp : P j e
    · simpa only [ite_eq_left hp, Function.uncurry] using (hJ j e).prod
    · simp only [ite_eq_right hp]; exact summable_zero
  have hsum : Summable (fun i => ∑ j : Fin 3, ∑ e : Fin 2,
      if P j e then ∑' z, F j e i z else 0) :=
    summable_sum (fun j _ => summable_sum (fun e _ => hterm j e))
  refine ⟨hsum, ?_⟩
  change (JetKernel.tsum K).quarticTrimCoefficient D k a x =
    ∑' i, ∑ j : Fin 3, ∑ e : Fin 2, if P j e then ∑' z, F j e i z else 0
  rw [Summable.tsum_finsetSum
    (fun j _ => summable_sum (fun e _ => hterm j e))]
  unfold JetKernel.quarticTrimCoefficient
  apply Finset.sum_congr rfl
  intro j _
  rw [Summable.tsum_finsetSum (fun e _ => hterm j e)]
  apply Finset.sum_congr rfl
  intro e _
  change (if P j e then _ else 0) = _
  by_cases hp : P j e
  · simp only [ite_eq_left hp]
    calc
      _ = ∑' z, ∑' i, F j e i z := by
        apply tsum_congr
        intro z
        by_cases hz : jetQuarticTelescopeSupport j x z
        · simp only [F, ite_eq_left hz, JetKernel.tsum, tsum_mul_right]
        · simp [F, hz]
      _ = _ := (hJ j e).tsum_comm
  · simp [hp]

set_option backward.isDefEq.respectTransparency false in
/-- The actual infinite trimming identity. The hypothesis is the
positive total norm at one scale, not a signed-sum identity or a
termwise convergence assumption. The target scale remains the original
shell index k throughout. -/
private theorem curvature_trim_tsum {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k) :
    (JetKernel.tsum K).trim D k = JetKernel.tsum (fun i => (K i).trim D k) := by
  have hrel (n : ℕ) (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
      Summable (fun i => (K i).trimRelativeCoefficients D k n a x) ∧
        (JetKernel.tsum K).trimRelativeCoefficients D k n a x =
          ∑' i, (K i).trimRelativeCoefficients D k n a x := by
    rcases n with _ | _ | _ | _ | n <;> simp only [JetKernel.trimRelativeCoefficients]
    · exact ⟨summable_zero, tsum_zero.symm⟩
    · split_ifs
      · exact curvature_quadraticTrim_tsum K κ ρ s hκ hρ hs hK D k hd a _
      · exact ⟨summable_zero, tsum_zero.symm⟩
    · exact ⟨summable_zero, tsum_zero.symm⟩
    · split_ifs
      · exact curvature_quarticTrim_tsum K κ ρ s hκ hρ hs hK D k hd a _
      · exact ⟨summable_zero, tsum_zero.symm⟩
    · exact ⟨summable_zero, tsum_zero.symm⟩
  obtain ⟨hrem, herem⟩ := jetKernelTree_ofRelative_tsum p
    (fun i => (K i).trimRelativeCoefficients D k) (fun n a x => (hrel n a x).1)
  have hret (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      Summable (fun i => (K i).retainIrrelevant.value n a x) := by
    change Summable (fun i => if jetIrrelevantWord a then (K i).value n a x else 0)
    split_ifs
    · rcases n with _ | _ | n
      · have hz : ∀ i, (K i).value 0 a x = 0 := fun i => (K i).support 0 a (by omega) x
        simp only [hz]; exact summable_zero
      · have hz : ∀ i, (K i).value 1 a x = 0 := fun i => (K i).support 1 a (by omega) x
        simp only [hz]; exact summable_zero
      · exact JetKernel.coefficient_summable_of_sum_normAt_lt_top K κ ρ s hρ hs hK n a x
    · exact summable_zero
  have hfun : (JetKernel.tsum K).trimRelativeCoefficients D k =
      fun n a x => ∑' i, (K i).trimRelativeCoefficients D k n a x := by
    funext n a x
    exact (hrel n a x).2
  unfold JetKernel.trim
  rw [hfun, herem]
  apply JetKernel.ext_value
  funext n a x
  change (if jetIrrelevantWord a then ∑' i, (K i).value n a x else 0) +
    (∑' i, (JetKernel.ofRelative p ((K i).trimRelativeCoefficients D k)).value n a x) =
    ∑' i, ((K i).retainIrrelevant.value n a x +
      (JetKernel.ofRelative p ((K i).trimRelativeCoefficients D k)).value n a x)
  rw [(hret n a x).tsum_add (hrem n a x)]
  congr 1
  change (if jetIrrelevantWord a then ∑' i, (K i).value n a x else 0) =
    ∑' i, if jetIrrelevantWord a then (K i).value n a x else 0
  split_ifs <;> simp

/-- Trimming commutes with finite sums of finite-norm kernels. -/
private theorem curvature_trim_sum {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (u : Finset I) (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : ∀ i ∈ u, (K i).FiniteAt κ ρ s)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k) :
    (∑ i ∈ u, K i).trim D k = ∑ i ∈ u, (K i).trim D k := by
  have hz (L : JetKernel p) : L.smul 0 = 0 := by
    apply JetKernel.ext_value
    funext n a x
    exact zero_mul _
  have hzero : (0 : JetKernel p).trim D k = 0 := by
    have hh := JetKernel.trim_smul (JetKernel.zero p) 0 D k
    rw [hz, hz] at hh
    exact hh
  have hfin (v : Finset I) : (∀ i ∈ v, (K i).FiniteAt κ ρ s) →
      (∑ i ∈ v, K i).FiniteAt κ ρ s := by
    induction v using Finset.induction_on with
    | empty =>
      intro _
      change (JetKernel.zero p).normAt κ ρ s < ⊤
      rw [JetKernel.zero_normAt]
      exact ENNReal.zero_lt_top
    | @insert i v hi ih =>
      intro hv
      rw [Finset.sum_insert hi]
      exact (hv i (by simp)).add (ih (fun j hj => hv j (Finset.mem_insert_of_mem hj))) hs.le
  revert hK
  induction u using Finset.induction_on with
  | empty => intro _; simpa only [Finset.sum_empty] using hzero
  | @insert i u hi ih =>
    intro hK
    have hf := hfin u (fun j hj => hK j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    rw [show (K i + ∑ j ∈ u, K j).trim D k = _ from
      JetKernel.trim_add_of_finiteAt (hK i (by simp)) hf hκ hρ hs D k hd]
    rw [ih (fun j hj => hK j (Finset.mem_insert_of_mem hj))]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- A finite interpolation identity passes through trimming, in the
full finite-kernel chart, using proved Taylor summability. -/
private theorem curvature_liftTrim_interpolation
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
    {J : Type*} [Fintype J] [DecidableEq J] (v : J → ℂ) (K : ℂ → JetKernel p)
    (hfinite : ∀ j, (K (v j)).FiniteAt Q.κ Q.ρ Q.s)
    (D : InfraredShellData) (k : ℕ) (hk : JetSamplingKernel.Valid D k)
    (htrimfinite : ∀ j, ((K (v j)).trim D k).FiniteAt Q.κ Q.ρ Q.s)
    (hinterp : ∀ θ, K θ = ∑ j : J, (Lagrange.basis Finset.univ v j).eval θ • K (v j)) :
    ∃ F : ℂ → JetKernelTreeFiniteSpace p Q,
      Differentiable ℂ F ∧ ∀ θ, (F θ).val = (K θ).trim D k := by
  have hi (θ : ℂ) : (K θ).trim D k = ∑ j : J,
      (Lagrange.basis Finset.univ v j).eval θ • (K (v j)).trim D k := by
    rw [hinterp θ]
    have hh := curvature_trim_sum Finset.univ
      (fun j => (Lagrange.basis Finset.univ v j).eval θ • K (v j))
      Q.κ Q.ρ Q.s hκ Q.rho_pos Q.scale_pos
      (fun j _ => (hfinite j).smul ((Lagrange.basis Finset.univ v j).eval θ)) D k hk
    rw [hh]
    apply Finset.sum_congr rfl
    intro j _
    exact JetKernel.trim_smul _ _ D k
  exact jetPropagatorMark_lift_interpolation Q v (fun θ => (K θ).trim D k)
    (fun _ => JetKernel.trim_isIrrelevant _ D k) htrimfinite hi


set_option backward.isDefEq.respectTransparency false in
/-- A common pretrim envelope bounds the lifted polynomial path. -/
private theorem curvature_liftTrim_bounded
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
    {J : Type*} [Fintype J] [DecidableEq J] (v : J → ℂ) (K : ℂ → JetKernel p)
    (R U CR : ℝ) (hU : 0 ≤ U) (hCR : 0 ≤ CR)
    (hv : ∀ j, ‖v j‖ ≤ R)
    (hb : ∀ θ, ‖θ‖ ≤ R → (K θ).pretrimNorm Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal U)
    (D : InfraredShellData) (k : ℕ) (hk : JetSamplingKernel.Valid D k)
    (ht : ∀ L : JetKernel p, (L.trim D k).normAt Q.κ Q.ρ Q.s ≤
      ENNReal.ofReal CR * L.pretrimNorm Q.κ Q.ρ (2 * Q.s))
    (hi : ∀ θ, K θ = ∑ j : J, (Lagrange.basis Finset.univ v j).eval θ • K (v j)) :
    ∃ F : ℂ → JetKernelTreeFiniteSpace p Q, Differentiable ℂ F ∧
      (∀ θ, (F θ).val = (K θ).trim D k) ∧ (∀ θ, ‖θ‖ ≤ R → ‖F θ‖ ≤ CR * U) := by
  have hn (j : J) : (K (v j)).FiniteAt Q.κ Q.ρ Q.s := by
    have hh := JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ.le
      (by positivity [Q.scale_pos] : 0 ≤ 2 * Q.s)
      ((hb (v j) (hv j)).trans_lt ENNReal.ofReal_lt_top)
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hh
  obtain ⟨F, hF, he⟩ := curvature_liftTrim_interpolation Q hκ v K hn D k hk
    (fun j => (ht _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((hb (v j) (hv j)).trans_lt ENNReal.ofReal_lt_top))) hi
  refine ⟨F, hF, he, ?_⟩
  intro θ hθ
  change ((F θ).val.normAt Q.κ Q.ρ Q.s).toReal ≤ _
  rw [he θ]
  have hh := (ht (K θ)).trans (mul_le_mul_right (hb θ hθ) _)
  rw [← ENNReal.ofReal_mul hCR] at hh
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hCR hU))

/-- Actual selected trimmed datum: polynomiality, Banach-valued
analyticity and a theta-independent norm envelope, all from the
primitive shell records and the already proved linear trimming estimate. -/
private theorem curvature_trimmedDatum_path
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
    (g δg : JetKernelOneStepPairingData p) (c₁ cΓ d : ℝ) (ζ : ℂ)
    (S : JetKernelTreeShellControl g Q.κ (2 * Q.s) c₁ cΓ)
    (T : JetKernelTreeShellControl δg Q.κ (2 * Q.s) (d * c₁) (d * cΓ))
    (hd : 0 < d) (hζ : ζ ≠ 0)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt Q.κ Q.ρ (2 * Q.s))
    (D : InfraredShellData) (k : ℕ) (hk : JetSamplingKernel.Valid D k)
    (CR : ℝ) (hCR : 0 ≤ CR)
    (htrim : ∀ L : JetKernel p, (L.trim D k).normAt Q.κ Q.ρ Q.s ≤
      ENNReal.ofReal CR * L.pretrimNorm Q.κ Q.ρ (2 * Q.s)) :
    ∃ F : ℂ → JetKernelTreeFiniteSpace p Q,
      Differentiable ℂ F ∧
      (∀ θ, (F θ).val =
        (jetPropagatorMarkNormalizedDatum a g δg K ζ θ).trim D k) ∧
      (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ CR *
        jetPropagatorMarkCanonicalEnvelope a K Q.κ Q.ρ (2 * Q.s) (2 * c₁) (2 * cΓ) ζ) := by
  let v := jetPropagatorMarkNodes d a.pairs
  let N := jetPropagatorMarkNormalizedDatum a g δg K ζ
  let U := jetPropagatorMarkCanonicalEnvelope a K Q.κ Q.ρ (2 * Q.s) (2 * c₁) (2 * cΓ) ζ
  have hU : 0 ≤ U := jetPropagatorMarkCanonicalEnvelope_nonneg a K Q.κ Q.ρ (2 * Q.s)
    (2 * c₁) (2 * cΓ) ζ Q.rho_pos (by positivity [Q.scale_pos])
    (by positivity [S.line_pos]) (by positivity [S.gram_pos])
  have hbound (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹) :
      (N θ).pretrimNorm Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal U :=
    jetPropagatorMarkNormalizedDatum_pretrim_bound a g δg Q.κ Q.ρ (2 * Q.s) c₁ cΓ d ζ
      S T hd Q.rho_pos hζ K hK θ hθ
  exact curvature_liftTrim_bounded Q hκ v N d⁻¹ U CR hU hCR
    (jetPropagatorMarkNodes_norm_le d a.pairs hd) hbound D k hk htrim
    (jetPropagatorMarkNormalizedDatum_interpolation a g δg Q.κ Q.ρ (2 * Q.s)
      c₁ cΓ d ζ S T hd Q.rho_pos K hK)

/-- The trimmed physical data form a normally convergent analytic
series with the common one-step bound. -/
private theorem curvature_oneStep_normal_series
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
    (g δg : JetKernelOneStepPairingData p) (c₁ cΓ d ε x : ℝ) (ζ : ℂ)
    (S : JetKernelTreeShellControl g Q.κ (2 * Q.s) c₁ cΓ)
    (T : JetKernelTreeShellControl δg Q.κ (2 * Q.s) (d * c₁) (d * cΓ))
    (hd : 0 < d) (hx : 0 ≤ x) (hζ0 : ζ ≠ 0)
    (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * cΓ) / Q.ρ) ≤ 1)
    (V : JetKernel p) (hV : V.normAt Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal x)
    (hsmall : ((2 * c₁) / (2 * cΓ)) * x ≤ 1)
    (D : InfraredShellData) (k : ℕ) (hk : JetSamplingKernel.Valid D k)
    (CR : ℝ) (hCR : 0 ≤ CR)
    (htrim : ∀ L : JetKernel p, (L.trim D k).normAt Q.κ Q.ρ Q.s ≤
      ENNReal.ofReal CR * L.pretrimNorm Q.κ Q.ρ (2 * Q.s)) :
    let M := CR * (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / Q.ρ) ^ 2 * x +
      2 * ((2 * c₁) / (2 * cΓ)) * x ^ 2)
    ∃ F : ℂ → JetKernelTreeFiniteSpace p Q,
      DiffContOnCl ℂ F (ball 0 d⁻¹) ∧
      (∀ θ, ‖θ‖ ≤ d⁻¹ → (F θ).val = JetKernel.tsum
        (fun t => (jetPropagatorMarkOneStepDatum g δg V ζ θ t).trim D k)) ∧
      (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ M) := by
  dsimp only
  let u := jetPropagatorMarkOneStepEnvelope V Q.κ Q.ρ (2 * Q.s) (2 * c₁) (2 * cΓ) ζ
  have hu := jetPropagatorMarkOneStepEnvelope_summable V Q.κ Q.ρ (2 * Q.s)
    (2 * c₁) (2 * cΓ) ε x ζ Q.rho_pos (by positivity [Q.scale_pos])
    (by positivity [S.line_pos]) (by positivity [S.gram_pos]) hx hε hζ hreserve hV hsmall
  have hp (t : JetPropagatorMarkOneStepIndex) :
      ∃ F : ℂ → JetKernelTreeFiniteSpace p Q, Differentiable ℂ F ∧
        (∀ θ, (F θ).val = (jetPropagatorMarkOneStepDatum g δg V ζ θ t).trim D k) ∧
        (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ CR * u t) := by
    cases t with
    | inl z =>
      exact curvature_trimmedDatum_path z.datum Q hκ g δg c₁ cΓ d ζ S T hd hζ0
        (fun _ => V) (fun _ => hV.trans_lt ENNReal.ofReal_lt_top) D k hk CR hCR htrim
    | inr t =>
      exact curvature_trimmedDatum_path t.2 Q hκ g δg c₁ cΓ d ζ S T hd hζ0
        (fun _ => V) (fun _ => hV.trans_lt ENNReal.ofReal_lt_top) D k hk CR hCR htrim
  choose f hf he hb using hp
  have hU : Summable (fun t => CR * u t) := hu.1.mul_left CR
  have hM := mul_le_mul_of_nonneg_left hu.2 hCR
  rw [← tsum_mul_left] at hM
  let F := fun θ => ∑' t, f t θ
  have hbound t θ (hθ : θ ∈ closedBall (0 : ℂ) d⁻¹) : ‖f t θ‖ ≤ CR * u t :=
    hb t θ (by simpa using hθ)
  have hdiff := jetPropagatorMark_series_diffContOnCl f (fun t => CR * u t)
    d hd hU (fun t => (hf t).diffContOnCl) hbound
  refine ⟨F, hdiff, ?_, ?_⟩
  · intro θ hθ
    have hsθ := hU.of_nonneg_of_le (fun t => norm_nonneg (f t θ)) (fun t => hb t θ hθ)
    simpa only [he] using jetKernelTreeFiniteSpace_tsum_val Q (fun t => f t θ) hsθ
  · intro θ hθ
    have hsθ := hU.of_nonneg_of_le (fun t => norm_nonneg (f t θ)) (fun t => hb t θ hθ)
    exact (norm_tsum_le_tsum_norm hsθ).trans
      ((hsθ.tsum_le_tsum (fun t => hb t θ hθ) hU).trans hM)

/-- Identification after trimming: normal convergence justifies both
the datum regrouping and the infinite Taylor interchange. -/
private theorem curvature_oneStepDatum_trim_tsum
    {p : Fin 2 → ℝ × ℝ} (g δg : JetKernelOneStepPairingData p)
    (V : JetKernel p) (ζ θ : ℂ) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (u : JetPropagatorMarkOneStepIndex → ℝ) (hu : Summable u) (hn : ∀ t, 0 ≤ u t)
    (hb : ∀ t, (jetPropagatorMarkOneStepDatum g δg V ζ θ t).pretrimNorm κ ρ s ≤
      ENNReal.ofReal (u t))
    (D : InfraredShellData) (k : ℕ) (hk : JetSamplingKernel.Valid D k) :
    JetKernel.tsum (fun t => (jetPropagatorMarkOneStepDatum g δg V ζ θ t).trim D k) =
      ((jetKernelCanonicalIntegration (fun _ => g.perturb δg θ)).betaKernel 0 ζ V).trim D k := by
  have hf := jetPropagatorMark_norm_sum_finite_of_envelope _ κ ρ s hκ.le hs u hu hn hb
  have hc := jetKernelTree_coefficient_summable_all _ κ ρ (s / 2) hρ (by positivity) hf
  rw [← curvature_trim_tsum _ κ ρ (s / 2) hκ hρ (by positivity) hf D k hk]
  rw [jetPropagatorMarkOneStepDatum_tsum_eq g δg V ζ θ hc]

/-- Analyticity and the Cauchy estimate for the actual trimmed nonlinear one-step output. -/
theorem coefficientRgCurvatureSampledOneStep_of_shellControl
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
    (g δg : JetKernelOneStepPairingData p) (c₁ cΓ d ε x : ℝ) (ζ : ℂ)
    (S : JetKernelTreeShellControl g Q.κ (2 * Q.s) c₁ cΓ)
    (T : JetKernelTreeShellControl δg Q.κ (2 * Q.s) (d * c₁) (d * cΓ))
    (hd : 0 < d) (hx : 0 ≤ x) (hζ0 : ζ ≠ 0)
    (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * cΓ) / Q.ρ) ≤ 1)
    (V : JetKernel p) (hV : V.normAt Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal x)
    (hsmall : ((2 * c₁) / (2 * cΓ)) * x ≤ 1)
    (D : InfraredShellData) (k : ℕ) (hk : JetSamplingKernel.Valid D k)
    (CR : ℝ) (hCR : 0 ≤ CR)
    (htrim : ∀ L : JetKernel p, (L.trim D k).normAt Q.κ Q.ρ Q.s ≤
      ENNReal.ofReal CR * L.pretrimNorm Q.κ Q.ρ (2 * Q.s)) :
    let M := CR * (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / Q.ρ) ^ 2 * x +
      2 * ((2 * c₁) / (2 * cΓ)) * x ^ 2)
    ∃ F : ℂ → JetKernelTreeFiniteSpace p Q,
      DiffContOnCl ℂ F (ball 0 d⁻¹) ∧
      (∀ θ, ‖θ‖ ≤ d⁻¹ → (F θ).val = ((jetKernelCanonicalIntegration (fun _ => g.perturb δg θ)).betaKernel 0 ζ V).trim D k) ∧
      (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ M) := by
  dsimp only
  obtain ⟨F, hF, he, hb⟩ := curvature_oneStep_normal_series Q hκ g δg c₁ cΓ d ε x ζ S T hd hx hζ0
    hε hζ hreserve V hV hsmall D k hk CR hCR htrim
  have hu := jetPropagatorMarkOneStepEnvelope_summable V Q.κ Q.ρ (2 * Q.s)
    (2 * c₁) (2 * cΓ) ε x ζ Q.rho_pos (by positivity [Q.scale_pos])
    (by positivity [S.line_pos]) (by positivity [S.gram_pos]) hx hε hζ hreserve hV hsmall
  refine ⟨F, hF, ?_, hb⟩
  intro θ hθ
  rw [he θ hθ]
  apply curvature_oneStepDatum_trim_tsum g δg V ζ θ Q.κ Q.ρ (2 * Q.s)
    hκ Q.rho_pos (by positivity [Q.scale_pos]) _ hu.1 ?_ ?_ D k hk
  · intro t
    cases t with
    | inl z =>
      exact jetPropagatorMarkCanonicalEnvelope_nonneg z.datum (fun _ => V) Q.κ Q.ρ (2 * Q.s)
        (2 * c₁) (2 * cΓ) ζ Q.rho_pos (by positivity [Q.scale_pos]) (by positivity [S.line_pos]) (by positivity [S.gram_pos])
    | inr t =>
      exact jetPropagatorMarkCanonicalEnvelope_nonneg t.2 (fun _ => V) Q.κ Q.ρ (2 * Q.s)
        (2 * c₁) (2 * cΓ) ζ Q.rho_pos (by positivity [Q.scale_pos]) (by positivity [S.line_pos]) (by positivity [S.gram_pos])
  · exact jetPropagatorMarkOneStepDatum_pretrim_le g δg Q.κ Q.ρ (2 * Q.s) c₁ cΓ d ζ
      S T hd Q.rho_pos hζ0 V (hV.trans_lt ENNReal.ofReal_lt_top) θ hθ


end TiltedIsing.Impl.RG
