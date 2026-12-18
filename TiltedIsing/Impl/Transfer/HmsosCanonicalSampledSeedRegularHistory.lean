-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedEmbeddedHistory
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedMatchedMass
import TiltedIsing.Impl.RG.TorusFirstStepImagePatchBudget
import TiltedIsing.Impl.RG.HmsosRgAssemblyCounts
import Mathlib.Tactic

/-! # The two reserves in the signed embedded history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- The relative output chart of the winding comparison pins the first
output at period zero. Its free periods are the successive coordinates
in the physical source comparison (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] def hmsosSampledUVPinnedOutputEquiv {Γ : Type*} [Zero Γ] (m : ℕ) :
    (Fin m → Γ) ≃ {δ : Fin (m + 1) → Γ // δ 0 = 0} where
  toFun x := ⟨Fin.cons (α := fun _ => Γ) 0 x, rfl⟩
  invFun x := fun j => x.val j.succ
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    funext j
    exact Fin.cases x.property.symm (fun _ => rfl) j

/-- The source-path and output-diameter bounds fit the same per-vertex
size exponent as the winding bound. The input size is at least one,
including for a free-edge source (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSourcePathVertexReserve_le
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput) (a cD η : ℝ)
    (ha : 0 ≤ a) (hη : 0 ≤ η) :
    (∏ v, Real.exp (a * Real.sqrt (torusFirstStepPatternDiam L M p v) +
      2 * cD * (rgPlanarPatternSize (p v).1 : ℝ))) ≤
      ∏ v, Real.exp ((2 * a + η + 2 * cD) * (rgPlanarPatternSize (p v).1 : ℝ)) := by
  apply Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _)
  intro v _
  let n : ℝ := rgPlanarPatternSize (p v).1
  have hn : 1 ≤ n := by
    dsimp only [n]
    exact_mod_cast (Nat.succ_le_of_lt (rgPlanarPatternSize_pos (p v).1))
  have hroot : Real.sqrt (torusFirstStepPatternDiam L M p v) ≤ 2 * n := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, (torusFirstStep_patternDiam_le_size L M p v).trans ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ n by positivity)]
  apply Real.exp_le_exp.mpr
  change a * Real.sqrt (torusFirstStepPatternDiam L M p v) + 2 * cD * n ≤
    (2 * a + η + 2 * cD) * n
  calc
    _ ≤ a * (2 * n) + 2 * cD * n :=
      add_le_add_left (mul_le_mul_of_nonneg_left hroot ha) _
    _ ≤ _ := by nlinarith [mul_nonneg hη (show 0 ≤ n by positivity)]

/-- Combine the bare winding mass and the source-path principal mass on
one embedded, source-rooted history. The signed planar row is summed
over the absolute input and output periods with the physical source
evaluated on each lift. The weighted all-output bound has one incidence
factor and inherits the same common product of line, Gram and leg
budgets on both sides (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVEmbeddedOutputMass_le_of_commonBudget
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) {r m : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (src dst : Fin S.toList.length → Fin (r + 1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (hE : finsetDiam torusFirstStepHexNorm ((hmsosSampledUVSourceSupport E).image Prod.fst) ≤
      (T.scale : ℝ) / (12 * F.shapeConstant))
    {O : Type*} (outputs : Finset O) (weight : O → ℝ) (hw : ∀ U ∈ outputs, 0 < weight U)
    (p : Fin (r + 1) → TorusFirstTreesPlanarInput)
    (hp : ∀ v, (p v).support.Nonempty)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (root : Fin (r + 1)) (f : E) (hf : torusFirstStepSourceEdge f.val ∈ (p root).edges)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hA : ‖A‖ ≤ ρ) (c : ℝ) (hc : 0 ≤ c)
    (K : O → ℂ) (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    let Γ := rgPeriodLattice T.basis
    let I := (Fin (r + 1) → Γ) × {δ : Fin (m + 2) → Γ // δ 0 = 0}
    ∀ k : O → I → ℂ,
      let lift (i : I) v := hmsosSampledUVTranslateInput ((i.1 v - i.1 root : Γ).val) (p v)
      let site i v := (lift i v).support.image Prod.fst
      let cost i := (∏ l, Real.exp (c * Real.sqrt
        (finsetPairDist torusFirstStepHexNorm (site i (src l)) (site i (dst l)) 0))) *
        ∏ v, Real.exp (c * Real.sqrt (finsetDiam torusFirstStepHexNorm (site i v)))
      let M := hmsosSampledUVProjectedSourceMajorant T E ρ p hi
      let rate := Real.exp (-c * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant)))
      (∑ U ∈ outputs, weight U * ‖K U - ∑' i, k U i‖) ≤ C * rate * B →
      (∀ U ∈ outputs, Summable (fun i => (cost i * weight U) * ‖k U i‖)) →
      (∑ U ∈ outputs, ∑' i, (cost i * weight U) * ‖k U i‖) ≤ B →
      let q v := (p v).project T (hi v)
      let torus (D : CoefficientRgFiniteSource E) := ∏ v, (q v).elim
        (fun Q => rgTorusPatternSourceMultiplier Q (torusFirstStepProjectSources T E D))
        (fun e => Complex.exp (torusFirstStepProjectSources T E D e) - 1)
      let row U (d : (Fin (r + 1) → Γ) × (Fin (m + 2) → Γ)) :=
        let P v := hmsosSampledUVTranslateInput (d.1 v).val (p v)
        if Set.InjOn (QuotientAddGroup.mk' Γ) (hmsosSampledUVInputCells P : Set HexCoord) then
          hmsosSampledUVPlanarSourceIncrement E A P *
            k U (fun v => d.1 v - d.2 0, hmsosSampledUVPinnedOutputEquiv (m + 1) (fun j => d.2 j.succ - d.2 0))
        else 0
      (∀ U ∈ outputs, Summable (fun d => ‖row U d‖)) ∧
      (∑ U ∈ outputs, weight U * ‖(torus A - torus 0) * K U - ∑' d, row U d‖) ≤
        (C + 1) * rate * ((((r + 1 : ℕ) : ℝ) * E.card + 2) * M * B) := by
  intro Γ I k lift site cost M rate hwind hs hmass q torus row
  let J := (Fin (r + 1) → Γ) × (Fin (m + 1) → Γ)
  let e : J ≃ I := Equiv.prodCongr (Equiv.refl _) (hmsosSampledUVPinnedOutputEquiv (m + 1))
  let k' (U : O) (i : J) := k U (e i)
  have hM : 0 ≤ M :=
    (norm_nonneg _).trans (hmsosSampledUVSourceIncrements_le_projectedMajorant T E ρ hρ A hA p hi).1
  have hcost (i : I) : 1 ≤ cost i := by
    unfold cost
    apply one_le_mul_of_one_le_of_one_le
    · rw [← Finset.prod_const_one (M := ℝ) (s := (Finset.univ : Finset (Fin S.toList.length)))]
      exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        (fun _ _ => Real.one_le_exp (mul_nonneg hc (Real.sqrt_nonneg _)))
    · rw [← Finset.prod_const_one (M := ℝ) (s := (Finset.univ : Finset (Fin (r + 1))))]
      exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        (fun _ _ => Real.one_le_exp (mul_nonneg hc (Real.sqrt_nonneg _)))
  have hs₁ (U : O) (hU : U ∈ outputs) : Summable (fun i : I => cost i * ‖k U i‖) := by
    have h := (hs U hU).mul_left (weight U)⁻¹
    convert h using 1
    funext i
    rw [show (weight U)⁻¹ * ((cost i * weight U) * ‖k U i‖) =
      ((weight U)⁻¹ * weight U) * (cost i * ‖k U i‖) by ring,
      inv_mul_cancel₀ (hw U hU).ne', one_mul]
  have hk (U : O) (hU : U ∈ outputs) : Summable (fun i : J => ‖k' U i‖) :=
    e.summable_iff.mpr ((hs₁ U hU).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => le_mul_of_one_le_left (norm_nonneg _) (hcost i)))
  have hm (U : O) (hU : U ∈ outputs) :
      Summable (fun i : I => cost i * (M * ‖k U i‖)) := by
    simpa only [mul_left_comm (cost _) M] using (hs₁ U hU).mul_left M
  obtain ⟨hrow, hΔ⟩ := hmsosSampledUVEmbeddedOutputMass_le_of_relativeMass (m := m)
    F T hT S hS src dst hends E A hE outputs weight (fun U hU => (hw U hU).le)
    p hp hi root f hf ρ hρ hA c hc K k' hk (fun U hU => e.summable_iff.mpr (hm U hU))
  refine ⟨hrow, ?_⟩
  let L := (((r + 1 : ℕ) : ℝ) * E.card + 2)
  have hcard : 0 ≤ ((r + 1 : ℕ) : ℝ) * (E.card : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hL : 1 ≤ L := by dsimp only [L]; linarith only [hcard]
  let R := Real.exp (c * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant)))
  have hcancel : R * rate = 1 := by
    dsimp only [R, rate]
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  let Δ := ∑ U ∈ outputs, weight U * ‖(torus A - torus 0) * K U - ∑' d, row U d‖
  have hmajor :
      (∑ U ∈ outputs, weight U * ∑' i : I, cost i * (M * ‖k U i‖)) ≤ M * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmass hM)
    rw [Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro U _
    rw [← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro i
    ring
  have hmain : R * Δ ≤ M * (R * (C * rate * B)) + L * (M * B) := by
    refine hΔ.trans (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)) hM)
      (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hL)))
    · change (∑ U ∈ outputs, weight U * ‖K U - ∑' i : J, k U (e i)‖) ≤ C * rate * B
      simp_rw [fun U : O => e.tsum_eq (k U)]
      exact hwind
    · change (∑ U ∈ outputs, weight U * ∑' i : J, cost (e i) * (M * ‖k U (e i)‖)) ≤ M * B
      simp_rw [fun U : O => e.tsum_eq (fun i : I => cost i * (M * ‖k U i‖))]
      exact hmajor
  have hscaled : Δ ≤ rate * (M * (R * (C * rate * B)) + L * (M * B)) := by
    have h := mul_le_mul_of_nonneg_left hmain (show 0 ≤ rate from Real.exp_nonneg _)
    rwa [← mul_assoc, mul_comm rate R, hcancel, one_mul] at h
  calc
    _ ≤ rate * (M * (R * (C * rate * B)) + L * (M * B)) := hscaled
    _ = rate * ((C + L) * M * B) := by
      rw [show R * (C * rate * B) = C * (R * rate) * B by ring, hcancel]
      ring
    _ ≤ _ := by
      have hCL : C + L ≤ (C + 1) * L := by nlinarith [mul_nonneg hC (sub_nonneg.mpr hL)]
      calc
        _ ≤ rate * (((C + 1) * L) * M * B) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL hM) hB) (Real.exp_nonneg _)
        _ = _ := by dsimp only [L]; ring

end TiltedIsing.Impl.Transfer

end
