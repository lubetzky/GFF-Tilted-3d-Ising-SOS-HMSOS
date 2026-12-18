-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumSummation
import Mathlib.Tactic

/-! # Arity summation for the first running vacuum -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal NNReal

/-- Once the ordinary branching mass is at most (1/4), the sum
over all marked subsets of the children is geometric in the arity.
There are at most (m) marked children at Taylor order (m).
This bound retains every labelled source, including repeated edges. -/
theorem sourceRGVacuum_arity_bound {r m : ℕ} (v : Finset (Fin (r + 1)) → ℝ)
    {P U B R : ℝ} (hP : 0 ≤ P) (hU : 0 ≤ U) (hSmall : U ≤ 1 / 4)
    (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hv : ∀ M : Finset (Fin (r + 1)), M.Nonempty → v M ≤
      if M.card ≤ m then
        P ^ (M.card - 1) * U ^ (r + 1 - M.card) * B ^ M.card * R ^ m *
          (2 : ℝ) ^ (m + M.card - 1)
      else 0) :
    (∑ M ∈ Finset.univ.filter Finset.Nonempty, v M) ≤
      (4 * max 1 P * max 1 (4 * B) * R) ^ m * (1 / 2 : ℝ) ^ (r + 1) := by
  let A := max 1 P
  let C := max 1 (4 * B)
  let D := (4 * A * C * R) ^ m
  let S : Finset (Finset (Fin (r + 1))) := Finset.univ.filter Finset.Nonempty
  have hA : 1 ≤ A := le_max_left _ _
  have hC : 1 ≤ C := le_max_left _ _
  have hD : 0 ≤ D := by dsimp [D, A, C]; positivity
  have hterm (M : Finset (Fin (r + 1))) (hM : M.Nonempty) :
      v M ≤ D * (1 / 4 : ℝ) ^ (r + 1) := by
    by_cases hkm : M.card ≤ m
    · let k := M.card
      let n := r + 1
      have hkn : k ≤ n := by simpa only [k, n, Fintype.card_fin] using M.card_le_univ
      have hnk : n - k + k = n := Nat.sub_add_cancel hkn
      have hp : P ^ (k - 1) ≤ A ^ m :=
        (pow_le_pow_left₀ hP (le_max_right _ _) _).trans
          (pow_le_pow_right₀ hA ((Nat.sub_le k 1).trans hkm))
      have hu : U ^ (n - k) ≤ (1 / 4 : ℝ) ^ (n - k) := pow_le_pow_left₀ hU hSmall _
      have hc : (4 * B) ^ k ≤ C ^ m :=
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans (pow_le_pow_right₀ hC hkm)
      have ht : (2 : ℝ) ^ (m + k - 1) ≤ 4 ^ m := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        apply pow_le_pow_right₀ (by norm_num)
        omega
      have he : (1 / 4 : ℝ) ^ (n - k) * B ^ k = (1 / 4 : ℝ) ^ n * (4 * B) ^ k := by
        rw [show (1 / 4 : ℝ) ^ n = (1 / 4 : ℝ) ^ (n - k) * (1 / 4 : ℝ) ^ k by
          rw [← pow_add, hnk], mul_pow]
        have hc₀ : (1 / 4 : ℝ) ^ k * 4 ^ k = 1 := by rw [← mul_pow]; norm_num
        calc
          _ = (1 / 4 : ℝ) ^ (n - k) * ((1 / 4 : ℝ) ^ k * 4 ^ k) * B ^ k := by rw [hc₀, mul_one]
          _ = _ := by ring
      have hM' := hv M hM
      rw [ite_eq_left hkm] at hM'
      change v M ≤ D * (1 / 4 : ℝ) ^ n
      calc
        _ ≤ P ^ (k - 1) * U ^ (n - k) * B ^ k * R ^ m * 2 ^ (m + k - 1) := hM'
        _ ≤ A ^ m * (1 / 4 : ℝ) ^ (n - k) * B ^ k * R ^ m * 4 ^ m := by gcongr
        _ = A ^ m * ((1 / 4 : ℝ) ^ (n - k) * B ^ k) * R ^ m * 4 ^ m := by ring
        _ = A ^ m * ((1 / 4 : ℝ) ^ n * (4 * B) ^ k) * R ^ m * 4 ^ m := by rw [he]
        _ ≤ A ^ m * ((1 / 4 : ℝ) ^ n * C ^ m) * R ^ m * 4 ^ m := by gcongr
        _ = _ := by simp only [D, mul_pow]; ring
    · have h := hv M hM
      rw [ite_eq_right hkm] at h
      exact h.trans (by positivity)
  have hcount : S.card ≤ 2 ^ (r + 1) := by
    simpa only [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] using
      (Finset.card_filter_le (s := (Finset.univ : Finset (Finset (Fin (r + 1))))) Finset.Nonempty)
  calc
    _ ≤ ∑ _ ∈ S, D * (1 / 4 : ℝ) ^ (r + 1) :=
      Finset.sum_le_sum fun M hM => hterm M (Finset.mem_filter.mp hM).2
    _ = (S.card : ℝ) * (D * (1 / 4 : ℝ) ^ (r + 1)) := by simp [Finset.sum_const]
    _ ≤ (2 : ℝ) ^ (r + 1) * (D * (1 / 4 : ℝ) ^ (r + 1)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (by positivity)
    _ = _ := by
      calc
        _ = D * ((2 : ℝ) ^ (r + 1) * (1 / 4 : ℝ) ^ (r + 1)) := by ring
        _ = _ := by rw [← mul_pow]; norm_num [D, A, C]

private abbrev VacuumMarkedSets (r : ℕ) :=
  (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty

private abbrev VacuumPositions {r : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) :=
  let q := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack
  Fin (q + q) → JetLeg × (ℤ × ℤ)

private theorem vacuumRows_sum_of_arity (row : SourceRGRunningVacuumIndex → ℝ)
    (hrow₀ : ∀ u, 0 ≤ row u) (C : ℝ)
    (hf : ∀ (r : ℕ) (M : VacuumMarkedSets r) (d : SourceRGVacuumColorDatum (r + 1)),
      Summable (fun z : VacuumPositions d => row ⟨r, d, M, z⟩))
    (hpart : ∀ (r : ℕ) (M : VacuumMarkedSets r),
      Summable (fun d : SourceRGVacuumColorDatum (r + 1) => ∑' z : VacuumPositions d, row ⟨r, d, M, z⟩))
    (hsum : ∀ r, (∑ M : VacuumMarkedSets r,
      ∑' d : SourceRGVacuumColorDatum (r + 1), ∑' z : VacuumPositions d, row ⟨r, d, M, z⟩) ≤
        C * (1 / 2 : ℝ) ^ (r + 1)) :
    Summable row ∧ ∑' u, row u ≤ C := by
  let S := VacuumMarkedSets
  let Z (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) := VacuumPositions d
  let E₁ (r : ℕ) : (Σ d : SourceRGVacuumColorDatum (r + 1), Σ _ : S r, Z r d) ≃
      Σ _ : S r, Σ d : SourceRGVacuumColorDatum (r + 1), Z r d :=
  { toFun := fun ⟨d, M, z⟩ => ⟨M, d, z⟩
    invFun := fun ⟨M, d, z⟩ => ⟨d, M, z⟩
    left_inv := fun ⟨_, _, _⟩ => rfl
    right_inv := fun ⟨_, _, _⟩ => rfl }
  let f (r : ℕ) (M : S r) (d : SourceRGVacuumColorDatum (r + 1)) (z : Z r d) :=
    row ⟨r, d, M, z⟩
  let v (r : ℕ) (M : S r) := ∑' d, ∑' z, f r M d z
  have hf₀ (r : ℕ) (M : S r) (d) (z : Z r d) : 0 ≤ f r M d z := hrow₀ _
  let g (r : ℕ) (a : Σ _ : S r, Σ d : SourceRGVacuumColorDatum (r + 1), Z r d) :=
    f r a.1 a.2.1 a.2.2
  have hg (r : ℕ) : Summable (g r) := by
    apply (summable_sigma_of_nonneg (f := g r) (fun a => hf₀ r a.1 a.2.1 a.2.2)).mpr
    refine ⟨fun M => (summable_sigma_of_nonneg
      (f := fun a : Σ d : SourceRGVacuumColorDatum (r + 1), Z r d => f r M a.1 a.2)
      (fun a => hf₀ r M a.1 a.2)).mpr ⟨hf r M, hpart r M⟩, Summable.of_finite⟩
  have hvg (r : ℕ) : ∑' a, g r a = ∑ M : S r, v r M := by
    rw [(hg r).tsum_sigma, tsum_fintype]
    apply Finset.sum_congr rfl
    intro M _
    exact ((summable_sigma_of_nonneg
      (f := fun a : Σ d : SourceRGVacuumColorDatum (r + 1), Z r d => f r M a.1 a.2)
      (fun a => hf₀ r M a.1 a.2)).mpr ⟨hf r M, hpart r M⟩).tsum_sigma
  let a (r : ℕ) := ∑' u : Σ d : SourceRGVacuumColorDatum (r + 1), Σ _ : S r, Z r d, row ⟨r, u⟩
  have ha (r : ℕ) : a r = ∑ M : S r, v r M := ((E₁ r).tsum_eq (g r)).trans (hvg r)
  have hsGeom : Summable (fun r : ℕ => C * (1 / 2 : ℝ) ^ (r + 1)) := by
    simp only [pow_succ, ← mul_assoc]
    exact ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (C)).mul_right _
  have haSum : Summable a :=
    hsGeom.of_nonneg_of_le (fun r => tsum_nonneg fun u => hf₀ r u.2.1 u.1 u.2.2)
      (fun r => (ha r).trans_le (hsum r))
  have hrow : Summable row :=
    (summable_sigma_of_nonneg (f := row) hrow₀).mpr
      ⟨fun r => (E₁ r).summable_iff.mpr (hg r), haSum⟩
  refine ⟨hrow, ?_⟩
  rw [hrow.tsum_sigma]
  refine (haSum.tsum_le_tsum (fun r => (ha r).trans_le (hsum r)) hsGeom).trans_eq ?_
  simp only [pow_succ, tsum_mul_left, tsum_mul_right,
    tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
  ring

/-- Absolute summability at each positive Taylor order for the actual
first running vacuum of the sampled flow. The majorant is independent
of the finite packing of the marked edges (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem movingFirstStepVacuumTaylorRows_summable_of_budgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L₀ : ℕ+) (M₀ : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q Kf L₀ M₀ sites y)
      a₀ c ρm ≤ B)
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing D shells 0) κ
      (infraredScale D.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D shells 0).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hs₁ : infraredScale D.shell 0 ≤ 1)
    (hScale : κ * Real.sqrt (infraredScale D.shell 0) ≤ a₀.val)
    (hU : (sourceRGSampledSourceFreeInput D shells H V 0).FiniteAt κ ρ (infraredScale D.shell 0))
    (hOrdinary : 4 * Real.sqrt Cgram ≤ ρ)
    (hDegree : 16 * Real.sqrt (Cgram * infraredScale D.shell 0) / min 1 c.val ≤ 1 / 2)
    (hSmall : (Cint / Cgram) *
      ((sourceRGSampledSourceFreeInput D shells H V 0).normAt κ ρ (infraredScale D.shell 0)).toReal ≤ 1 / 4)
    {E : Finset CoefficientRgEdge} {m : ℕ} (rootMark : Fin m) (e : Fin m → E) :
    let s := infraredScale D.shell 0
    let w := movingFirstStepBulkKernel Q Kf L₀ M₀ sites y
    let L := 4 * max 1 (Cpoint / Cgram) * max 1 (16 * B.toReal) * (ρm : ℝ)⁻¹
    let row (u : SourceRGRunningVacuumIndex) :=
      Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter (fun j => (e j).val))) *
        ‖coefficientRgSourceTaylorReadout
          (fun A => sourceRGRunningVacuumTerm D shells H V
            (coefficientRgFirstStepSourceField w D.shell.p) 0 A u) e‖
    Summable row ∧ ∑' u, row u ≤ L ^ m := by
  intro s w L row
  let S := VacuumMarkedSets
  let Z (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) := VacuumPositions d
  let f (r : ℕ) (M : S r) (d : SourceRGVacuumColorDatum (r + 1)) (z : Z r d) :=
    row ⟨r, d, M, z⟩
  let v (r : ℕ) (M : S r) := ∑' d, ∑' z, f r M d z
  let U := (Cint / Cgram) *
    ((sourceRGSampledSourceFreeInput D shells H V 0).normAt κ ρ s).toReal
  have hs := G.scale_pos
  have hCg := G.gram_pos
  have hCi := G.line_pos
  have hf₀ (r : ℕ) (M : S r) (d) (z) : 0 ≤ f r M d z := by
    dsimp only [f, row]
    positivity
  have hf (r : ℕ) (M : S r) (d) : Summable (f r M d) := by
    have ht := (movingFirstStepVacuumTaylorRow_sum_le_of_budgets Q Kf L₀ M₀ sites y
      a₀ c ρm hρm B hB hMarked D shells H V hρ G hpoint hs₁ hScale hU r d M rootMark e).1.mul_left
        (((s ^ 2) ^ r)⁻¹)
    have hsn : (s ^ 2) ^ r ≠ 0 := by positivity
    simpa only [f, row, ← mul_assoc, inv_mul_cancel₀ hsn, one_mul, s, w] using ht
  have hv (r : ℕ) (M : S r) : (Summable fun d => ∑' z, f r M d z) ∧
      v r M ≤ if M.val.card ≤ m then
        (Cpoint / Cgram) ^ (M.val.card - 1) * U ^ (r + 1 - M.val.card) * (4 * B.toReal) ^ M.val.card *
          (ρm : ℝ)⁻¹ ^ m * (2 : ℝ) ^ (m + M.val.card - 1) else 0 :=
    movingFirstStepVacuumTaylorDegrees_sum_le_of_budgets Q Kf L₀ M₀ sites y
      a₀ c ρm hρm B hB hMarked D shells H V hρ hCpoint G hpoint hs₁ hScale hU
      hOrdinary hDegree r M rootMark e
  have hsum (r : ℕ) : (∑ M : S r, v r M) ≤ L ^ m * (1 / 2 : ℝ) ^ (r + 1) := by
    let b (M : Finset (Fin (r + 1))) : ℝ :=
      if h : M.Nonempty then v r ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩ else 0
    have hb (M : S r) : b M.val = v r M := dif_pos (Finset.mem_filter.mp M.property).2
    simp_rw [← hb]
    rw [Finset.sum_coe_sort]
    have h := sourceRGVacuum_arity_bound (m := m) b (U := U) (B := 4 * B.toReal) (R := (ρm : ℝ)⁻¹)
      (div_nonneg hCpoint hCg.le) (by dsimp [U]; positivity) hSmall (by positivity) (by positivity)
      (fun M hM => by
        dsimp only [b]
        rw [dite_eq_left hM]
        exact (hv r ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩⟩).2)
    simpa only [L, S, VacuumMarkedSets, show (4 : ℝ) * (4 * B.toReal) = 16 * B.toReal by ring] using h
  exact vacuumRows_sum_of_arity row (fun u => hf₀ u.1 u.2.2.1 u.2.1 u.2.2.2)
    (L ^ m) hf (fun r M => (hv r M).1) hsum

end TiltedIsing.Impl.RG

end
