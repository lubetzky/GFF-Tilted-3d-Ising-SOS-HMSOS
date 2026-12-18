-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceLocalizedVertices
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
public import TiltedIsing.Impl.RG.JetKernelSymbolClasses
public import TiltedIsing.Impl.RG.CoefficientRgReferenceVertexAnchors
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # Exact momentum conservation at reinserted reference vertices -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

private theorem localWord_fermiMomentum_eq_zero
    (p : Fin 2 → ℝ × ℝ) {d : ℕ} (hd : 2 ≤ d) (he : Even d) (b : Fin d → JetLeg)
    (hb : InfraredBalancedLabels (fun i => (b i).1)) (hm : jetWordMomentum p b = 0)
    (c : ℂ) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (h : (JetKernel.onsite p d hd he b hb hm c).value n a x ≠ 0) :
    jetWordMomentum p a = 0 := by
  obtain ⟨rfl, π, hπ⟩ := JetKernel.onsite_nonzero_word p d hd he b hb hm c n a x h
  have ha : a ∘ π = b := by simpa using hπ
  rw [← jetWordMomentum_comp _ _ π, ha, hm]

/-- At a reinserted Taylor vertex there is no residual Fermi charge.
This follows from the actual local words, including the sign-preserving
occurrence permutations of the one-derivative quadratic terms. -/
theorem JetKernel.localize_wordMomentum_eq_zero_of_nonzero
    (p : Fin 2 → ℝ × ℝ) (s : ℝ) (l : JetLocalCoefficients)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (h : (JetKernel.localize p s l).value n a x ≠ 0) : jetWordMomentum p a = 0 := by
  by_contra hm
  have hQ (w : Fin 2) (m : JetMultiIndex) (c : ℂ) :
      (jetLocalQuadratic p w m c).value n a x = 0 := by
    by_contra hQ
    exact hm (localWord_fermiMomentum_eq_zero p (by decide) (by decide) (jetQuadraticWord w m)
      (jetQuadraticWord_balanced w m) (jetQuadraticWord_momentum p w m) c n a x hQ)
  have hL : (jetLocalQuartic p l.quartic).value n a x = 0 := by
    by_contra hL
    exact hm (localWord_fermiMomentum_eq_zero p (by decide) (by decide) jetQuarticWord
      jetQuarticWord_balanced (jetQuarticWord_momentum p) l.quartic n a x hL)
  exact h (by simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, hQ, hL])

private theorem reciprocalMomentum_eq_zero_of_norm_lt {q : ℝ × ℝ}
    (h : InfraredReciprocalMomentum q) (hq : ‖q‖ < 2 * Real.pi) : q = 0 := by
  obtain ⟨i, j, rfl⟩ := h
  simp only [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos] at hq
  have hi : i = 0 := by
    by_contra hi
    have hb : (1 : ℝ) ≤ |(i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * Real.pi)]
  have hj : j = 0 := by
    by_contra hj
    have hb : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * Real.pi)]
  simp [hi, hj]

private theorem norm_le_referenceMomentumNorm (q : ℝ × ℝ) : ‖q‖ ≤ momentumNorm q := by
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, momentumNorm]
  constructor
  · rw [← Real.sqrt_sq_eq_abs q.1]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · rw [← Real.sqrt_sq_eq_abs q.2]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- On the actual carrier the complete original word of a nonzero
local quartic or Taylor counterterm conserves ordinary momentum exactly.
Its Fermi momenta cancel and its at-most-four low legs cannot reach a
nonzero reciprocal vector. This rules out reciprocal aliases before an
adapted rotation or flavor reflection (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem JetKernel.localize_physicalMomentum_eq_zero_of_carrier [JetSamplingKernel]
    (D : AdaptedInfraredCutoffData) (k : ℕ) (s : ℝ) (l : JetLocalCoefficients)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (q : Fin n → ℝ × ℝ)
    (h : (JetKernel.localize D.shell.p s l).value n a x ≠ 0)
    (hq : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D k) (fun i => (a i).1) q) :
    ∑ i, infraredPhysicalMomenta D.shell.p (fun j => (a j).1) q i = 0 := by
  let R := jetEnlargedSamplingRadius D k
  let α : Fin n → Fin 4 := fun i => (a i).1
  have hR := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D k
  change 0 < R ∧ 2 * R < Real.pi at hR
  have hdegree : n ≤ 4 := by
    rcases (JetKernel.localize_vertexSupport D.shell.p s l n a x h).2 with hd | hd <;> omega
  have hfermi : jetWordMomentum D.shell.p (fun i => (α i, JetMultiIndex.zero)) = 0 :=
    JetKernel.localize_wordMomentum_eq_zero_of_nonzero D.shell.p s l n a x h
  apply reciprocalMomentum_eq_zero_of_norm_lt hq.2
  rw [jetPhysicalMomentum_sum, hfermi, zero_add, jetQuasiMomentum]
  calc
    ‖∑ i, jetLabelSign (α i) • q i‖ ≤ ∑ i, ‖jetLabelSign (α i) • q i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, R := by
      apply Finset.sum_le_sum
      intro i _
      have hsign : ‖jetLabelSign (α i)‖ = 1 := by unfold jetLabelSign; split <;> norm_num
      rw [norm_smul, hsign, one_mul]
      exact (norm_le_referenceMomentumNorm (q i)).trans (hq.1 i)
    _ = (n : ℝ) * R := by simp
    _ ≤ 4 * R := mul_le_mul_of_nonneg_right (by exact_mod_cast hdegree) hR.1.le
    _ < 2 * Real.pi := by linarith only [hR.2]

/-- Every occurrence contributes exactly once to the vertex momentum
constraints. The decomposition preserves the derivative labels and uses
the same Fermi points as the complete word. -/
theorem GaussianOccurrenceFamily.sum_vertexPhysicalMomenta
    {r N : ℕ} (A : GaussianOccurrenceFamily (Fin r) N)
    (p : Fin 2 → ℝ × ℝ) (α : Fin N → Fin 4) (k : Fin N → ℝ × ℝ) :
    (∑ i, ∑ j, infraredPhysicalMomenta p (α ∘ (A.words i).get) (k ∘ (A.words i).get) j) =
      ∑ j, infraredPhysicalMomenta p α k j := by
  rw [← A.wordSlotsEquiv.sum_comp (infraredPhysicalMomenta p α k), Fintype.sum_sigma]
  rfl

/-- The conservation at the pinned vertex follows from total
conservation and the zero ordinary momentum at all unpinned vertices.
The result places every child word on its physical carrier. -/
theorem GaussianOccurrenceFamily.vertexPhysicalCarrier_of_unpinned
    {r N : ℕ} (A : GaussianOccurrenceFamily (Fin r) N) (root : Fin r)
    {p : Fin 2 → ℝ × ℝ} {R : ℝ} {α : Fin N → Fin 4} {k : Fin N → ℝ × ℝ}
    (h : JetPhysicalCarrier p R α k)
    (hm : ∀ i, i ≠ root →
      ∑ j, infraredPhysicalMomenta p (α ∘ (A.words i).get) (k ∘ (A.words i).get) j = 0) :
    ∀ i, JetPhysicalCarrier p R (α ∘ (A.words i).get) (k ∘ (A.words i).get) := by
  classical
  intro i
  refine ⟨fun j => h.1 ((A.words i).get j), ?_⟩
  by_cases hi : i = root
  · subst i
    have hc := h.2
    rw [← A.sum_vertexPhysicalMomenta p α k,
      Finset.sum_eq_single root (fun j _ hj => hm j hj) (fun h => (h (Finset.mem_univ _)).elim)] at hc
    exact hc
  · rw [hm i hi]
    exact ⟨0, 0, by norm_num; rfl⟩

/-- Once the unpinned conservation constraints are routed, the exact
center characters disappear from the Fourier transform of the masked
input product. The remaining factors use the full inherited word at
its own pin with the actual color mask and derivative labels. -/
theorem jetKernelOneStepMaskedInputProduct_vertexPhase_of_unpinned
    {p : Fin 2 → ℝ × ℝ} {R : ℝ} {r q n : ℕ}
    (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (pivot : (i : Fin r) → Fin (A.words i).length) (root : Fin r)
    (y : A.PinnedVertexPositions pivot root (ℤ × ℤ))
    (mask : (i : Fin r) → (Fin (A.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (a : Fin (q + q + n) → JetLeg)
    (k : Fin (q + q + n) → ℝ × ℝ)
    (h : JetPhysicalCarrier p R (fun i => (a i).1) k)
    (hm : ∀ i, i ≠ root →
      ∑ j, infraredPhysicalMomenta p (fun j => (a ((A.words i).get j)).1)
        (k ∘ (A.words i).get) j = 0) :
    let x := ((A.vertexPositionEquiv pivot root (ℤ × ℤ)).symm y).val
    let b (i : Fin r) := a ∘ (A.words i).get
    let u (i : Fin r) := k ∘ (A.words i).get
    jetKernelOneStepInputProduct A (jetKernelOneStepMaskedInput A mask K) (fun j => (a j, x j)) *
        jetSymbolPhase (fun j => (a j).1) k x =
      ∏ i, jetKernelOneStepMaskedInput A mask K i (b i) (y.2 i).val *
        jetSymbolPhase (fun j => (b i j).1) (u i) (y.2 i).val := by
  intro x b u
  rw [jetKernelOneStepMaskedInputProduct_vertexPhase A pivot root y mask K a k]
  apply Finset.prod_congr rfl
  intro i _
  have hc := (A.vertexPhysicalCarrier_of_unpinned root h hm i).2
  change InfraredReciprocalMomentum
    (∑ j, infraredPhysicalMomenta p (fun j => (b i j).1) (u i) j) at hc
  rw [jetPhysicalMomentum_sum] at hc
  change InfraredReciprocalMomentum
    (jetWordMomentum p (b i) + jetQuasiMomentum (fun j => (b i j).1) (u i)) at hc
  have hχ := renormalizedLatticeCharacter_eq_one_of_reciprocal hc (y.1.val i)
  change _ * renormalizedLatticeCharacter
    (jetWordMomentum p (b i) + jetQuasiMomentum (fun j => (b i j).1) (u i)) (y.1.val i) = _
  rw [hχ, mul_one]

end TiltedIsing.Impl.RG
