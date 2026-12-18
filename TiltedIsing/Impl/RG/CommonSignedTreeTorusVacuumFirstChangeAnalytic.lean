-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeGerm
import TiltedIsing.Impl.RG.CommonSignedTreeTorusWindingAnalyticEnvelope
import Mathlib.Tactic

/-! # Analytic summation on the named vacuum contraction carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer
open scoped Classical

private noncomputable def vacuumSourceMonomialSeries
    {E : Finset CoefficientRgEdge} {m : ℕ} (word : Fin m → E) (c : ℂ) :
    FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ :=
  fun n => if h : n = m then c •
    (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ).compContinuousLinearMap
      (fun j => ContinuousLinearMap.proj (word (Fin.cast h j))) else 0

private theorem vacuumSourceMonomial_hasSeries
    {E : Finset CoefficientRgEdge} {m : ℕ} (word : Fin m → E) (c : ℂ) :
    HasFPowerSeriesOnBall (fun X : CoefficientRgFiniteSource E => c * ∏ j, X (word j))
      (vacuumSourceMonomialSeries word c) 0 ⊤ := by
  refine ⟨?_, WithTop.top_pos, ?_⟩
  · rw [(vacuumSourceMonomialSeries word c).radius_eq_top_of_forall_image_add_eq_zero (m+1)]
    intro n
    simp [vacuumSourceMonomialSeries, show n + (m+1) ≠ m by omega]
  · intro X _
    rw [zero_add]
    have he : vacuumSourceMonomialSeries word c m (fun _ => X) = c * ∏ j, X (word j) := by
      simp [vacuumSourceMonomialSeries, smul_eq_mul, List.prod_ofFn]
    rw [← he]
    exact hasSum_single m (fun n hn => by simp [vacuumSourceMonomialSeries, hn])

private theorem vacuumSourceMonomial_basisBound
    {E : Finset CoefficientRgEdge} {m : ℕ} (word : Fin m → E) (c : ℂ)
    (n : ℕ) (e : Fin n → E) :
    ‖coefficientRgSourceTaylorReadout
      (fun X : CoefficientRgFiniteSource E => c * ∏ j, X (word j)) e‖ ≤
        if n = m then ‖c‖ else 0 := by
  unfold coefficientRgSourceTaylorReadout
  rw [(vacuumSourceMonomial_hasSeries word c).iteratedFDeriv_eq_sum_of_completeSpace, norm_mul]
  by_cases h : n = m
  · subst n
    rw [ite_eq_left rfl, norm_inv, Complex.norm_natCast]
    apply (inv_mul_le_iff₀ (by positivity : 0 < (m.factorial : ℝ))).2
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Equiv.Perm (Fin m), ‖c‖ := by
        apply Finset.sum_le_sum
        intro σ _
        rw [show vacuumSourceMonomialSeries word c m (fun i => Pi.single (e (σ i)) 1) =
            c * ∏ j, (Pi.single (e (σ j)) (1 : ℂ) : CoefficientRgFiniteSource E) (word j) by
          simp [vacuumSourceMonomialSeries, smul_eq_mul, List.prod_ofFn], norm_mul]
        apply mul_le_of_le_one_right (norm_nonneg _)
        rw [norm_prod]
        refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
        by_cases h : e (σ j) = word j
        · simp [h]
        · simp [Pi.single_eq_of_ne (Ne.symm h)]
      _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]
  · simp [vacuumSourceMonomialSeries, h]

/-- The analytic row retains the source order, the labelled source word
and the named first change at the original connected order. -/
abbrev PhysicalVacuumFirstChangeSeriesIndex
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (E : Finset CoefficientRgEdge) :=
  Σ m : ℕ, Σ word : Fin (m+1) → E, Σ k : ℕ, PhysicalVacuumFirstChangeIndex D hT word k

private theorem vacuumMonomialSeries_basisEnvelope
    {E : Finset CoefficientRgEdge} {I : (m : ℕ) → (Fin (m+1) → E) → Type}
    (c : (m : ℕ) → (word : Fin (m+1) → E) → I m word → ℂ)
    {B L : ℝ} (hB : 0 ≤ B) (_hL : 0 ≤ L)
    (h : ∀ m word, Summable (fun i => ‖c m word i‖) ∧
      (∑' i, ‖c m word i‖) ≤ B * L^(m+1))
    (n : ℕ) (e : Fin n → E) :
    let f (i : Σ m, Σ word, I m word) (X : CoefficientRgFiniteSource E) :=
      c i.1 i.2.1 i.2.2 * ∏ j, X (i.2.1 j)
    Summable (fun i => ‖coefficientRgSourceTaylorReadout (f i) e‖) ∧
    (∑' i, ‖coefficientRgSourceTaylorReadout (f i) e‖) ≤ B * (L * E.card)^n := by
  intro f
  let a (m : ℕ) (z : Σ word, I m word) := ‖c m z.1 z.2‖
  have ha (m : ℕ) : Summable (a m) :=
    (summable_sigma_of_nonneg (fun z => norm_nonneg _)).mpr
      ⟨fun word => (h m word).1, Summable.of_finite⟩
  let b (u : Σ m, Σ word, I m word) := if n = u.1+1 then a u.1 u.2 else 0
  have hle (u : Σ m, Σ word, I m word) :
      ‖coefficientRgSourceTaylorReadout (f u) e‖ ≤ b u :=
    vacuumSourceMonomial_basisBound u.2.1 (c u.1 u.2.1 u.2.2) n e
  cases n with
  | zero =>
      have hz (u : Σ m, Σ word, I m word) :
          ‖coefficientRgSourceTaylorReadout (f u) e‖ = 0 :=
        le_antisymm ((hle u).trans (by simp [b])) (norm_nonneg _)
      simp_rw [hz]
      simpa using hB
  | succ n =>
      have hbs : Summable b := by
        apply (summable_sigma_of_nonneg (fun u => by dsimp only [b]; split <;> positivity)).mpr
        refine ⟨fun m => ?_, ?_⟩
        · by_cases hm : n = m
          · simpa [b, hm] using ha m
          · simp [b, hm]
        · have hb (m : ℕ) : (∑' z, b ⟨m,z⟩) =
              if m = n then ∑' z, a n z else 0 := by
            by_cases hm : m = n
            · subst m
              simp [b]
            · simp [b, hm, Ne.symm hm]
          simp_rw [hb]
          exact (hasSum_single n (fun m hm => ite_eq_right hm)).summable
      have hs := hbs.of_nonneg_of_le (fun _ => norm_nonneg _) hle
      refine ⟨hs, (hs.tsum_le_tsum hle hbs).trans ?_⟩
      rw [hbs.tsum_sigma, tsum_eq_single n]
      · simp only [b, ite_eq_left rfl]
        rw [(ha n).tsum_sigma, tsum_fintype]
        refine (Finset.sum_le_sum (fun word _ => (h n word).2)).trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, mul_pow]
        ring
      · intro m hm
        simp [b, Ne.symm hm]

private def repeatedVacuumMonomialIndex
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {hT : T ∈ D.tori} {E : Finset CoefficientRgEdge} (e : E) :
    (Σ k, PhysicalVacuumFirstChangeIndex D hT (fun _ : Fin 2 => e) k) ↪
      PhysicalVacuumFirstChangeSeriesIndex D hT E where
  toFun i := ⟨1, fun _ => e, i⟩
  inj' := by intro x y h; cases h; rfl

/-- The common source-order majorant gives absolute summability on the
source ball and identifies the repeated Taylor readout through the sum.
The proof uses analyticity of the individual rows internally. The mass
of the repeated readout comes from the repeated-word slice.
Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumFirstChange_analytic_of_jointMajorant
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ) {E : Finset CoefficientRgEdge}
    {B L R : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hR : 0 < R)
    (hPacking : (L * E.card) * E.card * R ≤ 1/2) :
    let c (m : ℕ) (word : Fin (m+1) → E) (i : Σ k, PhysicalVacuumFirstChangeIndex D hT word k) :=
      physicalVacuumFirstChangeRow D β ξ hT G cut S O r word i.2
    let row (i : PhysicalVacuumFirstChangeSeriesIndex D hT E) :=
      physicalVacuumFirstChangeTerm D β ξ hT G cut S O r i.2.1 i.2.2.2
    (∀ m word, Summable (fun i => ‖c m word i‖) ∧ (∑' i, ‖c m word i‖) ≤ B * L^(m+1)) →
    (∀ X ∈ Metric.ball 0 R, Summable (fun i => ‖row i X‖) ∧ (∑' i, ‖row i X‖) ≤ 2*B) ∧
    ∀ (e : E) (d : ℂ), HasSum (c 1 (fun _ => e)) d →
      let read (i : PhysicalVacuumFirstChangeSeriesIndex D hT E) :=
        coefficientRgSourceTaylorReadout (row i) (fun _ : Fin 2 => e)
      Summable (fun i => ‖read i‖) ∧ (∑' i, ‖read i‖) ≤ B * L^2 ∧
      HasSum read d ∧
      coefficientRgSourceTaylorReadout (fun X => ∑' i, row i X) (fun _ : Fin 2 => e) = d := by
  intro c row h
  have hCoeff := vacuumMonomialSeries_basisEnvelope c hB hL h
  have hAnalytic i : AnalyticOnNhd ℂ (row i) (Metric.ball 0 R) :=
    (physicalVacuumFirstChangeTerm_analyticOnNhd D β ξ hT G cut S O r i.2.1 i.2.2.2).mono
      (Set.subset_univ _)
  obtain ⟨hDisc, hRead⟩ := sourceWindingReadout_of_basisEnvelope row (fun X => ∑' i, row i X)
    hB (mul_nonneg hL (Nat.cast_nonneg _)) hR hPacking hAnalytic hCoeff Filter.EventuallyEq.rfl
  refine ⟨hDisc, ?_⟩
  intro e d hd read
  let emb := repeatedVacuumMonomialIndex (D := D) (hT := hT) e
  have hext (i : PhysicalVacuumFirstChangeSeriesIndex D hT E) :
      read i = Function.extend emb (c 1 (fun _ => e)) (fun _ => 0) i := by
    rcases i with ⟨m,word,k,z⟩
    change coefficientRgSourceTaylorReadout
      (physicalVacuumFirstChangeTerm D β ξ hT G cut S O r word z) (fun _ : Fin 2 => e) = _
    rw [physicalVacuumFirstChangeTerm_repeatedReadout]
    by_cases hm : m = 1
    · subst m
      by_cases hw : word = fun _ => e
      · subst word
        simp only [ite_true, and_self]
        change c 1 (fun _ => e) ⟨k,z⟩ =
          Function.extend emb (c 1 (fun _ => e)) (fun _ => 0) (emb ⟨k,z⟩)
        exact (emb.injective.extend_apply _ _ ⟨k,z⟩).symm
      · rw [ite_eq_right (fun h' => hw h'.2), Function.extend_apply']
        rintro ⟨i, hi⟩
        exact hw (congrArg Sigma.fst (Sigma.mk.inj_iff.mp hi).2.eq).symm
    · rw [ite_eq_right (fun h' => hm (by omega)), Function.extend_apply']
      rintro ⟨i, hi⟩
      exact hm (congrArg Sigma.fst hi).symm
  have hreadRange (i : PhysicalVacuumFirstChangeSeriesIndex D hT E) (hi : i ∉ Set.range emb) :
      read i = 0 := by rw [hext, Function.extend_apply' _ _ _ hi]
  have hreadEmb (i) : read (emb i) = c 1 (fun _ => e) i := by
    rw [hext, emb.injective.extend_apply]
  have hSigned : HasSum read d := by
    apply (emb.injective.hasSum_iff (fun i hi => hreadRange i hi)).mp
    rwa [show read ∘ emb = c 1 (fun _ => e) from funext hreadEmb]
  have hNorm := (hCoeff 2 (fun _ => e)).1
  refine ⟨hNorm, ?_, hSigned, (hRead 2 (fun _ => e)).1.unique hSigned⟩
  have hMass : HasSum (fun i => ‖read (emb i)‖) (∑' i, ‖c 1 (fun _ => e) i‖) := by
    simp_rw [hreadEmb]
    exact (h 1 (fun _ => e)).1.hasSum
  have hMass' : HasSum (fun i => ‖read i‖) (∑' i, ‖c 1 (fun _ => e) i‖) := by
    apply (emb.injective.hasSum_iff
      (fun i hi => by show ‖read i‖ = 0; rw [hreadRange i hi, norm_zero])).mp
    exact hMass
  rw [hMass'.tsum_eq]
  exact (h 1 (fun _ => e)).2

end TiltedIsing.Impl.RG.Packet3

