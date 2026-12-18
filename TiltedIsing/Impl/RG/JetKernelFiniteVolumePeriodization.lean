-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusTwistedFourier
public import TiltedIsing.Impl.RG.JetKernelSymbol
import Mathlib.Tactic

/-! # Periodization of anchored coefficient rows on the lattice quotient

See the proof of Corollary 5.35 [`cor:infrared-torus`]; Lemma 5.36 [`lem:finite-size-source-kernels`]. The anchor is kept fixed and every
other external occurrence is periodized independently. Characters are
assigned to the external legs, so conjugate legs and shifts of the Fermi
momenta can be handled in the same local gauge.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Enumerate all lifts of the relative positions of the nonroot legs. -/
@[expose] noncomputable def finiteVolumeRelativeImageEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) (ι : Type*) :
    ((ι → (ℤ × ℤ) ⧸ Γ) × (ι → Γ)) ≃ (ι → ℤ × ℤ) where
  toFun q i := infraredTorusImageEquiv Γ (q.1 i, q.2 i)
  invFun x := (fun i => ((infraredTorusImageEquiv Γ).symm (x i)).1,
    fun i => ((infraredTorusImageEquiv Γ).symm (x i)).2)
  left_inv q := by
    rcases q with ⟨q, γ⟩
    simp
  right_inv x := by
    funext i
    exact (infraredTorusImageEquiv Γ).apply_symm_apply (x i)

/-- Twisted periodization of one fixed degree and label word on the
quotient. The norm of the product phase is one for unitary leg characters. -/
@[expose] noncomputable def finiteVolumeRelativePeriodization
    {ι : Type*} [Fintype ι] (Γ : AddSubgroup (ℤ × ℤ))
    (τ : ι → AddChar Γ ℂ) (f : (ι → ℤ × ℤ) → ℂ)
    (q : ι → (ℤ × ℤ) ⧸ Γ) : ℂ :=
  ∑' γ : ι → Γ, (∏ i, τ i (γ i)) * f (finiteVolumeRelativeImageEquiv Γ ι (q, γ))

/-- Periodize an actual ordered jet-kernel row, with the first occurrence
pinned. The boundary characters are those of the nonroot external fields. -/
@[expose] noncomputable def JetKernel.periodizedRelativeRow
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) (n : ℕ) (a : Fin (n + 1) → JetLeg)
    (τ : Fin n → AddChar Γ ℂ) (q : Fin n → (ℤ × ℤ) ⧸ Γ) : ℂ :=
  finiteVolumeRelativePeriodization Γ τ (fun x => K.value (n + 1) a (Fin.cons 0 x)) q

/-- The quotient weighted ℓ¹ norm is controlled by the planar weighted
row mass. The quotient weight can use any distance bounded by the
corresponding lifted distance. -/
theorem finiteVolumeRelativePeriodization_weighted_l1_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : ι → AddChar Γ ℂ) (hτ : ∀ i γ, ‖τ i γ‖ = 1)
    (f : (ι → ℤ × ℤ) → ℂ) (hf : Summable (fun x => ‖f x‖))
    (W : (ι → ℤ × ℤ) → ℝ) (V : (ι → (ℤ × ℤ) ⧸ Γ) → ℝ)
    (hV : ∀ q, 0 ≤ V q)
    (hweight : ∀ q γ, V q ≤ W (finiteVolumeRelativeImageEquiv Γ ι (q, γ)))
    (hW : Summable (fun x => W x * ‖f x‖)) :
    (∑ q, V q * ‖finiteVolumeRelativePeriodization Γ τ f q‖) ≤
      ∑' x, W x * ‖f x‖ := by
  let e := finiteVolumeRelativeImageEquiv Γ ι
  have hnorm : Summable (fun v : (ι → (ℤ × ℤ) ⧸ Γ) × (ι → Γ) => ‖f (e v)‖) :=
    hf.comp_injective e.injective
  have hweighted : Summable (fun v : (ι → (ℤ × ℤ) ⧸ Γ) × (ι → Γ) => W (e v) * ‖f (e v)‖) :=
    hW.comp_injective e.injective
  have hphase (γ : ι → Γ) : ‖∏ i, τ i (γ i)‖ = 1 := by simp [norm_prod, hτ]
  calc
    _ ≤ ∑ q, ∑' γ, W (e (q, γ)) * ‖f (e (q, γ))‖ := by
      apply Finset.sum_le_sum
      intro q _
      have hrow := hnorm.prod_factor q
      have hsum : Summable (fun γ : ι → Γ => ‖(∏ i, τ i (γ i)) * f (e (q, γ))‖) := by
        simpa only [norm_mul, hphase, one_mul] using hrow
      have hb : ‖finiteVolumeRelativePeriodization Γ τ f q‖ ≤
          ∑' γ, ‖f (e (q, γ))‖ := by
        simpa only [finiteVolumeRelativePeriodization, norm_mul, hphase, one_mul, e] using
          norm_tsum_le_tsum_norm hsum
      calc
        _ ≤ V q * ∑' γ, ‖f (e (q, γ))‖ := mul_le_mul_of_nonneg_left hb (hV q)
        _ = ∑' γ, V q * ‖f (e (q, γ))‖ := tsum_mul_left.symm
        _ ≤ _ := (hrow.mul_left (V q)).tsum_le_tsum
          (fun γ => mul_le_mul_of_nonneg_right (hweight q γ) (norm_nonneg _))
          (hweighted.prod_factor q)
    _ = ∑' v, W (e v) * ‖f (e v)‖ := by rw [hweighted.tsum_prod, tsum_fintype]
    _ = _ := e.tsum_eq (fun x => W x * ‖f x‖)

/-- Evaluation on allowed external plane waves commutes with periodization.
Each plane wave restricts to the same character as its external image sum. -/
theorem finiteVolumeRelativePeriodization_pairing
    {ι : Type*} [Fintype ι] (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (χ : ι → AddChar (ℤ × ℤ) ℂ) (hχ : ∀ i x, ‖χ i x‖ = 1)
    (f : (ι → ℤ × ℤ) → ℂ) (hf : Summable (fun x => ‖f x‖)) :
    (∑ q, finiteVolumeRelativePeriodization Γ (fun i => (χ i).compAddMonoidHom Γ.subtype) f q *
        ∏ i, χ i (infraredTorusImageEquiv Γ (q i, 0))) =
      ∑' x, f x * ∏ i, χ i (x i) := by
  let e := finiteVolumeRelativeImageEquiv Γ ι
  let F := fun x : ι → ℤ × ℤ => f x * ∏ i, χ i (x i)
  have hF : Summable F := by
    apply Summable.of_norm
    simpa only [F, norm_mul, norm_prod, hχ, Finset.prod_const_one, mul_one] using hf
  have he : Summable (fun v : (ι → (ℤ × ℤ) ⧸ Γ) × (ι → Γ) => F (e v)) :=
    hF.comp_injective e.injective
  calc
    _ = ∑ q, ∑' γ, F (e (q, γ)) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [finiteVolumeRelativePeriodization, ← tsum_mul_right]
      apply tsum_congr
      intro γ
      have himage (i : ι) : e (q, γ) i =
          infraredTorusImageEquiv Γ (q i, 0) + (γ i).val :=
        infraredTorusImageEquiv_add Γ (q i) (γ i)
      simp only [F, himage, AddChar.map_add_eq_mul, Finset.prod_mul_distrib,
        AddChar.compAddMonoidHom_apply, AddSubgroup.subtype_apply]
      ring
    _ = ∑' v, F (e v) := by rw [he.tsum_prod, tsum_fintype]
    _ = _ := e.tsum_eq F

end TiltedIsing.Impl.RG
