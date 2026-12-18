-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumLiftedTree
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterResidualImages
import Mathlib.Tactic

/-! # Mark one residual image after lifting the entire vacuum tree -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

private theorem nonzeroImage_hasSum {Γ : Type*} [Zero Γ] (f : Γ → ℂ)
    (ha : Summable (fun γ => ‖f γ‖)) {z : ℂ} (hf : HasSum f z) :
    HasSum (fun γ : {γ : Γ // γ ≠ 0} => f γ.val) (z - f 0) := by
  have h := (ha.comp_injective
    (Subtype.val_injective : Function.Injective (Subtype.val : {γ : Γ // γ ≠ 0} → Γ))).of_norm
  apply h.hasSum_iff.mpr
  refine (tsum_subtype {γ : Γ | γ ≠ 0} f).trans ?_
  have he (γ : Γ) : Set.indicator {γ : Γ | γ ≠ 0} f γ =
      if γ = 0 then 0 else f γ := by
    by_cases hz : γ = 0 <;> simp [Set.indicator, hz]
  rw [tsum_congr he]
  have he' := hf.summable.tsum_eq_add_tsum_ite 0
  rw [hf.tsum_eq] at he'
  exact (eq_sub_iff_add_eq').mpr he'.symm

/-- The residual entry is shifted by the translations of both its endpoints
before a nonprincipal image is selected. All other entries remain in the
mixed interpolation cofactor. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
@[expose] noncomputable def vacuumResidualImageRow
    {Γ : Type*} [AddCommGroup Γ]
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length)
    (C : Matrix (Fin q) (Fin q) ℂ) (image : Fin q → Fin q → Γ → ℂ)
    (shift : V → Γ)
    (i j : Fin (q - S.toList.length)) (γ : {γ : Γ // γ ≠ 0}) : ℂ :=
  let lifted : Matrix (Fin q) (Fin q) ℂ :=
    fun a d => image a d (shift (b a) - shift (w d))
  let a := contractionResidualBlack h i
  let d := contractionResidualWhite h j
  image a d (shift (b a) - shift (w d) + γ.val) *
    shellResidualMarkedColumn S b w h C lifted j (Pi.single i 1)

/-- With a complete endpoint translation fixed, the image fibre represents
the exact mixed residual column. Its absolute mass uses the original
unexpanded entry mass multiplied by the cofactor at that lift. -/
theorem vacuumResidualImageRow_hasSum_of_images
    {Γ : Type*} [AddCommGroup Γ]
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (b w : Fin q → V) (h : ContractionHistory q S.toList.length)
    (C : Matrix (Fin q) (Fin q) ℂ) (image : Fin q → Fin q → Γ → ℂ)
    (habs : ∀ i j, Summable (fun γ => ‖image i j γ‖))
    (himage : ∀ i j, HasSum (image i j) (C i j))
    (shift : V → Γ) (j : Fin (q - S.toList.length)) :
    let lifted : Matrix (Fin q) (Fin q) ℂ :=
      fun a d => image a d (shift (b a) - shift (w d))
    let row (p : Fin (q - S.toList.length) × {γ : Γ // γ ≠ 0}) :=
      vacuumResidualImageRow S b w h C image shift p.1 j p.2
    Summable (fun p => ‖row p‖) ∧ HasSum row (shellResidualColumnIntegral S b w h C lifted j) := by
  intro lifted row
  let J := Fin (q - S.toList.length)
  let Z := {γ : Γ // γ ≠ 0}
  let a i := contractionResidualBlack h i
  let d := contractionResidualWhite h j
  let cf (i : J) := shellResidualMarkedColumn S b w h C lifted j (Pi.single i 1)
  let e (i : J) : Γ ≃ Γ :=
    ⟨fun γ => shift (b (a i)) - shift (w d) + γ,
      fun γ => γ - (shift (b (a i)) - shift (w d)),
      fun _ => add_sub_cancel_left _ _, fun _ => add_sub_cancel _ _⟩
  let f (i : J) (γ : Γ) := image (a i) d (e i γ)
  have hAbs (i : J) : Summable (fun γ => ‖f i γ‖) := (habs (a i) d).comp_injective (e i).injective
  have hSum (i : J) : HasSum (f i) (C (a i) d) := (e i).hasSum_iff.mpr (himage (a i) d)
  have hNorm (i : J) : Summable (fun γ : Z => ‖row (i,γ)‖) := by
    simpa only [row, vacuumResidualImageRow, cf, f, e, Equiv.coe_fn_mk, norm_mul, Function.comp_def]
      using ((hAbs i).comp_injective (Subtype.val_injective : Function.Injective (Subtype.val : Z → Γ))).mul_right ‖cf i‖
  have h (i : J) : HasSum (fun γ : Z => row (i,γ)) ((C (a i) d - lifted (a i) d) * cf i) := by
    simpa only [row, vacuumResidualImageRow, cf, f, e, Equiv.coe_fn_mk, lifted, add_zero]
      using (nonzeroImage_hasSum (f i) (hAbs i) (hSum i)).mul_right (cf i)
  have hAll : Summable (fun p => ‖row p‖) :=
    (summable_prod_of_nonneg (fun p => norm_nonneg (row p))).2 ⟨hNorm, Summable.of_finite⟩
  refine ⟨hAll, hAll.of_norm.hasSum_iff.mpr ?_⟩
  rw [hAll.of_norm.tsum_prod, tsum_fintype, shellResidualColumnIntegral_eq_sum_entries S hS]
  exact Finset.sum_congr rfl fun i _ => (h i).tsum_eq

end TiltedIsing.Impl.RG.Packet3

