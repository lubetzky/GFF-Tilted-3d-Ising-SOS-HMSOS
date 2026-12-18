-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSourceRoot
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSourceRoot
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSourceMajorant
import Mathlib.Tactic

/-! # Common periods in the ultraviolet row with retained fermions -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG
open scoped Classical

/-- Parametrize the complete planar fibre by the row with its first output
anchored and the common period at the marked input. The period added to
an input is its difference from the marked input's relative period, plus
the common period. The same shift acts on every retained field.
The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
@[expose] def hmsosSampledUVOutputPeriodEquiv {Γ : Type*} [AddCommGroup Γ] {n m : ℕ}
    (root : Fin n) :
    ((Fin n → Γ) × (Fin (m + 1) → Γ)) ≃ (((Fin n → Γ) × (Fin m → Γ)) × Γ) where
  toFun u :=
    ((fun v => u.1 v - u.2 0, fun j => u.2 j.succ - u.2 0), u.1 root)
  invFun u :=
    (fun v => (u.1.1 v - u.1.1 root) + u.2,
      fun j => Fin.cases 0 u.1.2 j + (u.2 - u.1.1 root))
  left_inv u := by
    apply Prod.ext
    · funext v
      change (u.1 v - u.2 0 - (u.1 root - u.2 0)) + u.1 root = u.1 v
      abel
    · funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · change (0 : Γ) + (u.1 root - (u.1 root - u.2 0)) = u.2 0
        abel
      · change (u.2 j.succ - u.2 0) + (u.1 root - (u.1 root - u.2 0)) = u.2 j.succ
        abel
  right_inv u := by
    apply Prod.ext
    · apply Prod.ext
      · funext v
        change ((u.1.1 v - u.1.1 root) + u.2) - (0 + (u.2 - u.1.1 root)) = u.1.1 v
        abel
      · funext j
        change (u.1.2 j + (u.2 - u.1.1 root)) - (0 + (u.2 - u.1.1 root)) = u.1.2 j
        abel
    · change (u.1.1 root - u.1.1 root) + u.2 = u.2
      simp

/-- The centered source evaluation on labelled planar inputs. The
free-source branch of `sourceFactor` is `exp A - 1`. -/
@[expose] noncomputable def hmsosSampledUVPlanarSourceIncrement {n : ℕ}
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (p : Fin n → TorusFirstTreesPlanarInput) : ℂ :=
  let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
  let Q (B : CoefficientRgFiniteSource E) :=
    ∏ v, (p v).sourceFactor Eₚ (B ∘ (Finset.equivMap _ E).symm)
  Q A - Q 0

private theorem sampledUVTranslateInput_add (u v : HexCoord) (p : TorusFirstTreesPlanarInput) :
    hmsosSampledUVTranslateInput u (hmsosSampledUVTranslateInput v p) =
      hmsosSampledUVTranslateInput (v + u) p := by
  have he (e : HexVertex × HexVertex) :
      rgTranslatePlanarEdge u (rgTranslatePlanarEdge v e) =
        rgTranslatePlanarEdge (v + u) e := by
    rcases e with ⟨a, b⟩
    simp only [rgTranslatePlanarEdge, translateHex, add_assoc]
  cases p with
  | inl P =>
    apply congrArg Sum.inl
    apply hmsosRgPlanarEdges_injective
    simp only [firstBulkTranslatePattern_edges, Finset.image_image, Function.comp_def, he]
  | inr e =>
    apply congrArg Sum.inr
    apply Subtype.ext
    exact he e.val

/-- Reanchor a regular signed planar row with retained fields at its
physical source. The signed kernel `k` is evaluated in the frame of the
first retained field, so all of its relative input and output periods are
unchanged during the common translation. The source increment is evaluated
on each absolute lift, before it is summed. The resulting full row is
absolutely summable with a bound given by the projected source majorant
and the number of input–source incidences.
The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVPlanarOutputRow_period_tsum
    {n m : ℕ} (T : RGTorusShape) (E : Finset CoefficientRgEdge)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (A : CoefficientRgFiniteSource E) (hA : ‖A‖ ≤ ρ)
    (p : Fin n → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (root : Fin n) :
    let Γ := rgPeriodLattice T.basis
    let I := (Fin n → Γ) × (Fin m → Γ)
    ∀ (k : I → ℂ), Summable (fun i => ‖k i‖) →
      let lift (i : I) v := hmsosSampledUVTranslateInput ((i.1 v - i.1 root : Γ).val) (p v)
      let row (d : (Fin n → Γ) × (Fin (m + 1) → Γ)) :=
        hmsosSampledUVPlanarSourceIncrement E A
          (fun v => hmsosSampledUVTranslateInput (d.1 v).val (p v)) *
        k (fun v => d.1 v - d.2 0, fun j => d.2 j.succ - d.2 0)
      Summable (fun d => ‖row d‖) ∧
      ((∑' d, row d) = ∑' i : I,
        (∑' z : Γ, hmsosSampledUVPlanarSourceIncrement E A
          (fun v => hmsosSampledUVTranslateInput z.val (lift i v))) * k i) ∧
      (∑' d, ‖row d‖) ≤ ((n * E.card : ℕ) : ℝ) *
        hmsosSampledUVProjectedSourceMajorant T E ρ p hi * ∑' i, ‖k i‖ := by
  intro Γ I k hk lift row
  let e := hmsosSampledUVOutputPeriodEquiv (Γ := Γ) (m := m) root
  let F (i : I) (z : Γ) :=
    hmsosSampledUVPlanarSourceIncrement E A (fun v => hmsosSampledUVTranslateInput z.val (lift i v))
  obtain ⟨hl, hproj, _, _⟩ :=
    hmsosSampledUVProjectedSourceMajorant_periodLifts T E ρ p hi
      (fun (i : I) v => i.1 v - i.1 root) (fun i => ‖k i‖) hk
  let M := hmsosSampledUVProjectedSourceMajorant T E ρ p hi
  have hM (i : I) : hmsosSampledUVProjectedSourceMajorant T E ρ (lift i) (hl i) = M := by
    simp only [M, hmsosSampledUVProjectedSourceMajorant, hproj, lift]
  have hterm (i : I) (z : Γ) : ‖F i z‖ ≤ M := by
    let translated v := hmsosSampledUVTranslateInput z.val (lift i v)
    let ht v := sampledUVTranslateInput_injective T z (lift i v) (hl i v)
    have hmt : hmsosSampledUVProjectedSourceMajorant T E ρ translated ht = M := by
      have hp (v : Fin n) : (translated v).project T (ht v) = (lift i v).project T (hl i v) :=
        sampledUVTranslateInput_project T z (lift i v) (hl i v)
      rw [← hM i]
      simp only [hmsosSampledUVProjectedSourceMajorant, hp]
    rw [← hmt]
    exact (hmsosSampledUVSourceIncrements_le_projectedMajorant T E ρ hρ A hA translated ht).2
  choose U hcard hU using fun i : I =>
    hmsosSampledUVSourceIncrement_period_support T E (lift i) (hl i)
  have hzero (i : I) (z : Γ) (hz : z ∉ U i) : F i z = 0 :=
    sub_eq_zero.mpr (hU i A z hz)
  let f (d : I × Γ) := F d.1 d.2 * k d.1
  have hrow (i : I) : Summable fun z => ‖f (i, z)‖ :=
    summable_of_ne_finset_zero (s := U i) fun z hz => by simp [f, hzero i z hz]
  have hsum (i : I) : (∑' z, ‖f (i, z)‖) ≤ ((n * E.card : ℕ) : ℝ) * M * ‖k i‖ := by
    have hM₀ := (norm_nonneg (F i 0)).trans (hterm i 0)
    rw [tsum_eq_sum (s := U i) (fun z hz => by simp [f, hzero i z hz])]
    calc
      _ ≤ ∑ _z ∈ U i, M * ‖k i‖ := Finset.sum_le_sum fun z _ => by
        rw [show ‖f (i, z)‖ = ‖F i z‖ * ‖k i‖ from norm_mul _ _]
        exact mul_le_mul_of_nonneg_right (hterm i z) (norm_nonneg _)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i) (by positivity)
  have hs : Summable fun d => ‖f d‖ :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨hrow, (hk.mul_left _).of_nonneg_of_le
        (fun i => tsum_nonneg (fun _ => norm_nonneg _)) hsum⟩
  have he (d : I × Γ) : row (e.symm d) = f d := by
    rcases d with ⟨⟨d, x⟩, z⟩
    have hre : e (e.symm ((d, x), z)) = ((d, x), z) := e.apply_symm_apply _
    have hr : (fun v => (e.symm ((d, x), z)).1 v - (e.symm ((d, x), z)).2 0,
        fun j => (e.symm ((d, x), z)).2 j.succ - (e.symm ((d, x), z)).2 0) = (d, x) :=
      congrArg Prod.fst hre
    change hmsosSampledUVPlanarSourceIncrement E A _ * k _ = f ((d, x), z)
    rw [hr]
    dsimp only [f, F, lift, e, hmsosSampledUVOutputPeriodEquiv, Equiv.coe_fn_symm_mk]
    simp only [sampledUVTranslateInput_add, AddSubgroup.coe_add]
  have hnorm : (fun d => ‖row d‖) ∘ e.symm = fun d => ‖f d‖ :=
    funext fun d => congrArg norm (he d)
  refine ⟨e.symm.summable_iff.mp (hnorm.symm ▸ hs), ?_, ?_⟩
  · rw [← e.symm.tsum_eq row]
    simp only [he]
    rw [hs.of_norm.tsum_prod' (fun i => (hrow i).of_norm)]
    apply tsum_congr
    intro i
    change (∑' z, F i z * k i) = (∑' z, F i z) * k i
    exact tsum_mul_right
  · rw [← e.symm.tsum_eq (fun d => ‖row d‖)]
    simp only [he]
    rw [hs.tsum_prod' hrow, ← tsum_mul_left]
    exact ((summable_prod_of_nonneg (fun d => norm_nonneg (f d))).mp hs).2.tsum_le_tsum
      hsum (hk.mul_left _)

end TiltedIsing.Impl.Transfer

end
