-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlanePairing
import TiltedIsing.Impl.RG.ReferencePlanarAdaptedFrameFinite
import TiltedIsing.Impl.RG.ReferencePlanarEndpointLimit
import Mathlib.Tactic

/-! # The plane endpoint budgets pay all labelled sampled rows

The proof of Lemma 5.49 [`lem:gaussian-uv-input`]. The cost per leg is uniform in the
engineering scale. One fermion reserve and one source reserve pay the
entire sum over degrees, labels and coupling orders.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- Weighted row mass in physical lattice positions for a pinned coefficient. -/
@[expose] noncomputable def packet7C3PlaneCoefficientRowMass (G : AdaptedInfraredCutoffData)
    (κ : ℝ) (f m : ℕ) (hf : 2 ≤ f)
    (W : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) : ℝ≥0∞ :=
  let s := packet7InitialRadius G / 2
  let σ := infraredScale G.shell 0
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) s
    (packet7C3PositionScale_pos G)).symm
  let U := (W.map (fun x => x ∘ nativeUVC3LatticeSlots f m hf)).map (fun x => e ∘ x)
  let k := (jetF54SamplingKernel G).kernel G.shell 0
  ∑' y : RGAnchoredPositionTuple (f+m-1),
    referencePlanar_steinerWeight κ (fun i => σ • rgIntegerDisplacement (y.val i)) *
      ‖referencePlanar_sampledValue k U y.val‖ₑ

/-- A common reserve pays the physical-lattice row for each labelled
coefficient, including both spatial moments. Apply this to the
pinned family of `nativeUVC3_planeEndpoint_on_compact`. -/
theorem packet7C3PlaneCoefficient_jointWeighted_le_of_canonicalBound :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (G : AdaptedInfraredCutoffData) (A κ κ' : ℝ), 1 ≤ A →
        ‖(packet7C3ScaledPhysicalPosition G).toContinuousLinearMap‖ ≤ A →
        0 ≤ κ → κ ≤ c → 0 ≤ κ' → Real.sqrt A * κ ≤ κ' →
      ∀ (V : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
          ℕ → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ),
        (∀ f m hf χ α r, ∀ᵐ x ∂(V f m hf χ α r).variation, x (.inl ⟨0, by omega⟩) = 0) →
      ∀ (a b γ C : ℝ), 0 < a → 0 < b → 0 < γ →
      let P (f m r : ℕ) := if hf : 2 ≤ f then
        nativeUVFamilyMass (referencePlanar_steinerWeight κ') (fun χ α => V f m hf χ α r)
        else 0
      let S (f m r : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
        ∑ χ, ∑ α, packet7C3PlaneCoefficientRowMass G κ f m hf (V f m hf χ α r)
        else 0
      (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal ((a*B)^f * b^m) *
        ∑' r : ℕ, ENNReal.ofReal (γ^r) * P f m r) ≤ ENNReal.ofReal C →
      (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f * (b/B)^m) *
        ∑' r : ℕ, ENNReal.ofReal (γ^r) * S f m r) ≤ ENNReal.ofReal (A^2) * ENNReal.ofReal C := by
  classical
  obtain ⟨B,hB,c,hc,H⟩ := packet7C3PlaneCoefficient_weighted_le
  let B' : ℝ := max 1 B.toReal
  have hB' : 0 < B' := zero_lt_one.trans_le (le_max_left _ _)
  have hBB' : B ≤ ENNReal.ofReal B' := by
    rw [← ENNReal.ofReal_toReal hB]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  refine ⟨B',le_max_left _ _,c,hc,?_⟩
  intro G A κ κ' hA hnorm hκ hκc hκ' hκκ' V hpin a b γ C ha hb hγ P S hC
  let C' := ENNReal.ofReal (A^2)
  have hS (f m r : ℕ) : S f m r ≤ (ENNReal.ofReal B')^(f+m) * (C' * P f m r) := by
    by_cases hf : 2 ≤ f
    · let weight := referencePlanar_steinerWeight (I := Fin f ⊕ Fin m) κ'
      letI : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, by omega⟩⟩
      let u := ENNReal.ofReal ((a*B')^f * b^m) * ENNReal.ofReal (γ^r)
      have hpos : u ≠ 0 := mul_ne_zero
        (ENNReal.ofReal_pos.mpr (by positivity)).ne' (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hfin : u ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      have hP : u * P f m r ≤ ENNReal.ofReal C := by
        calc
          _ ≤ ENNReal.ofReal ((a*B')^f * b^m) * ∑' l : ℕ, ENNReal.ofReal (γ^l) * P f m l := by
            unfold u
            rw [mul_assoc]
            exact mul_le_mul' le_rfl (ENNReal.le_tsum (f := fun l => ENNReal.ofReal (γ^l) * P f m l) r)
          _ ≤ ∑' n : ℕ, ENNReal.ofReal ((a*B')^f * b^n) *
              ∑' l : ℕ, ENNReal.ofReal (γ^l) * P f n l :=
                ENNReal.le_tsum (f := fun n => ENNReal.ofReal ((a*B')^f * b^n) *
                  ∑' l : ℕ, ENNReal.ofReal (γ^l) * P f n l) m
          _ ≤ _ := (ENNReal.le_tsum (f := fun d => ∑' n : ℕ, ENNReal.ofReal ((a*B')^d * b^n) *
              ∑' l : ℕ, ENNReal.ofReal (γ^l) * P d n l) f).trans hC
      simp only [S, P, dite_eq_left hf, nativeUVFamilyMass]
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ => ?_
      let W := V f m hf χ α r
      have hl : (∫⁻ x, weight x ∂W.variation) ≤ P f m r := by
        let t χ α := ∫⁻ x, weight x ∂(V f m hf χ α r).variation
        change t χ α ≤ P f m r
        simp only [P, dite_eq_left hf, nativeUVFamilyMass]
        calc
          t χ α ≤ ∑ β, t χ β :=
            Finset.single_le_sum (f := t χ) (fun _ _ => bot_le) (Finset.mem_univ α)
          _ ≤ ∑ τ, ∑ β, t τ β :=
            Finset.single_le_sum (f := fun τ => ∑ β, t τ β) (fun _ _ => bot_le) (Finset.mem_univ χ)
      have hW := referencePlanar_finiteVariation_of_weighted_bound W weight
        (referencePlanar_steinerWeight_one_le κ' hκ') u (ENNReal.ofReal C)
        hpos hfin ENNReal.ofReal_ne_top ((mul_le_mul' le_rfl hl).trans hP)
      letI : IsFiniteMeasure W.variation := ⟨lt_top_iff_ne_top.mpr hW⟩
      exact (H G A κ κ' hA hnorm hκ hκc hκκ' f m hf W (hpin f m hf χ α r)).trans
        (mul_le_mul' (pow_le_pow_left' hBB' _) le_rfl)
    · simp only [S, dite_eq_right hf, zero_le]
  have hmul (f m : ℕ) :
      ENNReal.ofReal (a^f * (b/B')^m) * (ENNReal.ofReal B')^(f+m) =
        ENNReal.ofReal ((a*B')^f * b^m) := by
    rw [← ENNReal.ofReal_pow hB'.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, pow_add, div_pow, show
      a^f * (b^m / B'^m) * (B'^f * B'^m) =
        (a^f * B'^f) * ((b^m / B'^m) * B'^m) by ring,
      div_mul_cancel₀ _ (pow_ne_zero _ hB'.ne')]
  calc
    _ = ∑' f, ∑' m, ∑' r, ENNReal.ofReal (a^f * (b/B')^m) *
        (ENNReal.ofReal (γ^r) * S f m r) := by
      simp only [ENNReal.tsum_mul_left]
    _ ≤ ∑' f, ∑' m, ∑' r, C' * (ENNReal.ofReal ((a*B')^f*b^m) *
        (ENNReal.ofReal (γ^r) * P f m r)) := by
      refine ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun m =>
        ENNReal.tsum_le_tsum fun r => ?_
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hS f m r))).trans_eq ?_
      rw [← hmul]
      ac_rfl
    _ ≤ _ := by
      simp only [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (by simpa only [ENNReal.tsum_mul_left] using hC)

end TiltedIsing.Impl.Reference
