-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneAssembly
public import TiltedIsing.Impl.Reference.C3QuarticRestartGeometry
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import Mathlib.Tactic

/-! # The linear ordinary budget of the sampled plane restart -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem ordinarySeries_le_of_orderMass (S : ℕ → ℝ≥0∞) {t γ : ℝ}
    (ht : 0 ≤ t) (hγ : 0 < γ) (htγ : t ≤ γ) :
    (∑' r : ℕ, ENNReal.ofReal (t^(r+1)) * S (r+1)) ≤
      ENNReal.ofReal (t/γ) * ∑' r : ℕ, ENNReal.ofReal (γ^r) * S r := by
  have hratio : 0 ≤ t/γ := div_nonneg ht hγ.le
  have hterm (r : ℕ) : t^(r+1) ≤ (t/γ)*γ^(r+1) := by
    rw [pow_succ γ, ← mul_assoc, mul_right_comm (t/γ), div_mul_cancel₀ _ hγ.ne',
      pow_succ t, mul_comm t]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htγ _) ht
  calc
    _ ≤ ∑' r : ℕ, ENNReal.ofReal (t/γ) * (ENNReal.ofReal (γ^(r+1)) * S (r+1)) := by
      apply ENNReal.tsum_le_tsum
      intro r
      rw [← mul_assoc, ← ENNReal.ofReal_mul hratio]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hterm r)) le_rfl
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      apply mul_le_mul' le_rfl
      let T (r : ℕ) := ENNReal.ofReal (γ^r) * S r
      exact ENNReal.summable.tsum_le_tsum_of_inj (g := T) Nat.succ Nat.succ_injective
        (fun _ _ => zero_le) (fun _ => le_rfl) ENNReal.summable

/-- The positive coupling orders of the same sampled coefficient family in
the compact plane endpoint have ordinary mass linear in the physical
coupling. The discriminant floor converts the canonical coupling reserve
into a physical disc. This is the ordinary input budget before localization
in §5.7.1 [`sec:sharp-source-flow`]. -/
theorem packet7C3_planeOrdinarySeries_le_of_jointMass
    (G : AdaptedInfraredCutoffData) (S : ℕ → ℕ → ℕ → ℝ≥0∞)
    (a b γ C d : ℝ) (hγ : 0 < γ) (hC : 0 ≤ C) (hd : 0 < d)
    (hDet : d ≤ (packet7C3Parameters G).discriminant)
    (hMass : (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f * b^m) *
      ∑' r : ℕ, ENNReal.ofReal (γ^r) * S f m r) ≤ ENNReal.ofReal C)
    (g : ℂ) (hg : ‖g‖ ≤ γ*d) :
    (∑' f : ℕ, ENNReal.ofReal (a^f) * ∑' r : ℕ,
      ENNReal.ofReal (‖g / ((packet7C3Parameters G).discriminant : ℂ)‖^(r+1)) *
        S f 0 (r+1)) ≤ ENNReal.ofReal ((C/(d*γ))*‖g‖) := by
  let Δ := (packet7C3Parameters G).discriminant
  let q := ‖g / (Δ : ℂ)‖
  have hΔ : 0 < Δ := hd.trans_le hDet
  have hq : q = ‖g‖/Δ := by
    simp only [q, norm_div, Complex.norm_of_nonneg hΔ.le]
  have hqd : q ≤ ‖g‖/d := by
    rw [hq]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hd hDet
  have hqγ : q ≤ γ := hqd.trans ((div_le_iff₀ hd).mpr hg)
  have hOrd : (∑' f : ℕ, ENNReal.ofReal (a^f) *
      ∑' r : ℕ, ENNReal.ofReal (γ^r) * S f 0 r) ≤ ENNReal.ofReal C := by
    refine (ENNReal.tsum_le_tsum fun f => ?_).trans hMass
    simpa only [pow_zero, mul_one] using
      (ENNReal.le_tsum (f := fun m => ENNReal.ofReal (a^f * b^m) *
        ∑' r : ℕ, ENNReal.ofReal (γ^r) * S f m r) 0)
  calc
    _ ≤ ∑' f : ℕ, ENNReal.ofReal (a^f) * (ENNReal.ofReal (q/γ) *
        ∑' r : ℕ, ENNReal.ofReal (γ^r) * S f 0 r) := by
      exact ENNReal.tsum_le_tsum fun f => mul_le_mul' le_rfl
        (ordinarySeries_le_of_orderMass (S f 0) (norm_nonneg _) hγ hqγ)
    _ = ENNReal.ofReal (q/γ) * ∑' f : ℕ, ENNReal.ofReal (a^f) *
        ∑' r : ℕ, ENNReal.ofReal (γ^r) * S f 0 r := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun f => mul_left_comm _ _ _
    _ ≤ ENNReal.ofReal (q/γ) * ENNReal.ofReal C := mul_le_mul' le_rfl hOrd
    _ ≤ ENNReal.ofReal ((C/(d*γ))*‖g‖) := by
      rw [← ENNReal.ofReal_mul (div_nonneg (norm_nonneg _) hγ.le)]
      apply ENNReal.ofReal_le_ofReal
      calc
        (q/γ)*C ≤ ((‖g‖/d)/γ)*C :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hqd hγ.le) hC
        _ = _ := by field_simp [hd.ne', hγ.ne']

/-- A single compact plane restart supplies the pinned lattice coefficients
and a linear ordinary budget. Its ultraviolet and volume convergence
clauses use those same coefficient measures. -/
theorem packet7C3_latticePlaneOrdinaryRestart_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (A a d : ℝ) (hA : 1 ≤ A) (ha : 0 < a) (hd : 0 < d) :
    ∃ κ > 0, ∃ R > 0, ∃ B > 0,
      ∃ (V : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
        K → ℕ → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ),
      (∀ f m hf χ α,
        let j : Fin f ⊕ Fin m := .inl ⟨0, by omega⟩
        ∃ (U : K → {L : ℝ // 1 ≤ L} → ℕ → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
          (C₀ δ : ℝ≥0∞), C₀ ≠ ⊤ ∧ 0 < δ ∧
          (∀ (w : K) (L : {L : ℝ // 1 ≤ L}) top M,
            let hL := zero_lt_one.trans_le L.property
            letI : Fact (0 < L.val) := ⟨hL⟩
            (∑' r, δ^r * VectorMeasure.etvDist (U w L r)
              (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r χ α j))
                ≤ C₀ * (3/4 : ℝ≥0∞)^M) ∧
          (∀ r η, 0 < η → ∀ᶠ L in (atTop : Filter {L : ℝ // 1 ≤ L}), ∀ w : K,
            VectorMeasure.etvDist (U w L r) (V f m hf χ α w r) ≤ η) ∧
          ∀ w r, ∀ᵐ x ∂(V f m hf χ α w r).variation, x j = 0) ∧
      ∀ (G : AdaptedInfraredCutoffData) (hs : packet7InitialRadius G / 2 ∈ K),
        ‖(packet7C3ScaledPhysicalPosition G).toContinuousLinearMap‖ ≤ A →
        d ≤ (packet7C3Parameters G).discriminant →
        let w : K := ⟨packet7InitialRadius G / 2,hs⟩
        let S (f r : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
          ∑ χ, ∑ α, packet7C3PlaneCoefficientRowMass G κ f 0 hf (V f 0 hf χ α w r)
          else 0
        ∀ g : ℂ, ‖g‖ ≤ R →
          (∑' f : ℕ, ENNReal.ofReal (a^f) * ∑' r : ℕ,
            ENNReal.ofReal (‖g / ((packet7C3Parameters G).discriminant : ℂ)‖^(r+1)) *
              S f (r+1)) ≤ ENNReal.ofReal (B*‖g‖) := by
  obtain ⟨κ,hκ,b,_,γ,hγ,C,hC,V,hV,H⟩ :=
    nativeUVC3_latticePlaneEndpoint_on_compact K hK hpos A a hA ha
  refine ⟨κ,hκ,γ*d,mul_pos hγ hd,C/(d*γ),div_pos hC (mul_pos hd hγ),V,hV,?_⟩
  intro G hs hNorm hDet w S g hg
  let M (f m r : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
    ∑ χ, ∑ α, packet7C3PlaneCoefficientRowMass G κ f m hf (V f m hf χ α w r)
    else 0
  exact packet7C3_planeOrdinarySeries_le_of_jointMass G M a b γ C d hγ hC.le hd hDet
    (H G hs hNorm) g hg

private theorem scaledPhysicalPosition_le_twice_chartNorm (G : AdaptedInfraredCutoffData) :
    ‖(packet7C3ScaledPhysicalPosition G).toContinuousLinearMap‖ ≤
      2 * ‖G.A.toContinuousLinearMap‖ := by
  have hvec (x : ℝ × ℝ) (hx : ‖x‖ ≤ 1) : ‖G.A x‖ ≤ ‖G.A.toContinuousLinearMap‖ := by
    calc
      ‖G.A x‖ ≤ ‖G.A.toContinuousLinearMap‖ * ‖x‖ := G.A.toContinuousLinearMap.le_opNorm x
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hx
  have h₀ := hvec (1,0) (by simp [Prod.norm_def])
  have h₁ := hvec (0,1) (by simp [Prod.norm_def])
  have hcoord₀₀ := (norm_fst_le (G.A (1,0))).trans h₀
  have hcoord₁₀ := (norm_snd_le (G.A (1,0))).trans h₀
  have hcoord₀₁ := (norm_fst_le (G.A (0,1))).trans h₁
  have hcoord₁₁ := (norm_snd_le (G.A (0,1))).trans h₁
  refine (packet7C3ScaledPhysicalPosition_norm_le G).trans ?_
  simp only [packet7C3Parameters, packet7Parameters, gmt20ProjectParameters,
    referenceLatticeOrientedMatrix, referenceLatticeOriented]
  split_ifs <;> simp only [referenceLatticeAdaptedMatrix, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    referenceLatticeFlavorExchange_A_apply, referenceLatticeReflection_apply, abs_neg]
  all_goals
    apply max_le
    · simpa only [two_mul, Real.norm_eq_abs] using add_le_add hcoord₁₀ hcoord₀₀
    · simpa only [two_mul, Real.norm_eq_abs] using add_le_add hcoord₁₁ hcoord₀₁

/-- The member has a common position-map bound and the compact
width and determinant bounds for the sampled restart. All of these bounds
are evaluated on its very same selected charts. -/
theorem packet7C3Selected_restartGeometryAndPosition (support : ℝ) (hsupport : 0 < support) :
    ∃ S A d D : ℝ, 0 < S ∧ 1 ≤ A ∧ 0 < d ∧ 0 < D ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ i : W.weights × DressedSourceParameter s.val b,
          let G := packet7C3SelectedChart P i
          ‖(packet7C3ScaledPhysicalPosition G).toContinuousLinearMap‖ ≤ A ∧
            d ≤ (packet7C3Parameters G).discriminant ∧
            (packet7C3Parameters G).discriminant ≤ D ∧
            packet7InitialRadius G / 2 ∈ Icc (s.val / 2 / Real.sqrt D) (s.val / 2 / Real.sqrt d) := by
  obtain ⟨_,M,S,_,_,_,_,_,_,hS,_,_,_,_,H⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hsupport
  obtain ⟨S',d,D,hS',hd,hD,HGeometry⟩ := packet7C3Selected_restartGeometry support hsupport
  refine ⟨min S S',max 1 (2*M),d,D,lt_min hS hS',le_max_left _ _,hd,hD,?_⟩
  intro W s b P hs i G
  have h := H i.1.val (P.fast i.1) rfl (P.support_eq i.1).le
    (hs.trans (min_le_left _ _)) i.2 (P.O i.1 i.2) (P.chart i.1 i.2)
  have hNorm : ‖G.A.toContinuousLinearMap‖ ≤ M := h.2.1
  refine ⟨(scaledPhysicalPosition_le_twice_chartNorm G).trans
    ((mul_le_mul_of_nonneg_left hNorm (by norm_num)).trans (le_max_right _ _)), ?_⟩
  exact HGeometry W s b P (hs.trans (min_le_right _ _)) i

end TiltedIsing.Impl.Reference
