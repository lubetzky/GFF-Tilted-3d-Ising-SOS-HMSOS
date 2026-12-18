-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksWordSymmetry
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlacement
import Mathlib.Tactic

/-! # Absolute Taylor reconstruction from the anchored field mass -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped Classical BigOperators ENNReal NNReal

variable {F : Weak51.Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}

/-- The joint anchored bound controls the Taylor series at each positive
field degree. Use an actual retained field as the root for every source
degree and restrict the resulting absolute sum to the given edge set. -/
theorem correctedSource_taylor_of_finite_mass
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c a₀ c₀ : Pos) (r R : ℝ≥0)
    (hR : 0 < R) (hW : firstBulkSourceMarkedNorm T.bulk a₀ c₀ R < ⊤)
    (hM : mass T a c r < ⊤) {n : ℕ} (hn : 0 < n) (α : Fin n → JetLeg) (p : Fin n → Pt) :
    Taylor r (fun _ e => T.correctedSource (List.ofFn e) n α p)
      (fun _ A => T.sourceField A n α p) := by
  refine ⟨fun m e σ => congrFun (congrFun (congrFun
    (correctedSource_ofFn_comp_perm T a₀ c₀ R hR hW e σ) n) α) p, ?_⟩
  intro E A hA
  let z (i : Fin n) := (α i, p i)
  let root := (correctionSite (z ⟨0, hn⟩)).1
  let D : ℝ := c.val^n / n.factorial
  have hD : 0 < D := by positivity [c.property]
  let S (m : ℕ) (e : Fin m → CoefficientRgEdge) :=
    firstBulkSourceMarkedSupport (Finset.univ.image fun i => (correctionSite (z i)).1) (counts e)
  let row (m : ℕ) (e : Fin m → CoefficientRgEdge) :=
    ‖T.correctedSource (List.ofFn e) n α p‖ * D * (r : ℝ)^m *
      Real.exp (a.val * anchoredTreeLength (S m e))
  have hroot (m : ℕ) (e : Fin m → CoefficientRgEdge) : root ∈ S m e :=
    (mem_firstBulkSourceMarkedSupport _ _ _).mpr
      (Or.inl (Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩))
  have hrow : (∑' m : ℕ, ∑' e : Fin m → CoefficientRgEdge,
      ENNReal.ofReal (row m e)) ≤ mass T a c r := by
    unfold mass
    refine le_trans ?_ (le_iSup (fun root : FieldOccurrence => _) root)
    refine le_trans ?_ (ENNReal.le_tsum (f := _) n)
    refine ENNReal.tsum_le_tsum fun m => le_trans ?_ (ENNReal.le_tsum (f := _) z)
    refine ENNReal.tsum_le_tsum fun e => ?_
    have hp := hroot m e
    change root ∈ firstBulkSourceMarkedSupport
      (Finset.univ.image (initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -p i)))
      (counts e) at hp
    simp only [z, hn.ne', if_false, if_pos hp, row, S, D,
      correctionSite, div_eq_mul_inv, mul_assoc]
    exact le_rfl
  let Y := Σ m : ℕ, Fin (m+1) → E
  let B := Σ m : ℕ, Fin m → CoefficientRgEdge
  let v (b : Y) : B := ⟨b.1+1, Subtype.val ∘ b.2⟩
  have hv : Function.Injective v := by
    rintro ⟨i, e⟩ ⟨j, f⟩ h
    have hij : i = j := Nat.add_right_cancel (congrArg Sigma.fst h)
    subst j
    change (⟨i+1, Subtype.val ∘ e⟩ : B) = ⟨i+1, Subtype.val ∘ f⟩ at h
    have he : Subtype.val ∘ e = Subtype.val ∘ f := eq_of_heq (Sigma.mk.inj h).2
    exact congrArg (Sigma.mk i) (funext fun k => Subtype.ext (congrFun he k))
  let term (b : Y) := T.correctedSource (List.ofFn (Subtype.val ∘ b.2)) n α p *
    ∏ i, A (b.2 i)
  have hs : Summable (fun b : Y => ‖term b‖) := by
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (a := ENNReal.ofReal D⁻¹) ENNReal.ofReal_ne_top hM.ne)
    calc
      _ ≤ ∑' b : Y, ENNReal.ofReal D⁻¹ * ENNReal.ofReal (row (v b).1 (v b).2) := by
        refine ENNReal.tsum_le_tsum fun b => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hD.le)]
        apply ENNReal.ofReal_le_ofReal
        have hlen : 0 ≤ anchoredTreeLength (S (v b).1 (v b).2) := by
          obtain ⟨t, _, ht, _⟩ := anchoredTreeLength_attains_minimum _
            ⟨root, hroot (v b).1 (v b).2⟩
          rw [ht, supportTreeCost]
          refine Finset.sum_nonneg fun e _ => ?_
          induction e using Sym2.inductionOn with
          | hf x y => exact Real.sqrt_nonneg _
        have hexp : 1 ≤ Real.exp (a.val * anchoredTreeLength (S (v b).1 (v b).2)) :=
          Real.one_le_exp (mul_nonneg a.property.le hlen)
        have hprod : ‖∏ i, A (b.2 i)‖ ≤ (r : ℝ)^(b.1+1) := by
          rw [norm_prod]
          calc
            _ ≤ ∏ _ : Fin (b.1+1), (r : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
                (norm_le_pi_norm A (b.2 i)).trans hA.le
            _ = _ := by simp
        change ‖term b‖ ≤ D⁻¹ *
          (‖T.correctedSource (List.ofFn (Subtype.val ∘ b.2)) n α p‖ * D *
            (r : ℝ)^(b.1+1) * _)
        rw [← mul_assoc, ← mul_assoc, mul_left_comm D⁻¹, inv_mul_cancel₀ hD.ne',
          mul_one, norm_mul]
        exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans
          (le_mul_of_one_le_right (by positivity) hexp)
      _ ≤ ENNReal.ofReal D⁻¹ * mass T a c r := by
        rw [ENNReal.tsum_mul_left]
        apply mul_le_mul_of_nonneg_left _ bot_le
        refine (ENNReal.tsum_comp_le_tsum_of_injective hv
          (fun u : B => ENNReal.ofReal (row u.1 u.2))).trans ?_
        exact (ENNReal.tsum_sigma' _).le.trans hrow
  refine ⟨hs, ?_⟩
  have ht := hs.of_norm
  have hsum : (∑' b : Y, term b) = T.sourceField A n α p := by
    rw [ht.tsum_sigma' (fun m => ht.sigma_factor m)]
    simp only [tsum_fintype, term, Packet8NativeTrajectoryAt.sourceField,
      coefficientRgSourceTaylorSum, Function.comp_def]
  change HasSum term (T.sourceField A n α p)
  rw [← hsum]
  exact ht.hasSum

end TiltedIsing.Impl.RG.P188
