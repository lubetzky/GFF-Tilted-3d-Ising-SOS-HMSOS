-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedWickDep
public import TiltedIsing.Impl.Reference.W1Interface
public import TiltedIsing.Impl.Reference.W4MarkedUntrimmedParts
import Mathlib.Tactic

/-! # From the marked root to the marked vertex sum

The marked term of the one-source step marks every vertex `i : Fin (t + 2)` of a datum with `t + 2`
vertices, with the weight `((t + 2)!)⁻¹`. The plane side of the Wick part has the marked vertex at
the root. `MarkedContractionSymmetric` is the vertex symmetry of the datum sum, the only input
connecting the two: the sum over the data of the symbols of the contractions with `J` at the
vertex `i` does not depend on `i`. Given it, the weighted sum over the order `r` of the root-marked
lattice values `wickFibreValue g (markedKernel J V)` with the weights `(r!)⁻¹` is the sum over the
marked indices (`hasSum_markIx_of_symmetric`). -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters

section Symmetry

variable {p : Fin 2 → ℝ × ℝ}

/-- Absolute convergence in the datum and the positions makes the family of the symbols of a
normal series summable (the first half of `JetKernel.symbol_tsum_of_sum_normAt_lt_top`). -/
theorem JetKernel.summable_symbol_of_sum_normAt_lt_top {I : Type*} (K : I → JetKernel p)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ) :
    Summable (fun i => (K i).symbol (n + 1) α q) := by
  let F (m : Fin (n + 2) → JetMultiIndex) (i : I) (x : RGAnchoredPositionTuple (n + 1)) :=
    (K i).value (n + 2) (fun j => (α j, m j)) x.val * jetSymbolPhase α q x.val
  have h (m : Fin (n + 2) → JetMultiIndex) : Summable (Function.uncurry (F m)) := by
    apply Summable.of_norm
    apply (jetKernelTree_joint_weighted_summable K κ ρ s hρ hs hK n
      (fun j => (α j, m j))).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro ix
    have hphase : ‖jetSymbolPhase α q ix.2.val‖ = 1 := by
      unfold jetSymbolPhase
      rw [Complex.norm_exp]
      have him : (∑ i, (jetLabelSign (α i) : ℂ) *
          (momentumPairing (q i) (rgIntegerDisplacement (ix.2.val i)) : ℂ)).im = 0 := by
        simp
      simp [Complex.mul_re, him]
    simp only [Function.uncurry, F, norm_mul, hphase, mul_one]
    have hw : 1 ≤ jetPositionWeight κ s ix.2.val :=
      Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
    exact le_mul_of_one_le_right (norm_nonneg ((K ix.1).value (n + 2)
      (fun j => (α j, m j)) ix.2.val)) hw
  have hp (m : Fin (n + 2) → JetMultiIndex) :
      Summable (fun i : I => (∑' x, F m i x) * jetWordMultiplier α m q) :=
    ((h m).prod).mul_right _
  exact summable_sum (fun m _ => hp m)

/-- Under the hypotheses of `markedStep_symbol_of_shellControl`, the symbols of the marked terms
are summable. -/
theorem summable_markedTerm_symbol_of_shellControl [JetSamplingKernel]
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    {κ ρ c₁ cΓ x m : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ (infraredScale D.shell j) c₁ cΓ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V J : JetKernel D.shell.p) (hx : 0 ≤ x) (hm : 0 ≤ m) (hsmall : c₁ / cΓ * x ≤ 1)
    (hV : V.normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x)
    (hJ : J.normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal m)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ) :
    Summable (fun a => (markedTerm (sourceRGIntegration D (criticalComplexShells D z true)) j V J
      a).symbol (n + 1) α q) := by
  classical
  let A := sourceRGIntegration D (criticalComplexShells D z true)
  let s := infraredScale D.shell j
  have hs := S.scale_pos
  have hA : A.OneStepEstimate j κ ρ s c₁ cΓ jetKernelOneStepSelfConstant 0 1 :=
    S.oneStepEstimate ρ 0 1 hρ (by norm_num)
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  have hTerms := markedTerm_sum_normAt_lt_top_of_oneStepNormEstimate A j κ ρ s c₁ cΓ
    jetKernelOneStepSelfConstant 0 hA le_rfl hreserve hκ.le hρ hs V J x m hx hm hCs hV hJ
    (div_nonneg S.line_pos.le S.gram_pos.le) hsmall
  exact JetKernel.summable_symbol_of_sum_normAt_lt_top (fun a => markedTerm A j V J a) hκ.le hρ
    (half_pos hs) hTerms n α q

/-- The vertex symmetry of the datum sum: the sum over the data with `t + 2` vertices of the
symbols of the contractions with `J` at the vertex `i` and `V` at the other vertices does not
depend on `i`. -/
@[expose] def MarkedContractionSymmetric (g : JetKernelOneStepPairingData p) (J V : JetKernel p)
    (d : ℕ) (β : Fin (d + 2) → Fin 4) (q : Fin (d + 2) → ℝ × ℝ) : Prop :=
  ∀ (t : ℕ) (i : Fin (t + 2)),
    ∑' Dd : JetKernelOneStepColorDatum (t + 2),
      (JetKernel.oneStepColorContraction g (t + 2) Dd (fun v => if v = i then J else V)).symbol
        (d + 1) β q =
    ∑' Dd : JetKernelOneStepColorDatum (t + 2),
      (JetKernel.oneStepColorContraction g (t + 2) Dd (fun v => if v = 0 then J else V)).symbol
        (d + 1) β q

/-- The lattice value of the root-marked order `t + 2` is the sum over the data with `J` at the
vertex `0`. -/
theorem wickFibreValue_markedKernel_succ (g : JetKernelOneStepPairingData p) (J V : JetKernel p)
    (d : ℕ) (β : Fin (d + 2) → Fin 4) (q : Fin (d + 2) → ℝ × ℝ) (t : ℕ) :
    wickFibreValue g (markedKernel J V) β q (t + 1) =
      ∑' Dd : JetKernelOneStepColorDatum (t + 2),
        (JetKernel.oneStepColorContraction g (t + 2) Dd
          (fun v => if v = 0 then J else V)).symbol (d + 1) β q := by
  have hK : markedKernel J V (t + 1) = fun v => if v = 0 then J else V :=
    funext (markedKernel_eq_ite J V (t + 1))
  simp only [wickFibreValue]
  rw [hK]

/-- **The marked indices, grouped by the order.**  Under `MarkedContractionSymmetric`, if the
symbols of the marked terms of the canonical integration are summable, the weighted sum over the
order `r` of the root-marked lattice values is their sum. -/
theorem hasSum_markIx_of_symmetric (G : ℕ → JetKernelOneStepPairingData p) (k : ℕ)
    (J V : JetKernel p) (d : ℕ) (β : Fin (d + 2) → Fin 4) (q : Fin (d + 2) → ℝ × ℝ)
    (hsum : Summable (fun m : MarkIx (jetKernelCanonicalIntegration G) k =>
      (markedTerm (jetKernelCanonicalIntegration G) k V J m).symbol (d + 1) β q))
    (hsym : MarkedContractionSymmetric (G k) J V d β q) :
    HasSum (fun r : ℕ => ((r.factorial : ℂ)⁻¹) * wickFibreValue (G k) (markedKernel J V) β q r)
      (∑' m : MarkIx (jetKernelCanonicalIntegration G) k,
        (markedTerm (jetKernelCanonicalIntegration G) k V J m).symbol (d + 1) β q) := by
  classical
  let f : MarkIx (jetKernelCanonicalIntegration G) k → ℂ := fun m =>
    (markedTerm (jetKernelCanonicalIntegration G) k V J m).symbol (d + 1) β q
  change Summable f at hsum
  change HasSum _ (∑' m, f m)
  have hf : HasSum f (∑' m, f m) := hsum.hasSum
  have h1 : HasSum (fun a => f (Sum.inl a)) (∑' a, f (Sum.inl a)) :=
    (hsum.comp_injective Sum.inl_injective).hasSum
  have h2 : HasSum (fun x => f (Sum.inr x)) (∑' x, f (Sum.inr x)) :=
    (hsum.comp_injective Sum.inr_injective).hasSum
  have hT12 : (∑' m, f m) = (∑' a, f (Sum.inl a)) + ∑' x, f (Sum.inr x) :=
    hf.unique (HasSum.sum (f := f) h1 h2)
  have hfib : ∀ t : ℕ, HasSum (fun y : JetKernelOneStepColorDatum (t + 2) × Fin (t + 2) =>
      f (Sum.inr ⟨t, y⟩))
      (((t + 1).factorial : ℂ)⁻¹ *
        ∑' Dd : JetKernelOneStepColorDatum (t + 2),
          (JetKernel.oneStepColorContraction (G k) (t + 2) Dd
            (fun v => if v = 0 then J else V)).symbol (d + 1) β q) := by
    intro t
    let C : Fin (t + 2) → JetKernelOneStepColorDatum (t + 2) → ℂ := fun i Dd =>
      (JetKernel.oneStepColorContraction (G k) (t + 2) Dd (fun v => if v = i then J else V)).symbol
        (d + 1) β q
    have hy : ∀ y : JetKernelOneStepColorDatum (t + 2) × Fin (t + 2),
        f (Sum.inr ⟨t, y⟩) = (((t + 2).factorial : ℂ)⁻¹) * C y.2 y.1 := by
      intro y
      change ((JetKernel.oneStepColorContraction (G k) (t + 2) y.1
        (fun v => if v = y.2 then J else V)).smul ((t + 2).factorial : ℂ)⁻¹).symbol (d + 1) β q = _
      rw [JetKernel.symbol_smul]
    have hS : Summable (fun y : JetKernelOneStepColorDatum (t + 2) × Fin (t + 2) =>
        f (Sum.inr ⟨t, y⟩)) :=
      h2.summable.comp_injective (sigma_mk_injective (i := t))
    have hfac : ((t + 2).factorial : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hS' : Summable (fun y : JetKernelOneStepColorDatum (t + 2) × Fin (t + 2) =>
        C y.2 y.1) := by
      refine (summable_mul_left_iff hfac).mp ?_
      simpa only [hy] using hS
    have hSi : ∀ i : Fin (t + 2), HasSum (fun a => C i a) (∑' a, C i a) := fun i =>
      (hS'.comp_injective (fun a a' h => (Prod.mk.inj h).1 : Function.Injective
        (fun a : JetKernelOneStepColorDatum (t + 2) => (a, i)))).hasSum
    have hfi := hS'.hasSum.prod_fiberwise (fun a => hasSum_fintype (fun i => C i a))
    have hsm := hasSum_sum (s := (Finset.univ : Finset (Fin (t + 2)))) (fun i _ => hSi i)
    have hval : ∑' y : JetKernelOneStepColorDatum (t + 2) × Fin (t + 2), C y.2 y.1 =
        ∑ i, ∑' a, C i a := hfi.unique hsm
    have hS0 : ∀ i, ∑' a, C i a = ∑' a, C 0 a := fun i => hsym t i
    have hfun : (fun y : JetKernelOneStepColorDatum (t + 2) × Fin (t + 2) =>
        f (Sum.inr ⟨t, y⟩)) = fun y => (((t + 2).factorial : ℂ)⁻¹) * C y.2 y.1 := funext hy
    rw [hfun]
    have h3 := hS'.hasSum.mul_left (((t + 2).factorial : ℂ)⁻¹)
    rw [hval] at h3
    simp only [hS0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    convert h3 using 1
    have hne : ((t + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((t : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : t + 2 ≠ 0)
    rw [show (t + 2).factorial = (t + 2) * (t + 1).factorial from Nat.factorial_succ (t + 1)]
    push_cast
    field_simp
    rfl
  have hsig := h2.sigma hfib
  have hs0 : (∑' a, f (Sum.inl a)) = ((0 : ℕ).factorial : ℂ)⁻¹ *
      wickFibreValue (G k) (markedKernel J V) β q 0 := by
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, wickFibreValue]
    rfl
  have hshift : HasSum (fun t : ℕ => (((t + 1).factorial : ℂ)⁻¹) *
      wickFibreValue (G k) (markedKernel J V) β q (t + 1))
      ((∑' m, f m) - ∑ r ∈ Finset.range 1, ((r.factorial : ℂ)⁻¹) *
        wickFibreValue (G k) (markedKernel J V) β q r) := by
    rw [Finset.sum_range_one, ← hs0, hT12, add_sub_cancel_left]
    simp only [wickFibreValue_markedKernel_succ]
    exact hsig
  exact (hasSum_nat_add_iff' 1).mp hshift

end Symmetry

end TiltedIsing.Impl.Reference.Packet7R1
